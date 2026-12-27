import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123157785346106) (lf 286725) (lf 286725)) (lf 125906229436549) (lf 53331750363153) (lf 1728691)) (node (node (lf 253969) (lf 139652204838996) (lf 253969) (lf 253969)) (lf 35737416622125) (lf 1827035) (lf 3293443)) (node (lf 117110136316053) (lf 35738356244527) (lf 15504023779) (lf 3252619)) (node (lf 10671579287) (lf 127008023060679) (lf 68726792429645) (lf 10469531676))) (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (lf 102816082665643) (lf 6107586579) (lf 17114833147)) (node (lf 927837191354318982) (lf 12953460881) (lf 16980386005) (lf 3326223)) (node (lf 118209782145171) (lf 105015911309487) (lf 1062977070778040484) (lf 12886007872)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 16980484269) (lf 11543273516))) (node (node (node (lf 73735) (lf 15436636262) (lf 73735) (lf 73735)) (lf 216197523944275980) (lf 972894631594852500) (lf 140754468946156)) (node (lf 1543675923) (lf 1482805) (lf 53332690034775) (lf 3309867)) (node (lf 10404368998033204142098) (lf 4362469408) (lf 1908841) (lf 15033491552)) (node (lf 2886000675) (lf 1925325) (lf 17114718383) (lf 109963242962996))) (node (node (node (lf 13490004101) (lf 14362992726) (lf 13490004101) (lf 13490004101)) (lf 4228259887) (lf 123709622509781) (lf 17249067261)) (node (lf 46730922074117) (lf 105565331554456) (lf 1843297) (lf 3293515)) (node (lf 10805813403) (lf 55530236715013) (lf 7449976939) (lf 13087473688)) (node (lf 10773348923200854310916) (lf 1679557) (lf 1007715) (lf 1695926)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650460008506) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12282290339) (lf 15101206733) (lf 17114783927)) (node (node (lf 385055) (lf 138552827412566) (lf 385055) (lf 385055)) (lf 11879702701) (lf 14967070931) (lf 3211529)) (node (lf 117110136283269) (lf 69823350956063) (lf 15504007331) (lf 10201653272)) (node (lf 14966579351) (lf 1646665) (lf 13429720636300764741676) (lf 13892812828))) (node (node (node (lf 4630618117) (lf 1695811) (lf 4630618117) (lf 4630618117)) (lf 129205167038635) (lf 14698602707) (lf 17114816747)) (node (lf 3288473609) (lf 3557187603) (lf 16980385949) (lf 3227927)) (node (lf 7896026205551489900678) (lf 140200551866527) (lf 1892455) (lf 1597575)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 130307497500845) (lf 116559775957036))) (node (node (node (lf 1122439) (lf 17047249022) (lf 1122439) (lf 1122439)) (lf 97318390292645) (lf 51682885648454) (lf 69827176546366)) (node (lf 1812127763) (lf 29140413874196) (lf 53332690001951) (lf 3309873)) (node (lf 120409073885339) (lf 1597507) (lf 7047258185) (lf 15436144742)) (node (lf 11476983971) (lf 1925315) (lf 17248936173) (lf 117659824472116))) (node (node (node (lf 24740957921293) (lf 15302516836) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 123709622509721) (lf 17249067201)) (node (lf 46732801187861) (lf 549471593488007194) (lf 6510215200) (lf 3342673)) (node (lf 720662262378037388) (lf 97926681115943859833552900) (lf 7449960491) (lf 116558433779736)) (node (lf 99517413499043) (lf 1679501) (lf 811059) (lf 15302312036)))) (node (node (node (node (lf 1597573) (lf 12885549120) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 15101206673) (lf 2056315)) (node (node (lf 1187975) (lf 138553498501216) (lf 1187975) (lf 1187975)) (lf 12953460911) (lf 16846119067) (lf 3178765)) (node (lf 47830433718291) (lf 11732696719070832476190) (lf 59930430971941) (lf 11543830572)) (node (lf 35736342749213) (lf 44535120437257) (lf 15906726061) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 46734814781461) (lf 16846119099)) (node (lf 14026940557) (lf 12148170915) (lf 16980222109) (lf 3277083)) (node (lf 144128933447761928) (lf 9371810785588483047582) (lf 131407143526567) (lf 1695751)) (node (lf 123705863938201) (lf 745551) (lf 69826438324327) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 792728653582860428) (lf 122610110881991) (lf 140204310388959)) (node (lf 1220629) (lf 12953510069) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 1286173) (lf 811075) (lf 15638257865) (lf 17046757502)) (node (lf 1351717) (lf 5436448837) (lf 16040927441) (lf 138550545711156))) (node (node (node (lf 86321394720901) (lf 16913129596) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 119311307448473) (lf 17248821441)) (node (lf 86321931657363) (lf 138001260044443) (lf 15101321377) (lf 3342687)) (node (lf 2080595991) (lf 117111478853765) (lf 15906726059) (lf 126454038577176)) (node (lf 11611185285) (lf 778319) (lf 2023651) (lf 105565599039546)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 6107603027) (lf 8389615675)) (node (node (lf 1302663) (lf 139653278580836) (lf 1302663) (lf 1302663)) (lf 12953460909) (lf 16980336853) (lf 3211535)) (node (lf 118207768879251) (lf 140200686117051) (lf 468429893160960036) (lf 1491079)) (node (lf 53328528777241) (lf 468414498119122952) (lf 16980484325) (lf 98967589650476))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (lf 59926672416811) (lf 5704810516) (lf 1024122)) (node (lf 14027071633) (lf 12282388627) (lf 1135030266031079580) (lf 3227943)) (node (lf 17593863929864) (lf 4362584112) (lf 9076870068535266394278) (lf 14228185172)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 17114718443) (lf 102266661453876))) (node (node (node (lf 9731907717) (lf 139651399532616) (lf 9731907717) (lf 9731907717)) (lf 1062946280693858444) (lf 9076798002144061571222) (lf 9445881521099733975230)) (node (lf 46732801122323) (lf 1499289) (lf 140202833862815) (lf 3162443)) (node (lf 17594132414484) (lf 1859779) (lf 1908965) (lf 12215058456)) (node (lf 29140078338053) (lf 7315496973) (lf 1071986469257216176) (lf 1491011))) (node (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 1794139) (lf 3195139)) (node (lf 117110136283283) (lf 1126004372998013082) (lf 6913040483) (lf 3244399)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 1941613) (lf 98966515908636)) (node (lf 15369281669) (lf 1827023) (lf 2056403) (lf 12482895930))))) (node (node (node (node (node (lf 548869) (lf 125356808634426) (lf 548869) (lf 548869)) (lf 1368103) (lf 12396576851988690042896) (lf 1126035161941164210)) (node (node (lf 647185) (lf 123159664394326) (lf 647185) (lf 647185)) (lf 35737416605713) (lf 1794259) (lf 3326211)) (node (lf 99516339626117) (lf 35738356244511) (lf 15772459235) (lf 3187075)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 68726792429613) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (lf 129204361732267) (lf 14430150867) (lf 16980599019)) (node (lf 1187857) (lf 1466419) (lf 15101239453) (lf 3178773)) (node (lf 6715326495144419672198) (lf 105015911309471) (lf 1044961022799544484) (lf 548871)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 15906480301) (lf 13087637548))) (node (node (node (lf 188423) (lf 16912449603) (lf 188423) (lf 188423)) (lf 486415151055323172) (lf 1761367) (lf 2089087)) (node (lf 1812111379) (lf 29140480991253) (lf 69825498701915) (lf 3178801)) (node (lf 10404369013426501148690) (lf 12953575601) (lf 7047274597) (lf 15301640199)) (node (lf 3422871587) (lf 1794255) (lf 140203773485287) (lf 12080242740))) (node (node (node (lf 110511187435657) (lf 15033172047) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 119311441764553) (lf 141304359002337)) (node (lf 46732801155093) (lf 1531963) (lf 6510329936) (lf 3342667)) (node (lf 10537361549) (lf 55531042086981) (lf 7315742763) (lf 109961363914776)) (node (lf 11611185315) (lf 15906480325) (lf 1007699) (lf 14228570196)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 15503515811) (lf 14027432081) (lf 16577781975)) (node (node (lf 647199) (lf 139652339056726) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 16846151899) (lf 3227913)) (node (lf 6641530511650192507012) (lf 69823216705583) (lf 15772442787) (lf 10469212167)) (node (lf 14966841503) (lf 44535120453701) (lf 13429788191944845393964) (lf 116558702215196))) (node (node (node (lf 2483200005) (lf 1597519) (lf 2483200005) (lf 2483200005)) (lf 102816082649251) (lf 14430134419) (lf 17114816731)) (node (lf 5435957257) (lf 3959840803) (lf 16980287693) (lf 3277079)) (node (lf 1253401) (lf 140200551833775) (lf 495453140528414790) (lf 13422362631)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 139104127393965) (lf 117659287601196))) (node (node (node (lf 1237127) (lf 13422420040) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 51682885648406) (lf 69827176415294)) (node (lf 3422740499) (lf 3557064724) (lf 69825498701855) (lf 3326257)) (node (lf 120409073901723) (lf 565315) (lf 15638257893) (lf 16912449543)) (node (lf 12013854883) (lf 1925339) (lf 16040960209) (lf 123157382692916))) (node (node (node (lf 24740957888517) (lf 15435874383) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 119311441666201) (lf 141304358772929)) (node (lf 46732801122309) (lf 105015911276699) (lf 15101321433) (lf 3211615)) (node (lf 2214846487) (lf 117111747322053) (lf 4501501009324950700074) (lf 117657945423896)) (node (lf 125905692565667) (lf 1695823) (lf 679987) (lf 15436529766)))) (node (node (node (node (lf 1204359) (lf 13893107776) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 8523849851)) (node (node (lf 1302673) (lf 139653010145376) (lf 1302673) (lf 1302673)) (lf 12953460909) (lf 15101288661) (lf 3244301)) (node (lf 47830836387863) (lf 106115691405495) (lf 59930162274341) (lf 12080021511)) (node (lf 35736342749209) (lf 57729259970569) (lf 139104127639781) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 5704925252) (lf 2072701)) (node (lf 11879456905) (lf 12148170899) (lf 1135030266031145164) (lf 3178785)) (node (lf 17593863946260) (lf 9371806279240076607646) (lf 135805726941383) (lf 1105999)) (node (lf 106113677893777) (lf 876623) (lf 69826438291503) (lf 138550008840236))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693907620) (lf 122609976533143) (lf 140203773386943)) (node (lf 29138736029715) (lf 1499317) (lf 123710025195735) (lf 3178821)) (node (lf 18143888236565) (lf 1614019) (lf 1908967) (lf 85772107743256)) (node (lf 29140078338083) (lf 7315529805) (lf 17248886961) (lf 139650057355316))) (node (node (node (lf 95117487743109) (lf 17046683727) (lf 95117487743109) (lf 95117487743109)) (lf 11745452199) (lf 123709622395033) (lf 1157564759124213952)) (node (lf 117108257235091) (lf 855786745484361882) (lf 123710025113761) (lf 3178861)) (node (lf 4228112411) (lf 125908377247941) (lf 16846282987) (lf 138548666662936)) (node (lf 15369347237) (lf 909391) (lf 2023635) (lf 12482797626)))) (node (node (node (node (lf 1597603) (lf 125357211287616) (lf 1597603) (lf 1597603)) (lf 58826892337187) (lf 5704933395) (lf 8523833451)) (node (node (lf 1433735) (lf 138553901154406) (lf 1433735) (lf 1433735)) (lf 11879686289) (lf 14698586269) (lf 3244303)) (node (lf 118208171548823) (lf 140200686117047) (lf 486445941139210276) (lf 12482723847)) (node (lf 35736342732817) (lf 468418346611163144) (lf 15906676941) (lf 12215222316))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 26941055082509) (lf 14295916741) (lf 8389607532)) (node (lf 14027202705) (lf 12550824099) (lf 1135026967093543068) (lf 3309863)) (node (lf 10268893321) (lf 4362584096) (lf 8781695141208057757862) (lf 14362001415)) (node (lf 2617548835) (lf 1695949) (lf 16040943791) (lf 105565196386356))) (node (node (node (lf 110510650499205) (lf 14227767375) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 9076770979996205891734) (lf 9445881521099197104318)) (node (lf 29139004497941) (lf 1581237) (lf 140202699612375) (lf 3195211)) (node (lf 17594132414476) (lf 1613893) (lf 15638241481) (lf 102264782405656)) (node (lf 55528894341157) (lf 14027432133) (lf 1153052362329948336) (lf 1597622))) (node (node (node (lf 112711552966797) (lf 125358553464916) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 6376087635) (lf 3227907)) (node (lf 86321931657349) (lf 1126002723126591642) (lf 7181475939) (lf 3285391)) (node (lf 10805829783) (lf 8412670172895966150788) (lf 68726792478821) (lf 12215091228)) (node (lf 99517413499013) (lf 1958095) (lf 2056371) (lf 13893058618))))) (node (node (node (node (node (lf 286739) (lf 126456320278586) (lf 286739) (lf 286739)) (lf 1324083581831888902) (lf 12396644407632502292496) (lf 17114783975)) (node (node (lf 253959) (lf 125358687682646) (lf 253959) (lf 253959)) (lf 1369121227842879504) (lf 2056411) (lf 3350935)) (node (lf 117108525670533) (lf 69823350956091) (lf 15369789603) (lf 3219847)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 59930162339885) (lf 109961632350236))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (lf 102815948431523) (lf 14698586323) (lf 16980599003)) (node (lf 3288473613) (lf 3959857203) (lf 16980385997) (lf 3227925)) (node (lf 7895918115861830975622) (lf 140200551866551) (lf 1062975421309026468) (lf 1597447)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 139104127590605) (lf 109962706092076))) (node (node (node (lf 319495) (lf 16913031292) (lf 319495) (lf 319495)) (lf 486415151055323148) (lf 52232641470487) (lf 69826438225983)) (node (lf 3422724115) (lf 3557179428) (lf 53332690034719) (lf 3211569)) (node (lf 102815008792731) (lf 12953575585) (lf 57731273498697) (lf 15301927012)) (node (lf 3615787041520735256611) (lf 1925327) (lf 9372022478413690945710) (lf 13893009460))) (node (node (node (lf 13490069641) (lf 15034081376) (lf 13490069641) (lf 13490069641)) (lf 4228243499) (lf 119311441764505) (lf 141304359002305)) (node (lf 29139004465157) (lf 549473243359494186) (lf 6510329888) (lf 3178833)) (node (lf 10805813389) (lf 97926090784102505085681668) (lf 7449960547) (lf 10201194520)) (node (lf 12148056227) (lf 13758931085) (lf 1007667) (lf 14362787926)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 15101206729) (lf 16577781943)) (node (node (lf 647215) (lf 125359358771296) (lf 647215) (lf 647215)) (lf 12953460911) (lf 14967070875) (lf 3293449)) (node (lf 7822230218758660702340) (lf 69823216705567) (lf 1876069) (lf 10470088732)) (node (lf 8191210140627843104918) (lf 40136939708425) (lf 15906726117) (lf 117658213859356))) (node (node (node (lf 4630683653) (lf 1695939) (lf 4630683653) (lf 4630683653)) (lf 129205167055019) (lf 8043744303020015894674) (lf 17114816699)) (node (lf 3288604689) (lf 12282405043) (lf 14295867549) (lf 3326231)) (node (lf 18143619768341) (lf 140200551833759) (lf 495453140528414758) (lf 13422878792)) (node (lf 123708011454623) (lf 647245) (lf 9298226494919463764140) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 13893173320) (lf 1368199) (lf 1368199)) (lf 95119232770189) (lf 47834259308566) (lf 69826371108926)) (node (lf 10403111059) (lf 99517749035156) (lf 105784551419033653416149022) (lf 3211583)) (node (lf 120409073868947) (lf 581699) (lf 128108608659657) (lf 16912539772)) (node (lf 15235113123) (lf 1053962173398220994) (lf 16040960177) (lf 125356405981236))) (node (node (node (lf 9887797112474236461060) (lf 15436734566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449600047) (lf 123709622493385) (lf 17249050849)) (node (lf 83418980732527781374738436) (lf 105015911211163) (lf 15101321425) (lf 3277151)) (node (lf 4228128799) (lf 112713432342661) (lf 16040960235) (lf 123155503644696)) (node (lf 125906229436579) (lf 663631) (lf 67076786634802) (lf 16912924796)))) (node (node (node (node (lf 1335431) (lf 116561118134336) (lf 1335431) (lf 1335431)) (lf 1368201) (lf 1728595) (lf 8389615723)) (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (lf 1450157) (lf 16980386011) (lf 3326221)) (node (lf 10256524826167014998022) (lf 106115691405487) (lf 486445941139456068) (lf 12080701492)) (node (lf 53330676293663) (lf 57729796874249) (lf 130307900350637) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 5704925204) (lf 8389607532)) (node (lf 14026940553) (lf 12550856883) (lf 1008926177527169180) (lf 3178789)) (node (lf 13745371906056) (lf 1581121) (lf 135805726941351) (lf 1695879)) (node (lf 123708011454621) (lf 876611) (lf 13503584176538449985582) (lf 139649520484396))) (node (node (node (lf 9739988966106397196292) (lf 125357748158536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1062946280693907596) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (lf 46730922074131) (lf 1581239) (lf 140202833862875) (lf 3227973)) (node (lf 144131132739452940) (lf 1630403) (lf 15638257865) (lf 94568200896536)) (node (lf 55528357404707) (lf 5436448781) (lf 1153052362330144976) (lf 12483739706))) (node (node (node (lf 95118293082253) (lf 17047347326) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 1008925627905638552) (lf 3162371)) (node (lf 99516339626131) (lf 1126004372998078634) (lf 9445746397715736690848) (lf 3309933)) (node (lf 4228112407) (lf 117111747289221) (lf 16040943787) (lf 139648178307096)) (node (lf 12148056197) (lf 1712335) (lf 2023603) (lf 13087752250)))) (node (node (node (node (lf 873787397950718084) (lf 126456722931776) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 6107619411) (lf 8523833435)) (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 1581233) (lf 16980336797) (lf 3260687)) (node (lf 118209782161559) (lf 140200686117039) (lf 130307497435301) (lf 12483354682)) (node (lf 53330676293661) (lf 468418346611146760) (lf 15906676909) (lf 102266124582956))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59926672416805) (lf 119311307415701) (lf 1024108)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 1135030265628426396) (lf 3326247)) (node (lf 10805780617) (lf 35738289045536) (lf 9076843046387410583718) (lf 14362402902)) (node (lf 2885984291) (lf 1679555) (lf 17114718439) (lf 12080144436))) (node (node (node (lf 10268778629) (lf 14228774996) (lf 10268778629) (lf 10268778629)) (lf 3288719403) (lf 9076798002144061472918) (lf 9445881518900173848766)) (node (lf 46731190542357) (lf 1482905) (lf 8265145767599913156766) (lf 3244363)) (node (lf 17594132365324) (lf 55530505183301) (lf 1908937) (lf 105563317338136)) (node (lf 55528357404677) (lf 1712333) (lf 1153052362061512880) (lf 13423263816))) (node (node (node (lf 918820095555379332) (lf 126458065109076) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 8255168603) (lf 3252619)) (node (lf 117108525703317) (lf 9224227823600260169882) (lf 6913024035) (lf 3309935)) (node (lf 12819112095) (lf 56630687899719) (lf 59930565189677) (lf 102265050841116)) (node (lf 125906229502117) (lf 1712209) (lf 1859795) (lf 116560715481146))))) (node (node (node (node (node (lf 548899) (lf 138550948364346) (lf 548899) (lf 548899)) (lf 1324114368627269638) (lf 14027432137) (lf 17114783959)) (node (node (lf 385031) (lf 126458199326806) (lf 385031) (lf 385031)) (lf 11215908654132681342992) (lf 1794203) (lf 3178761)) (node (lf 117110136348821) (lf 69823350956079) (lf 15772475619) (lf 10200743943)) (node (lf 12819095703) (lf 8486466157489704943750) (lf 68726792233005) (lf 10469629980))) (node (node (node (lf 2483134469) (lf 647235) (lf 2483134469) (lf 2483134469)) (lf 129204227498147) (lf 14295916691) (lf 16980598971)) (node (lf 2214731785) (lf 3557187619) (lf 15101173917) (lf 3211543)) (node (lf 7896026202252887867526) (lf 140200551866543) (lf 1062977070777794724) (lf 1105987)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 139104127590573) (lf 13892943916))) (node (node (node (lf 581639) (lf 17046683715) (lf 581639) (lf 581639)) (lf 486415151055273996) (lf 52232641372183) (lf 69827176546398)) (node (lf 5570207763) (lf 3557179412) (lf 69825498701911) (lf 3244337)) (node (lf 102814874558611) (lf 1153027620231053472) (lf 7047274569) (lf 15435874311)) (node (lf 11476967587) (lf 1794243) (lf 16040960233) (lf 116560312827956))) (node (node (node (lf 13490135177) (lf 15301640271) (lf 13490135177) (lf 13490135177)) (lf 7449468971) (lf 123709622509769) (lf 17249067233)) (node (lf 46731190509573) (lf 549473243359494170) (lf 53332622835744) (lf 3293521)) (node (lf 10537312397) (lf 97926681079912863791333380) (lf 8255299691) (lf 13892780056)) (node (lf 15369281699) (lf 1941709) (lf 811091) (lf 15033876576)))) (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 14027399313) (lf 16577650871)) (node (node (lf 9961593105864873607174) (lf 126458870415456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450159) (lf 14698569883) (lf 3326217)) (node (lf 1237015) (lf 11732417495893935505438) (lf 59930162520101) (lf 11543085063)) (node (lf 1318945) (lf 44535120453641) (lf 16980484331) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 14227767363) (lf 4630814725) (lf 4630814725)) (lf 837765199746654370) (lf 1744981) (lf 16846250171)) (node (lf 5436219409) (lf 12550840499) (lf 16980287645) (lf 3195163)) (node (lf 18143619751945) (lf 7084410014100092207262) (lf 468430992672604198) (lf 647175)) (node (lf 88521223381137) (lf 630851) (lf 1957999) (lf 125355869110316))) (node (node (node (lf 1630343) (lf 116561655005256) (lf 1630343) (lf 1630343)) (lf 130303739076749) (lf 51682885550102) (lf 141304358887647)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 981871590655615122) (lf 680003) (lf 15638257893) (lf 17046683655)) (node (lf 8338730055520019054755) (lf 1679437) (lf 17248936169) (lf 126455917625396))) (node (node (node (lf 9887797121270329483268) (lf 16912449615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 123709622493337) (lf 17249050817)) (node (lf 83418980840616371454885892) (lf 102816351084699) (lf 17248821471) (lf 3318163)) (node (lf 6375612447) (lf 125908377215173) (lf 16846266603) (lf 125354526933016)) (node (lf 12148121765) (lf 647239) (lf 2056439) (lf 17047142526)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 1044931881714614408) (lf 5839167571) (lf 8389615707)) (node (node (lf 1695889) (lf 138553766936676) (lf 1695889) (lf 1695889)) (lf 106114751766673) (lf 15101288605) (lf 3162383)) (node (lf 10256777031044682629126) (lf 106115691405471) (lf 486445941139456036) (lf 1490951)) (node (lf 35736342732825) (lf 468418346611163204) (lf 139104127639725) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (lf 26941055131685) (lf 46734747664404) (lf 8389607532)) (node (lf 11879587985) (lf 12282388643) (lf 1135030266031145116) (lf 3211559)) (node (lf 17593863946248) (lf 35738356162593) (lf 9076870068535266394310) (lf 14227767303)) (node (lf 123705863905425) (lf 876635) (lf 16040943847) (lf 12215287860))) (node (node (node (lf 9740205138888510980100) (lf 138551887888456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1062944631225090188) (lf 8191327264458147414166) (lf 9445881521099734106302)) (node (lf 29139004465171) (lf 12953510041) (lf 140202833862871) (lf 3211591)) (node (lf 144131132739452940) (lf 1728707) (lf 15638241481) (lf 98966247473176)) (node (lf 55528894275619) (lf 7315497029) (lf 1153052362330144944) (lf 12886392896))) (node (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 16040452267) (lf 1008925627771322520) (lf 3187075)) (node (lf 117108525670547) (lf 1126004372998078618) (lf 1859683) (lf 3211631)) (node (lf 6375596055) (lf 125908377182341) (lf 9224444023324234498218) (lf 94568469331996)) (node (lf 15369412773) (lf 1695943) (lf 2056419) (lf 109963645616186)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 10994736881380318601250) (lf 5839151123) (lf 8523833403)) (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 1450129) (lf 15101239501) (lf 3293455)) (node (lf 118208171532435) (lf 140200686117023) (lf 1062977070778040516) (lf 12885426183)) (node (lf 35736342700049) (lf 114912455614601) (lf 16980484301) (lf 105564659515436))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 59926403915789) (lf 14295802005) (lf 17249050861)) (node (lf 1204243) (lf 6863008549520194945170) (lf 1826911) (lf 3195179)) (node (lf 1269787) (lf 35738289045536) (lf 9076870068535266164902) (lf 15033171975)) (node (lf 6644080675) (lf 1794253) (lf 16040911023) (lf 13087703092))) (node (node (node (lf 110511187370117) (lf 14362001487) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 29138736029701) (lf 1581209) (lf 9371954918371161129118) (lf 3260747)) (node (lf 88521223397517) (lf 55531042054213) (lf 1925227) (lf 10201096216)) (node (lf 55528894275589) (lf 15906513101) (lf 1153051262549885104) (lf 1491023))) (node (node (node (lf 139271) (lf 138552693194836) (lf 139271) (lf 139271)) (lf 1450033) (lf 6376087579) (lf 3285391)) (node (lf 117108257235077) (lf 1564735) (lf 7181459491) (lf 3342703)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 68726792478765) (lf 105563585773596)) (node (lf 125905692565637) (lf 53331750395977) (lf 1859763) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228624e84b10799 0xd1a1e4c3c90039 0xbb412a48a3836a 0x1a5c38186c2914b) (w 0x175a361c08f050a 0x18243ee48a7852a 0x18da455c6551153 0x2d410b48ad8c32)) (q (w 0x243428682816b 0x104414f85dc8d07 0x22c613f8338915f 0x1b72459c5790c6d) (w 0x241dc867b0e02 0x24c04a832e916b 0x125425283cc916f 0x126425583cc9173))) (q (q (w 0x22f615282c49177 0x22ec3c280e9109d 0x1fdc15282c71142 0x16e44268825064a) (w 0x19ea45fc7dd1156 0x1f0233dc0090cfa 0x1a6233ec659117e 0x2404786790e0a)) (q (w 0x23060ce833a917f 0xb6c40748c385fe 0x214c45087851186 0x209442685b91172) (w 0x22a445586590cfa 0x214e03a82588cfb 0x186431c48a9853e 0x230e19287f71157)))) (q (q (q (w 0x8ca462c1a10675 0x231e12c8255038e 0x1962464c2a5058d 0x19f442b86091186) (w 0x16740fe85208cfb 0x6b40dc80a09187 0x233614c83469197 0x1f72109c1c90425)) (q (w 0x76c162467d8cfa 0x234603a80bc919f 0x1a82469c1d10589 0x18f2350c08f0d0a) (w 0x1c0c34348d58af2 0x235e04780570d2e 0x28246cc4170869 0xb643ee48db836e))) (q (q (w 0x237e211845491bb 0x238625384970799 0xd02471c42308b1 0x131c27248e5832e) (w 0x14042a7853891cf 0x23ae2ac852091d3 0x1392476c6270c05 0x108c22d48ef833a)) (q (w 0x23ce310864091e3 0xee434c87050db5 0x6140a748f5811e 0x23e614e85dc91ef) (w 0x23ee3fa871d0039 0x7247ec427019d 0x217405048ff81e6 0x150c28c49018e72))))) (q (q (q (q (w 0x20c400e490389f2 0x241616f87ba9063 0x1c1435f490785ba 0x24262d386408d7f) (w 0x242e14a829d0f3d 0x1abe35387050d5d 0x243620686710bbd 0x1102487c59d0532)) (q (w 0x23fe2fe850511fe 0x282488c5a10c81 0x5f4050428d851a 0xc5c050491384de) (w 0xd4c1aa83a6922b 0x189c17b4917803a 0x246e1b785229233 0x18da48ec5ef05ed))) (q (q (w 0x116a48fc6130b06 0x195a490c3810c16 0x8c16549238b7a 0xa542d085de924b) (w 0x24a62cc8520924f 0xb32495c5a70a41 0x140428f492d83d2 0xaf415d801c925f)) (q (w 0x24ce17f82f69263 0x28249ac22504a5 0xf3249bc31d063e 0x87a49cc6230c4a) (w 0x87e12082470ac6 0x192a123c2890141 0xc5448a4563898e 0xee434286e2922b)))) (q (q (q (w 0x89417d46858d5a 0x24f605483409277 0x196249fc1450141 0x198c4a0c4d70c0e) (w 0x251601082ca9287 0x251e19383290141 0xee24a4c32105e9 0x141429046db8db6)) (q (w 0x253611080a09297 0x23ca4a7c38108bd 0xdbc28f46658cca 0x24fe110893e92a3) (w 0xbda4a4c2211291 0x2844a9c1450646 0x179431c49559292 0x2566336891092af))) (q (q (w 0x256e2e0828f0bb9 0xb924aec66d10f1 0x17ac21b495f8c3e 0x258e0718961858e) (w 0x25961cc80ab072d 0x14524b3c4170895 0x8124b4c5610aca 0x184c31b496b8376)) (q (w 0xbdc246865e92db 0x25c6382867892df 0xee24b9c4f90a2d 0xa3233bc6770db2) (w 0x1884491428d8542 0x25d62fb86569247 0x25de2de820f0a71 0x25e602f8371074d)))))) (q (q (q (q (q (w 0x147a4bdc0ff0881 0x25fe2c6897d8a06 0x1152147c28f0141 0x17524c0c4d30852) (w 0x26162dc89838b1e 0x148a4c3c11b08b1 0x148a4c4c1f906ee 0x262e280836f0a9a)) (q (w 0x26360ff81eb0039 0x3b433a87030d45 0x1bec36746a38012 0x23c188898f8d3a) (w 0xf9c2b883cc9323 0x265607182ca9327 0x24e632083e11271 0x145c4cbc5e10c6d))) (q (q (w 0xe042a6853c9333 0x236a4cdc5010c16 0x8a412b48db8356 0x22e628188b8933b) (w 0x1b7a4cfc07b04b1 0x224a33fc3b90cfe 0xa742ef46df8cda 0x268e07488c89343)) (q (w 0x1e5c31386211012 0x10da4d2c6210fa6 0x153c29049a781c6 0x26ae2ad85209353) (w 0x21d431188a11349 0x10e2450c6211092 0xd7c21c49a586b6 0x4ca4d7c0e9135b)))) (q (q (q (w 0x13e428a49b18342 0x26d620b84329367 0xee24dbc1970675 0x7f416646dd8dba) (w 0x26ee16987ee9373 0xd02450c6211142 0x46406749bd833a 0x27060ed88bc937f)) (q (w 0x22024e1c4f90a55 0x188c42488a11176 0x23a45dc62110ea 0xa2c05046998d32) (w 0xdf429749c5852e 0x27262f58434938f 0x15e429249cb8592 0x273621c863506b6))) (q (q (w 0x10d24d9c35f1365 0x27364e689cf8bc6 0x4e24e8c35f086d 0xbfc16749d381c6) (w 0x275e2ba85d893ab 0xb324ecc0db058d 0x1b8c1dc49db855e 0x27264e482c68dc7)) (q (w 0x142430149dd81d2 0x16f429b49df8c0a 0x1c0434549e18c0a 0x1b5638086d48d17) (w 0x278e38186750011 0x107620e84c10891 0x9424f2c225039d 0x14824f3c1e3044a))))) (q (q (q (q (w 0x15d411849e983f2 0x140428185c493d7 0x27be4ab82c693db 0x2824f8c0e31391) (w 0x14044f049f38e3a 0x27de309863893eb 0x12da4fcc3dd0bbd 0xb1225bc4bd077e)) (q (w 0xf2c25944bd92ae 0xef41e384b293f7 0x27fe20b844c93fb 0x18e4500c5e30865) (w 0x28160ed84bc9407 0x28143b74a079036 0x281e4f88a0705be 0x28261fd83f50bb9))) (q (q (w 0x7441ad88d50a4d 0x281c2ac84bd1406 0x282e2818520940f 0x283e2ac8a0d8b1a) (w 0x196a508c0e911b1 0x28232dc65d0bde 0x1d7232ec32b065a 0x136432d4a1385aa)) (q (w 0xe8250ac28d126e 0x115250bc35306aa 0xf3250cc4830902 0x17742ef83e70ada) (w 0x28762ac85269437 0x146250fc11908b1 0xbea218c5e70862 0x58e03c81631262)))) (q (q (q (w 0x288603c81f104ad 0x196a511c0510751 0x6e446589370b82 0x16442ed4a2589e2) (w 0x157450d4a278b72 0x28ae03280bc9453 0x28b614c855d1411 0x28a63d387a31451)) (q (w 0x16e451482a11429 0x1c443d1849711c2 0x1dea50ac40d0f4e 0x28b43ed88e113ba) (w 0x19c42068299144e 0x15442de85dc9453 0x1fd4470877c945f 0x28c618c83468feb))) (q (q (w 0x28a450a89dd0eed 0x27dc3da4a158ce2 0x24c43014a29942a 0x121419985350a62) (w 0xd1c10b83c70906 0x1d412780730976 0x6e403285c5017a 0xf9c04880950126)) (q (w 0x285c1bd83aa8667 0xdee1a9837a9467 0x3a451ac0e30ea5 0xe941aa89ef11c2) (w 0x10bc519847306f6 0x10342ae85df07ce 0x49c48a818c9467 0x13d43018467057e))))))) (q (q (q (q (q (q (w 0x232c05085350a62 0x120413d82df0b8a 0x85c2418485090e 0x3c00881f11436) (w 0xccc519800d0016 0x177c2ee890f0b22 0xa641608a2d0aba 0x18cc2178671081a)) (q (w 0x1d844708752824f 0x19c4f780e901c6 0x15742ef8591024e 0x19c45168299081a) (w 0xfa403a84ba824f 0x285c50d418d817a 0x28540938a288667 0x12ee03a8168824f))) (q (q (w 0x12ca298c40f11a1 0xbda29ac3bb0786 0x24c2465c485090e 0x121c465816900f2) (w 0x5a449f825491a3 0x12dc46884b307d2 0x12ca487c53513fa 0x2344487893187ce)) (q (w 0x1f52487c9fd096e 0x285648a893f9156 0x14c614c81b30a61 0x96250bc7191429) (w 0x10d40e885e31166 0x28a606881671396 0xbce17c85fb05e5 0x5840d480a10442)))) (q (q (q (w 0xbe625b8535121e 0x12dc4558a290faa 0x2782487c633085e 0x272a4bac5bd12ea) (w 0x28ce0718a2d83a2 0x243c0268709042e 0x12dc29882990aba 0x14c450b8633085e)) (q (w 0x18cc2178535096e 0x194298c12705be 0x10bc29a8a150f36 0x1e6c29880490c66) (w 0xa644874a15824e 0x14c40248a1500ca 0x14ba093c1270f36 0x1bec34e4447888e))) (q (q (w 0x1a764c7808e8a63 0xf041f388a5118d 0x28a40b484870966 0x2540d9829700ea) (w 0x1bee319842f096e 0x115e22b85f308b9 0x74412985e31165 0x11764e58229086a)) (q (w 0x432487c0e313dd 0x23840b480190022 0x51417982290496 0xa2c0da80a1122a) (w 0x49c3eb410d852e 0x22940b44127940e 0x69c4a682548497 0x149a0b2c165035e))))) (q (q (q (q (w 0x1aca4a6c59d03e6 0x2452359c6970e06 0x18cc21785350df6 0x263e16f87d68df7) (w 0xf9c4cf81f10039 0x5a4259814713ce 0xbe40d9807511a2 0x12dc51489fd0df6)) (q (w 0x137a17cc633085e 0x115c22d84810c0e 0x10d420a84170e7a 0x13c04c870901c6) (w 0x263c23b82f90096 0x1f5c319842f0a6a 0xbe63eb8293024e 0x11de271838b0891))) (q (q (w 0x287225bc6b3011d 0xbe449f46b38af2 0xaec4f5865685f3 0x51417982f70bea) (w 0xc641488669051a 0xbe43cd42918c5a 0x10c421942f9940e 0x206c2a4835f0df7)) (q (w 0x3440b48147131a 0x1c8440681d11396 0x26342c88256931b 0x1fc4114862f02c6) (w 0x1dfc47081b11156 0x204c390880f13ba 0x6c617c8127101a 0x24541fd83f50bb5)))) (q (q (q (w 0xa641a3824b00ea 0x23842ca8898931f 0x184c219884906be 0x28562bc86350bc6) (w 0x8a4317816304a9 0xb7c0d84a1791c2 0x6c4487875c8363 0x228c18c8a14943b)) (q (w 0x28a40da8671131e 0x2384071845c836b 0xa4c0da87290e12 0xd7c2ac8868836b) (w 0x18d443485790a4e 0x7442f1835b06be 0x38c4e584350872 0x9420dac1b50ece))) (q (q (w 0x8a43178163145a 0x2094071810d11c2 0x6d442687630e5a 0x2732086c42f0582) (w 0x7441af88030a06 0x1fd407189cb0872 0x54445587fb0eb6 0x58c487876282c7)) (q (w 0x1acc3c8410d821a 0x178c1ad835f0c6a 0x272c21a843903a2 0x27743a9878501c6) (w 0x49c17c8a1d021a 0x17d417a410d8362 0x58e0e58602824f 0x195a0d8c2911461)))))) (q (q (q (q (q (w 0x18bc2b68571024e 0x281c086879a824f 0xf74018818c821b 0x51c2598259003a) (w 0x1d4112899302c2 0xbd417b88cb0536 0xad4316832512aa 0x149a0c6c53513fa)) (q (w 0x22ac3f841b58b3a 0x10bc086818d0397 0x92a0c6c7210c66 0x16bc03a85db0172) (w 0xc8419186490142 0x38c3ae40b985fe 0x7444c689cb02ca 0x232c25983e9133e))) (q (q (w 0x10bc29a8a290172 0xad431986730e42 0x184c31a8579021a 0x281c485818d1042) (w 0x154413b85c482cb 0xfa450d85db04aa 0x232c25983c107ba 0x14d44fe8a290172)) (q (w 0xad43098633085e 0x15e40b2880f1216 0x19cc3908a070c6a 0x63441086130c66) (w 0x176a05cc1cb021a 0x2e20b2c3dd07ce 0x72a05cc10d05aa 0x1c84409880d142e)))) (q (q (q (w 0x204c40688e10b22 0x16e432b40b98172 0x18bc11482f4831b 0x242a125c2b50397) (w 0x27ca05cc0b9140e 0xb5405c42918ff6 0x27743bf40b9821a 0x182416740b98172)) (q (w 0xbe6025804d0ea2 0xc861f383e904a9 0xc8e24284810cb1 0x2e608682d50171) (w 0x1e7c16b890f0ea9 0x2e6503810d0172 0xbd2086c62f05e9 0xa6c12342d7844a))) (q (q (w 0x1c0c3798588848f 0x1ad214dc3b90db2 0x240f086750e06 0x14d62f4851688bb) (w 0x14e22c4c5a304a9 0x14140e746758bee 0x2de05b89128d67 0x2236cc35f072d)) (q (w 0x38c46446798cf2 0x228e2f885248de7 0x197a187c69d061d 0x28c234ec6090c5a) (w 0x25c435348e18cd2 0x14c404746a78012 0x182c1c085368a63 0x25c627c852c9227))))) (q (q (q (q (w 0xe124c6c27713d5 0xfec2e2438586aa 0xe0e1aa83828b8b 0x13721c3c355070d) (w 0xd5c21644dd87f2 0x137e1fc84de885b 0x4a2109c2730425 0x12c09141298096)) (q (w 0x49602581248247 0xde2209c3f50825 0xc9434e437986a6 0x263e1fd89ec8d3b) (w 0x101208bc043022d 0x11c1bf440587da 0x156020805486ff 0xd9202bc04100ad))) (q (q (w 0xd2c1b443658696 0x133e1f884ce86d3 0x1342266c3f10999 0xd2c1b344d187e2) (w 0x100e1f6840286cf 0x81a2dac3f30b69 0x10c08a4207808a 0x8160228204822b)) (q (w 0x2522496c2b11259 0x150c4b94949856a 0x261633089849327 0x25aa4cec5971339) (w 0x11c44bc496b8082 0x1fd63fd87f492f3 0x22e2470c29911c1 0x10446b48b986b2)))) (q (q (q (w 0x23fe1ac88fe91af 0x24e24b7c63112dd 0x19c4512493986a6 0x255615a8954939b) (w 0x6c2199ca090665 0xf1c46841b191c2 0x26340800891a3 0x23a340c69b011d)) (q (w 0x1a7c04746978d2e 0xee637083b8811f 0x19e234bc7030d2d 0x1c1436d46798e0a) (w 0x1a7e38086a48d37 0x1ae2352c7010d51 0x1bbc34646a98e02 0x1ae637786e68d1b))) (q (q (w 0x23a004c6ef0011 0x1bbc1dc408f8dde 0x1a3e368868e8773 0x1ab234ac6d10d29) (w 0x1b4435e46ad8da2 0x1b2e36886ca8d7b 0x721acc3590039 0xef400e435386a6)) (q (w 0xd5e1ab801c877b 0x721a4c3490039 0xf1c00e435586aa 0x1b46392801c878f) (w 0x7236dc82b0039 0x209400e46e1905a 0x1bbe3d1801c8dcf 0x72380c8490039)))))))) (q (q (q (q (q (q (q (w 0x1e0c00e4703907a 0x1c96420801c8e0b 0x723c1c8350039 0x203400e47a38f7e) (w 0x1f6e3ed801c8f7f 0x723b0c7610039 0x20e400e480d908a 0x6600c83cc803b)) (q (w 0xf32008c0110799 0x1ca41e6401b8036 0xfbc1a6837e879b 0x1b8639a86e086ff) (w 0xe0a1c2c3f70709 0xfdc1c3438387ee 0x84e0268212870f 0xd521a4c7270691))) (q (q (w 0xfc3684355809e 0x1b6e39986da8da3 0x1b9a1e6c7350799 0x1c4437746e78e5a) (w 0x1c063a887008ddf 0x1c12381c7450e05 0x1d2439247058e1a 0x1c4639e87828e1b)) (q (w 0x1e8a392c7391061 0x1c843df47298e2a 0x1cb638c87da8e43 0x203239cc7090ec1) (w 0x1d0400e473d8e9a 0x6c633481b0803b 0x89411480190e41 0x204c11480111026)))) (q (q (q (w 0x1b742c081e08e83 0x7864f1867b0d6a 0x88411286e10141 0x1d8600c87248d6b) (w 0x14fa3c1c14d078d 0x110229dc53b0be2 0xaec17d453f8bf2 0x2840a282f28f47)) (q (w 0xaf447e47bf922a 0x20362fa891c8fb7 0xa2e14582970f7d 0x1efe318878305ed) (w 0x209615382a90cf5 0xf1a415c0f3137d 0x180a416c2bd0576 0x182c1c248318a06))) (q (q (w 0x6241ac45708b2 0x6a0e5c2bd0396 0x177a41cc225021a 0x14da41ec4110cce) (w 0xde22e1c6050b86 0xf8e291852107c6 0x1392420c4bf0cb1 0x6c3b04845897e)) (q (w 0x6c00c87048ec3 0x6c00c88fa9093 0x6c00c873891c3 0x6400d86ee923b) (w 0x24360821c8ddf 0x1b0607182c6843b 0x6c00c80110e41 0x640088728937f))))) (q (q (q (q (w 0x106c21a49eb8036 0x27ce00c870293db 0x167c377c0110ddd 0x132c47a49fd8f4e) (w 0x444704a078986 0x282627c852e91c3 0x285620083ff140d 0x1cb250bc0dd0869)) (q (w 0x1f8400d80110032 0x6840cb878e9437 0x27ae3e289ea943b 0x19de20186770dc9) (w 0x1b9618383090d01 0x4d602180410269 0x2122512c4090bbd 0x204c4df48498022))) (q (q (w 0x28a618289b6937f 0x1ba23b0c0110ec1 0xc3432546ad8d5a 0x1ae635c86ba861b) (w 0xc32356c6ad0805 0x17b2186c61f0996 0x191a516c34f06a2 0x45a518c3f307e2)) (q (w 0x106421a46a78d4e 0x64c0bb8132946f 0x19bc33088209473 0x28f633688629477) (w 0x28fe0c983030675 0x29061a7834b086d 0x14c437688d90999 0xfc427344cd946e)))) (q (q (q (w 0xd6430146ed87da 0xf4421c4a3786ae 0x1b7e33086de9487 0x1060218041026d) (w 0xb9a522c2630c91 0x189448e4a47854a 0x4ca48ec7670c46 0x6841a04a4982ea)) (q (w 0x188c31289ea9497 0x293e2cc8790949b 0x27ca528c5990f99 0x21a42cf801b0022) (w 0x294e2cf89be93e7 0x24724f9c59913e5 0x189431187670022 0x1d8642e8760923b))) (q (q (w 0x6c00880190e79 0xf640364a5590e2 0xde21ecc2430482 0x67c3404a578aae) (w 0x253e305894e94b3 0x296e1a7834b0865 0x29761f683f109c5 0x1e3c07a81030039)) (q (w 0x1bd61dc86f494bf 0x183428482110a71 0x16e431486548423 0x298e27d851494c3) (w 0x5ae0b5817709c9 0x17b214bc29710a5 0x3d416645658aca 0x1dec081872c94cb)))))) (q (q (q (q (q (w 0x29a628288c294cf 0x29ae28a85e70865 0x1102536c5af0a55 0x18240c64a6f8bfa) (w 0x29c63178667064a 0x148a539c4d711bd 0x22fa53ac36f14de 0x23c2088c1130222)) (q (w 0xa3a089c60f023a 0x724118428f853e 0xaf40a382f694ef 0xb5e15d82d694f3) (w 0x29da164c1df0591 0x65419d4a7784e6 0x1f5430c87ec94f7 0x29fe238844094fb))) (q (q (w 0x2382494c5591251 0x140429e4a818956 0x29b653686549507 0x190449c85f70a3d) (w 0x6640994a858b32 0x1fec24c8a80950f 0x2a2632086231503 0x2a02545c6230c81)) (q (w 0x14aa540ca890b1e 0x9c42e24a8986fa 0x25ea138c5df0baa 0x141c3014a8d86e2) (w 0x11242f3852a951f 0x2a4e1b088249523 0x1b254ac4170891 0x237a54bc6970d22)))) (q (q (q (w 0xdf41cd4a99897e 0x45606081149537 0x8ca54ec19909c9 0x8ce12c82510ae2) (w 0x2a7e183830911e9 0xb12550c9970a29 0x34c1634aa38a6a 0x1a643408679104a)) (q (w 0xb1406f8824954b 0x12fc5364aa78596 0x132426088f494db 0x2aa60d183408983) (w 0x1102555c6170c71 0x38433c45f38be6 0x6842724aad81aa 0x2ac637584ce955f))) (q (q (w 0x2ace30a857f0c6d 0x2a9255ac1bb0589 0x1941d24ab783a6 0x2aee2ae85dc9573) (w 0x29e05580a709cd 0x181432a818b0cad 0x199c32a4abd8b7a 0x152c4fa4abf89ae)) (q (w 0x2b0625888e093eb 0x14042ce81f30a41 0x6a60d480a09587 0x2b02562c295133d) (w 0x14e2560c7fb093a 0x244a563c5b70a0e 0x6a2489c5b70a0e 0x152c49741a98366))))) (q (q (q (q (w 0x2b2e0ed82849593 0x1462566c1d70cf5 0xb1a567c2c50bd2 0x209433c8ad181ae) (w 0x249a569c1d703be 0x18144914ad58cda 0xb643ea49238cc2 0x36c56cc75b15af)) (q (w 0x2b762f482c715b7 0x274256fc55313c1 0x105421187fd01d2 0x2b861af896093a3) (w 0x4cc19d810f13a9 0x183456b875b032e 0xb1c15187d5041e 0x14b24eac80515b6))) (q (q (w 0x2b42571c26304be 0x2b8c340867b104a 0x2b9619d81910336 0x2960cd80a502b9) (w 0xb1c41286c71596 0x2b2a573cae303be 0x2ba656e854915c6 0x1ffc4e884650881)) (q (w 0xe741cd835b06fa 0x1b2457480af0152 0x35c06d80090eb6 0x1c6c3f98ae701a2) (w 0x77c0eb854915ba 0x1a02004c9af0ffa 0x14bc13682050d52 0x44c3ff837d0a56)))) (q (q (q (w 0x66c3ad846f0faa 0xd0419c8191032e 0x26f4400871b0ff2 0xe144d787fd0012) (w 0x1c740eb89d50a52 0x263fb854915ba 0x44e2508957100d 0xb1416580e90ffa)) (q (w 0x64600489bd1002 0x139405781790d01 0xcec0cdc26109d2 0x1fe40898801033a) (w 0x39433d87fd0e36 0xb2c15382a901d2 0x2438d87f3058a 0x2b6c16540098322))) (q (q (w 0x64657283388227 0x15c55281750261 0x2b8c33c8689014a 0x65c16383410552) (w 0x64456b875b01b6 0x1c6c3f987f90a86 0x75c004838915ba 0x4c2052c11303be)) (q (w 0xb3c10b810f00a2 0xa8c3ea820f0c1a 0x36c004855503a2 0xcec1a0827f05fe) (w 0x44c0528805032e 0x2656c80db058e 0x2964f186d306c9 0x1f52089c0db13dd))))))) (q (q (q (q (q (q (w 0x2600487f105aa 0x474307846511e1 0x64626184e48263 0x160c364c1db1545) (w 0x18542bd86368da7 0xf3415f8a368e37 0x42a38ec0190022 0x1c72085c0190022)) (q (w 0x11a4091471d8036 0x135c303845f08aa 0x6c1ab83550e22 0x73a3fbc3cd0032) (w 0x21220e7c27504f2 0xabc17b47898f12 0x79c1aa853c8ff3 0x1da2424c50103f2))) (q (q (w 0xd524e8c0e901b6 0xcc1bd49d5856e 0x135431586588067 0x4960c0812495b3) (w 0x24e432085f70a49 0x97445f41818b32 0x68c19b82e5037a 0xfec1fc8654917f)) (q (w 0x2b76159872095b7 0x8c2265c4cb0c95 0xe041d34ae584ea 0x2ba636586e295cf) (w 0x19223fcc6270ff1 0x4922d9c3070b66 0x66427440cd819a 0x19540c584dc824b)))) (q (q (q (w 0x1c40b44aeb8cae 0x18b4192865680e3 0xe601c837895db 0x271e2a284f9138d) (w 0x2bbe20081a309d1 0x2bc6215812108bd 0x14e2504c5451411 0xe0a579c5090416)) (q (w 0x164c3204383809e 0x2a0e2a78a8295eb 0x25f61b7855b12f9 0x2bde107860d1505) (w 0xbea2f8c5f10a41 0x341e587bf15ca 0x1efe0a682bd002e 0xbdc05e8161029d))) (q (q (w 0x1cc00680310492 0x13e42a285168063 0x6c00c870095cb 0x77c28c4af990ea) (w 0x127c00d4afb86c2 0x165c3204afd8926 0x2c061b7844095ff 0x2be2581c22905f5)) (q (w 0x1a0257cc8750022 0xce41a083010346 0xe160278384960b 0x2382027c04f070d) (w 0x1e9c37743878ff6 0x170e28385c28ddf 0x244a470c5991591 0x183c57849138aa2))))) (q (q (q (q (w 0x27f62d089fc9593 0x2992415c42b1055 0x14044d44a658566 0x2afe3038abe9353) (w 0x1efa4d9c5451365 0xa944ec47bf8c62 0x25d6302897495e3 0x2122562c5a31589)) (q (w 0xaec41c48498a9e 0x2961a580a49073 0x281a561c54b1585 0x10c0884a0787e2) (w 0x13061f884c08223 0x66a50ac3f11429 0xfc4266419b8dda 0xfdc1fd853a899b))) (q (q (w 0x18a43158386960f 0x4c3df4b098c5a 0xdbc2388a6e8f7f 0x29bc28f4b0b92a2) (w 0x16442db8576961b 0x164452a4b0f8452 0x78c4f24b118b46 0x6924f2c2bb0a12)) (q (w 0x163452a41a5896e 0x160431e44b78b36 0x14c435581169627 0x2c564fb87ec8d57) (w 0x190250fc42b143d 0x163c50d4b178b1e 0x43258dc49d1633 0x52417b410d8ae2)))) (q (q (q (w 0x8841284b1d8c62 0x2c6e1f38b1a963f 0x286a590c0b90fc5 0x2c8659084ad0936) (w 0x12c458d8a8b1435 0x1e8a545c66f093a 0x163429247a38c5e 0x14841f08a569637)) (q (w 0xcd45904a578a4a 0x2a2e54587ec9643 0x8b41794b219642 0x6cc590893f122a) (w 0x1c643f081a902c2 0x27dc3f74b219516 0x6c449f4b239516 0x2a2c38c87e11646))) (q (q (w 0x18a40c641b19642 0x24fe16d87b6831b 0x7d439641b18362 0x2a2e04786fc83eb) (w 0x2c86325826d0c8d 0xb2a591c07904b1 0x7644124b2583b6 0x17741ef85d6964f)) (q (w 0x2cae2bc88ac9653 0xbca596c8cf0fd1 0x3544f64b2f862a 0x2cc6071843481ab) (w 0x524318882d1275 0x2cce07288249277 0x2cd624c84ab1435 0x19024fdc3c113f5)))))) (q (q (q (q (q (w 0x36c1654b3787ce 0xdc408284409673 0x16ac2cb801a9677 0x9f41278576967b) (w 0x60c4aa8331039e 0x251c28587a30c5e 0x1ec03a801b122a 0x54007893b0576)) (q (w 0x91c4f341cf844a 0x2792127c145002a 0x73c41c49e58416 0x54007893b00f6) (w 0x73c0f18256839f 0x2cf45884839844a 0x54007893b1072 0x296c06c86789073))) (q (q (w 0x2cf626b838293cf 0x1e8a59fc0b91029 0x8940e7801b049e 0x93e00a800f1276) (w 0x73c0f183e704ad 0x16220e7c24f044a 0x127400d424f848e 0x25b443a42578962)) (q (w 0x1e8e59587fa8b13 0x1fee4368553160d 0x16223d1c7a310e1 0x1f841fc83fb0d3a) (w 0x162643887a30af2 0x1e8e3e282d30fc1 0x24ee2bc899303b6 0x1fea583c1db1325)))) (q (q (q (w 0xb4c3e247fb9276 0x198456d493b83b6 0xd7c4264adb8c42 0xf143fd89f2909b) (w 0x1a743f047fb8786 0x18dc43a8619070e 0xfe41dd83fb12da 0x2cae2bc83c3078a)) (q (w 0x16263d387fb0b11 0x25b23fdc3050671 0xa0c47a4b418af2 0x24ec4c9886c9687) (w 0x21c44f987e1041e 0x15e41e183c51656 0x2c422c4c5890f4e 0x16241e185a11656))) (q (q (w 0xe1c34e88748b13 0xeec1fd86190c26 0x21b61e183c507f2 0x2c8a49dc35f0a35) (w 0x27dc4384b2383e2 0x176c334866f10ea 0xfd41fd8813053a 0xd7c5014b2b8b12)) (q (w 0x2d1e0d186a0968b 0x21b631c886d0fc1 0x4e25a4c2ff1189 0x2aa2492c0df124a) (w 0x2d2e3728aa98506 0x209436e84c30c96 0x15f434e802d10ea 0x14d41c385190b0a))))) (q (q (q (q (w 0xb2c45e85e50bd2 0x156443481db058a 0xfe41dd83fb0fc2 0x1cc41f583c3078a) (w 0x1e8c43285411052 0x2b6a29acb2b0f4e 0x30c45f47a38c12 0xb9c01583390676)) (q (w 0x22f446483050c3e 0xfac186c2a5061a 0x1ad2398c8290e62 0x94c12c878900f2) (w 0xce419d827f033a 0x27c04b83c50776 0x19023d3c7350786 0x1e412c85d38ba6))) (q (q (w 0xbd417b86b5029e 0x27c04b87a705fe 0x189c2c487350786 0xfe41fb8ac9056a) (w 0x4541b186848e6b 0x10d4219816b10d2 0x33c42e85fd14ae 0x2abc3b380f111fa)) (q (w 0x186c30e844b021e 0x29e417f85630bc6 0xfac03c86e1028e 0x96426386271052) (w 0x5ae2c48253044a 0x343d3814f1265 0xeec12c816b00fa 0x16241e1809f012e)))) (q (q (q (w 0x1cd443085d30c4e 0xe1c15a86270b12 0x21943d188750e62 0x1f61e283c30776) (w 0x4541e884770d59 0x12bc42e89cb136a 0x25e27181d10896 0x1e2404b85eb0589)) (q (w 0x13940d1819d032a 0x7441e283c30776 0x6844328861098e 0x21d443084c709ca) (w 0x25e03e88650f46 0x27e0ff81eb0dc1 0x1e2208ac0e31361 0x265442e84af1672))) (q (q (w 0x5ae1e183c50776 0x1054235884d0865 0x47442e845f08ae 0x21a40b587670262) (w 0x25c564860f013e 0xb4c3e2807d03a2 0x1f8443883f707f2 0x1f6595886d0a6a)) (q (w 0x190204bc1ef13b5 0x189c320409f8cc2 0x21d43fd838702d7 0xf141dd87e10f46) (w 0x19b42ed827f0786 0x1f41fa858907f6 0x1f6595886d10e2 0x1d9a0f5c2d90fc1))))))))) (q (q (q (q (q (q (q (q (w 0x204c13f81eb1496 0x1754337866d10ca 0x16241fa83fb0bb2 0xa7440943bb80fa) (w 0x199c4fb88748787 0xfd42c4807d0baa 0xeee1dd887107f6 0x21941e1827f1495)) (q (w 0x162403e85d90776 0x7ac3b383fb07ea 0x7ae0fb892880fb 0x11221ddcb330595) (w 0xe3429543c386fa 0x34c06f8682871b 0xfae182833a878b 0x12bc24c84ab0f11))) (q (q (w 0x12b424d8a5487eb 0x2c3a1fbc87f0f2a 0x18bc44d87b30a0e 0x504357811687f3) (w 0x18bc58741418192 0x122c30143fb8a0e 0x11de0eb81e0886b 0x6400883cd146d)) (q (w 0x2b9a245c07d1196 0x28229ac06106da 0x1f448a40a180fa 0x174e03e89548b13) (w 0x22e2341c07d11b5 0x1f449c468580fa 0xa3603e828c8d5b 0x2732123c07d048d)))) (q (q (q (w 0x1f449b46af80fa 0x1cc603e89468dc3 0x2da32ec07d0cb9 0x1f400d40b780fa) (w 0xa2e03e828a8037 0x72a39ac07d1389 0x1f400c41cb80fa 0x4603e80108033)) (q (w 0x2a12147c07d051d 0x1f40d4476780fa 0x1c7603e871c8353 0x42a3d1c07d0fed) (w 0x1f40c0410b80fa 0x1e9e03e88388303 0x93a3e2c07d15f9 0x1f40e7424f80fa))) (q (q (w 0x1f603e8256839f 0x134212bc1d9156d 0x10ec29247e18de2 0x12ac4df47f78bfa) (w 0x1ea431089088ff7 0x16f429c481390fe 0x20e61308aa49053 0x1d82426c175026d)) (q (w 0x21862cb885d893a 0x219643c84a90f15 0x294a434c5c10141 0xad4301486d8b1e) (w 0x21d600d86e690e3 0x2782438c62d10e1 0x43c09b48b98aa2 0x16f42a885d4917f))))) (q (q (q (q (w 0x23f62de8abe91b7 0x24261b985a90a4d 0x6c48ac0110e19 0x6c1a949338032) (w 0xdcc1e689378032 0x6c00e493986ee 0x1c424a3c0190022 0x255600880190036)) (q (w 0x11024e2c46709e9 0xd5446f410b8216 0x11843e280110032 0xae44ea47c5893e) (w 0x275626d8ac8939b 0xfda529c9390a45 0x2a0a542c42f07ea 0xb3a4e6c20f139a))) (q (q (w 0x251a541c325056a 0x27343014ab78956 0x27362a785011312 0x286a0a0c1710281) (w 0x1dea564c49d0962 0x19d455f41b18362 0x154c2de853a8ceb 0x1f1624987c4957f)) (q (w 0x19d62de85530ce9 0x24e2031c0630141 0x2ec2eb4adb9062 0x1e8a57ec5d515cf) (w 0x6c38147a38022 0x282587c0110032 0x6439c4b2b835e 0x24ae0f9892a9667)))) (q (q (q (w 0x104a5a6c2ff0675 0x136c32a40bb8176 0x154c4534b4f8c56 0xddc0ff8524914f) (w 0x12ce1f084b296a3 0x197a5a9c62d14f1 0x197a5aac62b09b6 0xddc4bd445388a6)) (q (w 0x2d5e1fe839692f7 0x2825acc4b10021 0x6c5994b5b828a 0x2d762558b338022) (w 0x2d7e1cc896500a9 0x17e413c89870141 0x23f433a88af0cb6 0x135c2de85530cce))) (q (q (w 0x42451b467588d2 0x188c547498781f2 0xde401d89a896c3 0x13925b1c8e10b32) (w 0x1bec4d64b65832a 0x232447d46fb86be 0x2da61f08b6296cf 0xb125b5c3051181)) (q (w 0x27fc39d43bb8776 0x29ea5b6c043008e 0xaa45684b6f8612 0x26004880295a3) (w 0x72616781c905e9 0x27aa4d5c5991355 0x12ec0504b718b3e 0x18a25dc013028e)))))) (q (q (q (q (q (w 0xa0c1a040498092 0x10c023844e80c7 0x2dce1be8784889f 0x2d625bac4b115f1) (w 0x69c0b44b59893a 0x20cc263844896ef 0x21fa5bcc34d069e 0x91c12c4b7b93ee)) (q (w 0x69c5954b7d8b3a 0x2dfe1be83989657 0x2e0633c86b70409 0x2e0e20f80c10899) (w 0x13a25c2c6f70b69 0x27dc3e84b8787fa 0x2e2e1fa878a9713 0x2925c6c0af09cd))) (q (q (w 0x155c58540a587ae 0xdbc2ab83a09617 0x2dde0a28b76971f 0x1fea5c8c1750895) (w 0xde428f47fb8932 0x156c1d3437993d2 0x2b3a5c9c06706de 0xc143ea4b9583b6)) (q (w 0x2e66100872c972f 0x5a401e84870965 0x2b45c644b380f2 0x2e6e2d3816a971b) (w 0x2e620bec17d0661 0x6545a3433183da 0x2ade24c8ab6968f 0x24d22c5c6f50b15)))) (q (q (q (w 0x2c0c00c41e983d2 0x27f237ac2bd028e 0x127400c49358b1e 0x8840be816900f6) (w 0x51c53c82fb0452 0x5f631380f1057a 0x12744fec58f0ec1 0x115a581cb370c82)) (q (w 0x60c0a744578236 0x60e06c89ec829f 0x24e22c5c3d30b15 0x2ec2eb49ed8932) (w 0x142415d88ec8177 0xbd40a782fa9733 0x210c3098a2c829f 0x2e7e2c78946973b))) (q (q (w 0x2e8641281d30589 0x1a644e480eb13ce 0xce414082830d02 0x79c39649e796de) (w 0x164c2ac892913d2 0x1a625d1cac90a06 0xaa407586791552 0x76c16282cb054e)) (q (w 0xc1c53c8ba30fd2 0x2dbc31389e705fe 0x27743bd830d0faa 0x1f5c3ef87d90e2e) (w 0x7d60f281f49553 0x2c7a5d1c2dd0f6d 0x267456442898512 0x5f439681f100f2))))) (q (q (q (q (w 0x1e6c18687d50f4e 0x18cc4ee8aa90ef6 0x1f5c3ef87d90e2e 0xb643f18ba305b2) (w 0x26760f985f082fb 0x2aa60e981d90d45 0x19361f983f10c99 0x13a258fc2dd0f8d)) (q (w 0x152437d4ba5815e 0x270e2a189c28df7 0x5f45d3c2d91629 0x1b262a486c882fb) (w 0x3941ea823b00dd 0x1a440a1815902b6 0xeec29886970d62 0x644274819b015e))) (q (q (w 0xc34184806f860e 0x1c5c568833b0682 0x50e0ce87df0fb2 0x1a643408ad30775) (w 0x12bc0a1877a87ab 0x1de20a1c2d902fa 0x50c3db417d85ba 0xb6458a82dd05b2)) (q (w 0xb643f382d90fae 0x1a4616e87ca8287 0x23fa34bc2d90fcd 0xb643f746b181fe) (w 0x1c1a0a1c14315a7 0x4560218737022a 0xd2c41789a70ebd 0x8a451049a7869e)))) (q (q (q (w 0x1bd459987390b2e 0x1e9c31384b1093a 0xc44294a218c66 0xbd43b087250b56) (w 0x18cc3d3824b14f2 0x189c4a989491202 0x2d2c4f347a7856a 0x279e51087549293)) (q (w 0x1d6c16288251292 0x269c52e80eb061a 0x50c4e480e3022a 0x74c33d89489443) (w 0x3ac3ad8a2113ce 0xc344e4818301c6 0x50c4d3811514ba 0x1ea412b8aa69293))) (q (q (w 0xad417b81490f4e 0x66c05783fd0fc6 0x13a417f830704fe 0x68446286270682) (w 0x2dbc4a487690ffa 0x269c08a8a5d061a 0x28d44e442578286 0x1bc1a047a793ba)) (q (w 0x6844628ad100df 0x95c3d387690f16 0x269c08a8a5d061a 0x2a9208ac14316de) (w 0x21e212bc0a90046 0x50c08a876d13e2 0x1e9e4fb8772822b 0x2dec08a814313e2))))))) (q (q (q (q (q (q (w 0x12745994115822a 0x8a412949498962 0x2c9c4ca49e78b2e 0x2da44704a218d82) (w 0x2c0e3138b02946b 0x2c9e1018051042d 0x2d0a454c8a90ba5 0x12744df4b439566)) (q (w 0x1a3c3744b4b8962 0x290c1c8840300ae 0x10e427481390156 0x50c4f8875c8157) (w 0x45608a868f902a 0x14b2521c5af0bb1 0x20b417b4b6984d2 0x1d625d4c6310292))) (q (q (w 0x2eb63ab8bab85a6 0x2eb25d7c1431755 0x1f2a5d8c1150286 0x12c42454bb3918a) (w 0x1f242af860f00fa 0x139427484c7142a 0x189c3de87130f96 0xc1c3db87b9056a)) (q (w 0x6845d982ff060a 0x12c44f5407d8f96 0x163c4eb448b893a 0x2ece13b85c493af) (w 0x13a41fe89d70915 0x189c4a9828f0aba 0xbd44a9c715056a 0x1edc3dc82b50c4e)))) (q (q (q (w 0x1f0419d82ff060a 0x1f2c5d881a100fa 0x94055407d822a 0x275e06e84390272) (w 0x2ec40d0807d0ef2 0x1b0a03ec1150f96 0x23145d84a45948a 0xc243618340976b)) (q (w 0x2ede0d086ed060e 0x13a45db80af0681 0x6840208bb50342 0x81c0e24bb79762) (w 0xe54219852b0bd6 0x13fc2018391071e 0x86e52d8a070436 0x13a410d83ff11ad))) (q (q (w 0x1a8437486a90c8a 0x26c455680e1026e 0x131c37286a5022e 0x1a6452d80d509ca) (w 0x6843768309060e 0x2ed40d0804100c6 0x2e5a070cbb71762 0xb4c3f3411785a6)) (q (w 0x1f6070807d0437 0xfa40b28277118d 0xb4c3f640e18642 0x2e2413bc9f702cb) (w 0x116203ec11500fa 0x177a1cac42b0242 0x7fc5be44ff8b3a 0x26e42ff88c283ff))))) (q (q (q (q (w 0x1aae02186aa8d4b 0x190c19a842f00f9 0x231e19a8bae80fb 0x8c4d8c1a10155) (w 0x68416680d10272 0x1f40e882af118e 0x2ec203ec1170c86 0x23143218335085e)) (q (w 0xa44d8407d80fa 0x68406e81570872 0x28542af848a8053 0x139427489530f82) (w 0xc1c0d087bd0e26 0x1edc31382b505ea 0x1de417f83050f72 0xad417b813f0052))) (q (q (w 0x1edc0a187570c4e 0x1f4417f83050f72 0xcd4217811513ee 0x1d5c462807d0c86) (w 0x10bc08a814300fa 0x252a014c643066a 0x67c34c407d83da 0x122e13186c282af)) (q (w 0x454463c21b0f95 0xa43218335085e 0x252e50e833a8053 0xf0a4a9c6851251) (w 0xd4429549b1882e 0x15e44c94b7d869a 0x1664342851e9713 0x7dc4a94baf8ab2)))) (q (q (q (w 0x2ed61f0837a9763 0x1dec5328a6713b5 0x1bd4317801894cb 0x299e24b84a70deb) (w 0x29e25dbc02f1049 0xd4428a4bb98c62 0x1f6434d4bbb8696 0x29660c98a58977b)) (q (w 0x1cb20b7c16f0349 0x73c53281fb14ce 0x276a0d2c77b0f36 0x12543c44a6583f6) (w 0x121c2b88a1a94cf 0x1fe417a8641166e 0xbfc5cb8627055e 0x2f062d58a1a977f))) (q (q (w 0x129431186250f11 0x6400888749787 0x55e0c9815690eb 0x1d5a5e2c5a102d5) (w 0x129c50d4bc785a6 0x2f2e16c875e9793 0x2f360cb80dd0265 0xeee1dd8bb7058d)) (q (w 0x24aa5e7c2a9058d 0x166425b492b8a02 0x2c462d08b10896f 0x2d3a541c6091505) (w 0x181c5aa4b4f8c0e 0x2ade2508ab696ab 0x21c21cac60f0729 0x11c454648718c12)))))) (q (q (q (q (q (w 0x14d62aa8534951b 0x7fa2aac4af1605 0x181c33a41ff8016 0x273630689cc8ceb) (w 0x162a0e4c2b70391 0xd2c1dd42b787da 0xc604980308777 0x24ea2c5c66f0ecd)) (q (w 0xefc018493b8a92 0x2c0e1408b428063 0xcec19c80ad02dd 0x153e2a7892a82df) (w 0x28da024c0490745 0x572495c0110036 0x65c51086e500d2 0x1794518406981ba))) (q (q (w 0x5c406486aa9443 0x183410782ce8193 0x28de35e86fe82e3 0x2d0e02380450a5d) (w 0x2f462a3854310a9 0x2f4e08480f90e71 0x2f56256849b0de9 0xd4a5ebc59f1631)) (q (w 0x1ac453a403b8076 0x1ac61b7855b1236 0x147a53ac6311271 0x18bc4184bd98b36) (w 0x161c2bf86e29063 0x2f6e15e83548aff 0x1c325cccb9911da 0x2f763d881cf0dea)))) (q (q (q (w 0x235e054828111ad 0x1dba5efc2d90ed1 0xb643f14be185b2 0x2f9616c87e897c7) (w 0xcd40a180290ed1 0xb643d34be78c86 0x157456a875497d3 0x1d8c20682cb03b6)) (q (w 0x1de25f5c9d115c2 0x2b543cd4bed8952 0x103416581db0aba 0x2b560748ae10fba) (w 0x1f8a5f7c4a90ef5 0x2c39c4bf197be 0x2fac5f34bf38026 0x2fd6254875297d7))) (q (q (w 0x1dbc169875717d6 0x299a5f4cbe917ce 0x3a41654beb8b1e 0x279c2548a6697ef) (w 0xb645f44a67894a 0x1fb456a8ba297d3 0x12a458a4ad593ee 0x1d645f38ad50ef6)) (q (w 0x2fc45f487e917d2 0x2fa65d0867a95ab 0x3ac5fcc1d90595 0x2f9a5fecbe917f7) (w 0x1d5c0e88bf717ea 0x2b545f38bb112a6 0xb643ec4bb18f4e 0x2fde16c871697eb))))) (q (q (q (q (w 0x1fb25ffc2d91745 0x2e9c5d84c0185b2 0x300e391869a974f 0x3a607483bb12c1) (w 0x1d9a1ddc1cf0f35 0x1ab45d74c058aae 0x2b545f3866d0b32 0x28941bc46ad974e)) (q (w 0xa545198a66944b 0x28cc25487769467 0x2e9e12682cc94cf 0xbca5f3c0a90d85) (w 0x122a5d3c2af174e 0x794166448b9472 0x28e60f782cc83cb 0x122e324848b0c95))) (q (q (w 0x190459b84a917d5 0x2efa5f5c66d0c4e 0x65c19d82d30cda 0x13343254bbf8052) (w 0x2efc5f544cd939e 0x3a43e14beb8052 0x2a414286c30d8e 0x10409c8309060e)) (q (w 0x65c06e833b0682 0x3a45198bec81d3 0x28ce5f58029046a 0x1a20acc0dd02b1) (w 0x10419d86c11442 0x1a606e8a41032e 0x1a43e188d90191 0x4e418380a902b2)))) (q (q (q (w 0x2f34074833b0682 0x3265f5819701ba 0x5663728a5900c5 0x1e42510ca670f31) (w 0x7440ed89530952 0xa45108bed132a 0x3260648a3317d6 0x254e4ac84a91785)) (q (w 0x1e74387861f1489 0x257a4a9c64d12a6 0x1f5210cc2ab0432 0x296c556821905a6) (w 0xa043268157099a 0x2b40c984e112a6 0x45c19c80290676 0x1c5a08bc0c9177e))) (q (q (w 0x1ee208bc11705a6 0x32451480e900d2 0x12a43be4069822e 0x3a43798bec81d3) (w 0xa4064811700d2 0x21ba034c2770053 0x2d6a064ca310c26 0x2e9c110877b0e32)) (q (w 0x7bc12c825305a6 0x45e169879a81d3 0x1dea074c57901d2 0x2edc4ca415785a6) (w 0xd0405489d28433 0xbc10c8aa514b2 0x26543608961054e 0x1d2c3e8884301c6)))))))) (q (q (q (q (q (q (q (w 0x27dc10cc0290192 0x9de184830700d2 0x38c14089cf0915 0x27dc3a587d10432) (w 0xcec056819300d2 0xa406482770672 0xa143918ae88053 0x1b3418840698d86)) (q (w 0x18da10cc2e30d36 0x34417f861501d2 0x18f41eb821881d3 0x28c0748a0314b6) (w 0xa41a0827f1556 0xd0402086c281d3 0xb4c3f440e981d2 0x9de15789b90433))) (q (q (w 0x18b4155c6671281 0x1ed43d687ab0917 0x1c6c1698bbc899b 0xa1436284cd04ee) (w 0x45e13b81168c9b 0x9de0688aab0c99 0x9dc326c3631405 0x259c27280d1022e)) (q (w 0x5d40bc80290682 0x3a617f80e90102 0x296c30a83d70cfd 0x2aac31c863d1406) (w 0x255c0e288b4822f 0x2f9c09c41c59556 0x3a41a0804104ef 0x23d2074c0e91492)))) (q (q (q (w 0x1936555871b0c9a 0x3a433fc2610681 0xc4408b86ce81d3 0x18e42f18a16822f) (w 0x1b32074c0e90d8b 0x1b3618889911806 0xe32379c62d1375 0xd9c10385b50726)) (q (w 0x71435d86fd0daa 0x3541dc86dd0042 0x5d41a581370266 0x8e43668a03010a) (w 0x17842c38583047a 0x2aac55986390c7a 0x3a4014828305c6 0x18f2010c67f0682))) (q (q (w 0x15d453b40d58b0e 0x90c013806c81d3 0x7343014027848a 0x195c17a842d131a) (w 0x1b63168b1d14f2 0x2c740e2c4a715f1 0x224c3da87970452 0x224c0e28796839b)) (q (w 0x716316862f0c62 0x81e419873b11e9 0x86a11cc9fb0461 0x195a121c2ff0556) (w 0x7244c6869d09de 0x220c06682458c12 0x8d409582430fca 0xabc17f82f505ee))))) (q (q (q (q (w 0x2874155878c8487 0x840d0824286cf 0x1b2121c0291376 0x199c198835b1146) (w 0x160c09687e9086e 0x133c01389670af2 0x1a6c37186eb0d2a 0x8d4157842f0fb2)) (q (w 0x2acc55584170886 0xbd411a824501aa 0x29e40958443019a 0x8e2013c2af05ee) (w 0x9c3f386090392 0xbd411a8633085e 0x110c15782f7019a 0x29c411840278256))) (q (q (w 0x28743bd86090392 0x64c0cb8029004e 0xbd411a81a1033e 0x110c15782f7019a) (w 0x99401489bb0256 0x110c5b6899104b6 0xb8c17f80290486 0x8419b819f0326)) (q (w 0x1e8a013c0290de6 0x2552036c7e7094e 0xbd411482ab094e 0x4b60e282af163a) (w 0x24c425980b310a5 0x4b452f801d03f6 0x8a403682f90ba6 0x29e40a284cd05ae)))) (q (q (q (w 0xbd417b8633163a 0x10bc1b382af038a 0x65c0d08029038a 0x9143cd406d831e) (w 0x4b615782f50f5a 0x8a41698bc90fcd 0x71417a8b1d025a 0x110c0668157055e)) (q (w 0x71417b812b00da 0x840cb81a1004e 0x73415782ff0052 0x68401381c505ea) (w 0xbfc0148021032e 0x12fc5574021855e 0x1b624688f6804f 0xfc454a848b10bd))) (q (q (w 0x336014887307de 0x218c096c1a10dd9 0x8601082ff019a 0x1f52066c28f1455) (w 0x21a2010c8ab0042 0x199c32c865709b2 0x45e0148116838b 0x45c0e4c17909c9)) (q (w 0x45e0d08a4b04c2 0x7361f78a9510bd 0x8203bc0770199 0x19343e6402185a6) (w 0x3363e187130f7a 0x1eda103c85f040d 0x90e0108239921e 0x20f2122caab1169)))))) (q (q (q (q (q (w 0x3343cc859d0aae 0x1f0c13f82611606 0x2aac05187bd0e26 0x63c03b877884b7) (w 0x1f0412d834111ca 0x27ac0ba837d079e 0x16e454a89670f9e 0x10443e484bf0b7a)) (q (w 0x250432c86570126 0xbfc33381c515b2 0x8438a82430c12 0x18a425389ea80ef) (w 0x96e45587b88487 0x1de01080770c5a 0x2e42155c16d1491 0xfc40e6433182f2))) (q (q (w 0x1de4878076839b 0x1dc3e587c3022d 0x1de48788ab0042 0x1dc08bc90f0fa5) (w 0x201a010c0290042 0x59203bc6210c5a 0x8601087d10042 0xd9e3ca84a71121)) (q (w 0x6841c6c8450cb1 0x250c30387e70cc2 0x24aa1c9c0291142 0xc8c2dc83b98032) (w 0x10b633084b10cae 0xe4e17f82d30725 0x68430386610719 0xa445089430f96)))) (q (q (q (w 0xe4e010839305fe 0x198456c84a512a9 0x10dc4778882886f 0x12fc2dc842d0f1a) (w 0x228433086590cae 0xab401482f90c12 0x841c987c90fca 0x129c52a42f985fe)) (q (w 0x199c32b8ad90b72 0x15b456443938c12 0xf341dc442d8c82 0x2cdc58c86408773) (w 0x10de06e88d8879b 0x196a245c4a90ef6 0x13943bd84bf085a 0x105c3f381a1142e))) (q (q (w 0xbfc24580291142 0x27aa216c2d30cc2 0x2b6432b85b9094a 0xa445082ff0cc6) (w 0x8421687b70c12 0xbfc1c6448b85f2 0x19843db86091142 0x10b424587cb0342)) (q (w 0x27c401482f90042 0xfbc1f88a948043 0xf842d2892e85f3 0xa401087ee871b) (w 0x27c43e9442d85a6 0x860148021085a 0x2c0a216c0290fdd 0x1f9a245c0d51556))))) (q (q (q (q (w 0x181c4a08659004e 0x9c33387e6804f 0x9e01087e5118a 0x125c25385b90f45) (w 0x181c3bd84d70caa 0x23143f344b38fca 0xca401084b3099b 0x133e01088c48967)) (q (w 0x1fd2266c0210999 0x181c26b86550b72 0x1ffc26788010cce 0x1696462889089df) (w 0x9c25986670999 0x129c400402789de 0x18b458488c50efa 0x1fb44558021004e))) (q (q (w 0x129e53e8638804f 0x1f7c3f3848b034a 0xce40c981a10fb2 0x110c0108b6d0676) (w 0x9e16987ed004e 0x6962cd85570ba9 0x64c0cf848b0d85 0x12ce010833b0672)) (q (w 0x2b82266c0210675 0x9c11c44ef81c6 0x19362f086388473 0xce43268ae30965) (w 0x1ef43e087cf0a8e 0x12ce01087c30e26 0x20143a485d30f61 0x12ce48784b28cc7)))) (q (q (q (w 0x199c20684d71389 0x1d402d80bc8cff 0x73c2e98a790e52 0x184430c87b9064a) (w 0x16e3cc87150ef2 0x15042ab8ae30199 0x16c31b85790bbe 0x67c13f848b0c9a)) (q (w 0xcec19c818f0326 0x1f0c38987bd0f9e 0x1034333890f0042 0x2d3c121405b8966) (w 0x3362de866711fa 0x27d43e6835f1369 0x1f0406683830f92 0x10344588a2e819b))) (q (q (w 0x199c0108779019a 0x200c31688a8819b 0x26a43c887450f5e 0x7442898579047a) (w 0xa944ca89610c6e 0x8436083390bca 0x9c02d80cd01c6 0x243c3e5405b8472)) (q (w 0x16e013805b099e 0x1dc40383250725 0x1f443f686c1054a 0x9c02d87950b4a) (w 0xb4c5f780278042 0x1de2c789f280b7 0x190401088c5173d 0x127401488a1166e))))))) (q (q (q (q (q (q (w 0x252c02d80270cc2 0x9a010c02100b6 0x9e01087790952 0x8401384cf0f95) (w 0x9e15287d48043 0x1332010c9f10041 0x712010c021032e 0xce202dc6090cba)) (q (w 0x8421640cd84be 0x84014811705a6 0x65c2548796822f 0x227c26784cd1126) (w 0x860148021022e 0xa602c81f10079 0x244201ec0311151 0x3d438040598cc2))) (q (q (w 0x77c56641178206 0x7162308a72831f 0x1d8414f859b1079 0x8e62e085b91202) (w 0x2fa2121c1db15c9 0x12f212fc2c701a6 0x209412f4393847a 0x10b655586dc84bf)) (q (w 0x122e256849b128d 0xe4e31e83931495 0x2f62259c20f157d 0xdbc0da44cd9272) (w 0x282a267c55d03e6 0x218432045138b2a 0x843f145a58962 0x177a34ec2d30d2b)))) (q (q (q (w 0x136411c46cd8b36 0xc9432c865715b2 0x1ff42ac86090c5a 0x1ea4502887b1156) (w 0xe4c43c42398042 0x1a5434e87c70472 0x8e6010887f0f52 0x23221c9c1a10391)) (q (w 0x1a044c8825f01be 0xa0c14088c50726 0x1f1a1c9c1a10682 0x199c43c839305a6) (w 0x20bc3d482390fc6 0x190c010885b0e6e 0x181c53087c48473 0x178c31c469589ae))) (q (q (w 0x5d40bc844b0d3b 0xa0c140833b1322 0x1c5c3ef87e50682 0xa0419c46eb8c86) (w 0x65c251877a8de7 0x1a543cd88ab0dd6 0x76455346eb8472 0x4ac170425f84be)) (q (w 0x1bac3f646fd866a 0x18e0cf80628dd7 0x190c17181c91321 0x68425387df0e2e) (w 0x231452582810506 0x1bac3cd873b8fce 0x2a2c2da46eb8fda 0x199c39d474587e6))))) (q (q (q (q (w 0x213239dc6eb0f36 0x151c297416d82da 0x18a454747a386fa 0x1f162c1863c8f57) (w 0x18e430c879d1006 0x1c6c55987ae8feb 0x5e405789908fff 0x22ac54e84e90dda)) (q (w 0x27dc52582610082 0x186418848458342 0x10429886cf0c72 0x68427281790dda) (w 0x18242a989768623 0x13fe2ac84fe8a63 0x20a2367c0f913b5 0x1922414c5530c0a))) (q (q (w 0x99e18582e504ce 0xc2e0f685051251 0x21360d48221165d 0x1da2430c49916b9) (w 0x2dbc03748699762 0xc340ce8ad11182 0x1db43af87070eca 0x220e2a48aa280df)) (q (w 0x1bc3a984af0f4d 0x1772037cbad10d2 0x18bc53a48a3881e 0x1dfc2c78b4a9163) (w 0x1146228838291ef 0x2a9247ec5bd15d9 0x79c1aa490f8056 0x1ac42ad8b931312)))) (q (q (q (w 0xdc41b58936925f 0x6f4061821c86d7 0x257c17386490ad2 0x116a10ec2670056) (w 0xdea08cc42b0232 0x50a01ac03507ca 0x10a422a898109b6 0x2acc06a842c85cf)) (q (w 0x9160c1824486e3 0x1eaa1f2c0d3179d 0x19bc320445b8c0a 0xf5449e81388ad3) (w 0x226a324c0db032e 0x63c5534931895e 0x42e249810a926f 0xa9c16582570271))) (q (q (w 0xb1c1a08309060e 0x95e0cb80db136e 0x92c5a98b1d1229 0x24560e78325056a) (w 0x24f62c6859b0021 0x24ce318862f1265 0x14824a0c6111165 0x15642fb894111a6)) (q (w 0x17dc2664941854a 0x18c431789330ab2 0x1faa317c941100a 0x2114460463185a6) (w 0x250630386569267 0x19fa4a1c623162d 0x11b45c746af8d5e 0x185c31a4947881a)))))) (q (q (q (q (q (w 0x2f743988ba89297 0x1d2403c807500f6 0x8c41c407b8f62 0xcec1a081750152) (w 0xb2c0d081330272 0x1faa41cc2c7054e 0xf4386495385b2 0x24c12785a30816)) (q (w 0x1ec5ea8915039e 0xb8c3a487b10cc6 0x1d1c1c9862d056a 0x18c43e7886b107e) (w 0x8443e889d0fd6 0x22ac44d403d8ee2 0x1e4c01e8805095e 0x21f419d80db05fe))) (q (q (w 0x1dc401081a11072 0x21ac41f874712a6 0x27dc01ec6310f9e 0x1dc412b87931262) (w 0xf43218143022a 0x1384435883f0e8e 0xf631887cf066a 0x95203dc0df17f1)) (q (w 0x6a4426822102be 0xf416a881c82bf 0x126449a403d8fd6 0x198e0a28918849f) (w 0xdc2386c18f0db9 0xbc16547b197d2 0x2e4a402c0eb12c2 0x187c10e491588e2)))) (q (q (q (w 0x1a144868a24843b 0xc1410e46858b32 0xf4250888e843b 0xa7c459883c921b) (w 0x15644fb889d00b6 0xf444787490c5e 0x1faa02dc6310f9e 0x8440e862f85aa)) (q (w 0x9f42e247498ee2 0xf4251888e84fb 0xb1a41ec74910fa 0x1d2443e805b0bca) (w 0x1e4c06d862f05c2 0x18c43e78771107a 0x17ac198864880b7 0x239416389b704c2))) (q (q (w 0x95c44e433181b6 0xf444786950c93 0x16c44a8331110e 0x18bc40e883d0f26) (w 0x21ac31887cf0ee2 0x1d2443e8747107e 0x16c333864880b7 0x20fc3a3883d0f26)) (q (w 0x1dc401e888f10d6 0x18c4317881d0f9e 0xf4486889a807b 0x1fac16c874910fa) (w 0xaec03682f6807b 0xaf4036405b802e 0x16c4c682f505e6 0x16e31686570cb2))))) (q (q (q (q (w 0xb1c07580d90f61 0xcc616a871880db 0x1c22317c4af0e09 0x27dc3a6463185b2) (w 0x2640108901095e 0x2c39080910136 0x1c12324c0150026 0xfc38a864904ae)) (q (w 0x2c39087270e66 0x1d4416980150026 0x18c4025804d1506 0x24404d829105aa) (w 0x1ab201fc7190132 0x136392804b8042 0x24601f88ab0e99 0xa9416380db0c5d))) (q (q (w 0xb4c16c871517e6 0x2c048803f0e32 0x18c201fc0150026 0x1c6401f87250042) (w 0x5400580130e42 0x19bc488400b8662 0x2e2432040138bde 0xfe06f82c8802b)) (q (w 0x2464c9802f0a29 0x175204cc16105e5 0x152c01e409b8b1a 0xa46294838482c3) (w 0x13a164c5290b89 0x140401e404f8a52 0xe16283803c8663 0xf2280c5330079)))) (q (q (q (w 0x14dc01e45078b7a 0x14de29e803c8a67 0xf229cc5390079 0x14a4109453b8a76) (w 0x14f62a8803c8427 0xf22a5c54d0079 0x154c01e454d8c1a 0x154e305803c8aa3)) (q (w 0xf22dec6050079 0x142401e420f841e 0x16de2db803c8a13 0xf22dfc5bf0079) (w 0x82c01e43818702 0x836106803c8417 0xf22e2c9210079 0x262c01e46059336))) (q (q (w 0x18364f0803c8c17 0xf2318c9df0079 0x170c01e4649945e 0x846108803c8b87) (w 0xf2356c9f50079 0x238401e4709957a 0x1c66491803c8e2b 0xf2393c9a90079)) (q (w 0x244c01e4733958e 0x1d264ba803c8e8f 0x9c23a6cac30079 0x212401e42718a52) (w 0x1dc64f2803c8ea3 0xf23c9c94f0079 0x14d401e43fb87f6 0x19d633a803c8a6b)))))))))) (q (q (q (q (q (w 0xf23d8c8b90079 0x236c01e47cf939a 0x2076453803c8fd7 0xf241ec8e90079) (w 0x2d8c01e483f96c2 0x21ae51a803c9093 0xf22a7c54f0079 0x2bcc01e487d95ee)) (q (w 0x5c60b8803c910f 0xf2447cb990079 0x12cc01e438d871a 0x1eae3d5803c8967) (w 0xf2414c8290079 0x116c01e45318a62 0x225656f803c88b7 0x2eca01ec8fd0079))) (q (q (w 0x14a413e489b8a52 0x14a64fb873c84fb 0x15442a6820f0a6d 0x15742078ab8913b) (w 0xf2406d8a84914f 0x18bc39248b98016 0x1cb2317c7210042 0x95c38088db90e2)) (q (w 0x1b6c36883490c5e 0x1ca4390835706b2 0x1c9445c8b670016 0x1ca431987210042) (w 0x22e62708ab68c5f 0x236e1ab835911b5 0xf241de83c7070e 0x1cb21c3c00b0e02)))) (q (q (q (w 0xf1e19a862f05a6 0x185c23b45298a52 0x18e431e82c5007e 0x1c6c1f28a0512ae) (w 0x14a4455838688ef 0xe1c1e3873c870f 0xf2445c804c870f 0xe1c39c86430286)) (q (w 0x2a12026c00b066a 0x236a1e3c00b0792 0x24a4381462f8016 0x11c43738aef07aa) (w 0xc0c06881d10882 0x18bc47d88c9117a 0xd4c4de88c104c2 0xd6436d86d10692))) (q (q (w 0xf1c026870106ae 0x1ce445c801d0c66 0xf1e00583c9070e 0x1ce41e382dd0e51) (w 0x36c54343c7870e 0x1b9e23184548c5f 0x1a9a39ec1b10fad 0xeec3bd46a78086)) (q (w 0xc405043bb8faa 0x229411082f105de 0x51439a832104b2 0x2c1ee83e700f2) (w 0x243c18086f28063 0xb140e982c7147e 0xa32031c063054a 0x2c050428d8016))))) (q (q (q (q (w 0xbc600588fe8143 0x174a2c4c00b0b11 0x2c34145d38016 0x91e00582468d07) (w 0x1cc2370c00b0dc1 0x2c32e46f38016 0x2de00580b68cbb 0xef2398c00b1069)) (q (w 0x2c14543bd8016 0xd5e00583568517 0x245a1e4c00b0791 0x2c1ac48358016) (w 0xd4e005835286b3 0x1cd235ac00b0d69 0x2c41647358016 0x1e0e0058782905b))) (q (q (w 0x6a2147c00b051d 0x2c4c341a98016 0x19d60058674914b 0x22a245cc00b11a1) (w 0x2c35848a98016 0x2346005892a8d63 0xea46dc00b125d 0x2c595403b8016)) (q (w 0xdae005836a91c3 0x1aba426c00b1099 0x2c0af46af8016 0x108c2a986028017) (w 0x8940e7814e82bf 0x162417b4017802e 0x61c0bd8346829f 0x1f9a474c12302f7)))) (q (q (w 0x197419748fb85aa 0x2bf40c586f304de 0x154432b86550bae 0x1a5c3b6465d8a0e) (w 0x21e440c802111fb 0x6fc29648ff91f6 0x1ba480c5af0376 0x2436449814304ae)) (q (w 0x1972487c58f156d 0x243433089118b7a 0x2adc25786230f1e 0xcd439f883710c6) (w 0x90d921e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1026922973514604573),(5,71333744642745472147267741),(8,128657491853445),(9,139104798384301),(10,9445872513890881675300),(11,9224353924389826568355),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,5704785945),(19,102266795630643),(20,7231902881003271716997),(24,61964569540730445702062213),(25,1026937276964839561),(26,125358554259597),(28,954875284611965077),(29,108312969625746),(30,9445881518896750977126),(31,454892702778204165),(32,2147688455),(36,534852968530387177594783252633),(37,116556756066369),(38,9334782164709875376193),(39,14362927207),(42,1188963496839159812),(43,1188989885118226436),(44,140204713132205),(45,77380661402803833541066908),(49,193138595802885435365980839942),(52,2150158270771006041674036698923024),(54,309510702373001221809254014982),(55,1008889887938060312),(56,5903665253400882323589),(59,139104127500388),(61,29140078239749),(62,1062977070777671843),(71,14942214005766452543494),(72,3984965150914137309189),(75,102816485318804),(76,855786744947417245),(77,9445804951658792001744),(79,140204713132268),(80,11678236816),(82,269896318663066720822047588356),(83,53332622319625),(85,3579051173861843435524),(90,8560230599291517042833),(91,12819243169),(92,68725181513781),(93,633897239908289932248034672840),(100,16912474191),(102,35738289037351),(106,8389238829),(112,77379960372494083319791789),(116,131403183644839),(133,38884482953724090928011855450929856664),(134,1067482317055287474),(136,1764762774112797123438590556241924),(137,68723033743385),(138,9371954912322101698613),(139,9371761230047985442942),(140,9076770979995400216723),(145,819742003801809042),(146,53331682893849),(147,9445881513952169935035),(148,963870386419859607),(150,53331616079897),(152,968391031162069145),(154,1677885447),(160,405371247342608407),(161,139653010686105),(167,9224241334399142150288),(171,12147982364),(172,8032148663392491817439855347179526),(175,9224389968582357172326),(176,15638241382),(177,9224480046622017118371),(178,16912916604),(181,140754468831419),(182,34636696854536),(183,1947346554134476421414485649195014),(184,855784546460942438),(189,1153027619291390103),(190,85772175048732),(192,140754468774052),(193,5704687635),(198,1153061708850094270),(199,119989614136321549866778630),(200,69825498669088),(205,14610258190179724689414),(210,9445804948358646309065),(212,106114550341789),(216,12953501724),(218,1044961020786090148),(226,9408947486809692741830),(228,53330542067743),(229,8043699254927503499411),(230,14361993295),(231,102815948365981),(240,1393944955634238029669111417706056277599240196),(242,99517749026964),(244,8707705475438841536675),(245,139103590695093),(250,100067706183826),(255,1031419433027993733),(258,161631296610338),(259,529870376669163829950157144080),(261,11208515686),(262,11745419366),(263,12282290278),(264,1071984266945257574),(265,100067035111527),(268,15302303844),(269,15033868384),(270,2576029447396169323780182521323526),(271,737829794609565677363315097612),(281,56221544649715656311455884),(284,9408974501257744490521),(289,3984960646213118894125),(290,20771337580030681127386421645872775172),(291,11879686302),(293,1058450378587562157),(295,139104127459372),(299,314460346467232055937728716806),(301,102266662002740),(303,14647012061240868675590),(307,572024226845179951),(312,77380624464303882124263527),(315,1582149281112950643513230092304390),(318,1144045712696664167),(324,842269349196890252),(325,7121285482900595490973),(326,12953460894),(327,1450142),(328,13423403111),(331,8707732492637753811089),(333,269902968788186869195566759980),(341,34636696854548),(347,37480722275692617059024940),(356,1144045712696524903),(363,1126004372998037667),(371,74357018553099709329178777),(376,69219378967641615043338372),(377,104466155389082),(380,5839167567),(389,139103590326435),(390,314466089307601593394048442374),(391,193137991266184144307630505990),(392,311998672410739905349424455696),(400,112711754424490),(401,1153061708849963198),(408,15369789542),(409,77379812726489948396003504),(420,89070240825411),(425,108312768168068),(426,109412279795844),(427,116009349562500),(428,124805442584708),(434,11953868503918762827780),(435,1135019814361497628),(436,11953940565911115702276),(437,1053962173867958469),(440,1783494177150484525),(444,71335183677961896250147016),(445,1026937276964839556),(447,179226167279687),(448,118210990497894),(449,14362935495),(450,15772442726),(451,729663412841750553),(454,1139538264443166822),(457,2555823794004220582656798517043206),(458,999917878961954963),(476,9224480051020600803506),(477,819744746271768604),(478,112710814679172),(481,463922444504809545),(482,123615100264523036400721926),(483,9335011857087903858753),(484,129203489095812),(486,1153060609606762678),(490,2048716508564178817836828718137350),(492,663550369827195340507324743684),(497,70126147164364328548991108),(498,3556974611),(501,69823350923296),(506,139103926132764),(507,1135035757280002076),(508,9298217461874705612844),(509,129205167038566),(513,1513254010118275088),(514,1513262256791060496),(521,1008921229187940496),(526,53332421566534),(534,14610384314610737578050),(536,3837377677628765667349),(538,9076816020391130185906),(539,47834460299289),(547,31435871780664538833403927),(551,6308945927),(552,122610110759111),(553,631424986976139913709242269847),(555,8191327264457341788313),(557,1148547111690059878),(558,247607956756579826726766428164),(571,37782658456577109414584326),(581,1053965472402481248),(595,138550948839549),(601,140201021595750),(603,130307497607292),(605,463042169349179571497212215443),(606,8389042212),(608,2150175607069896720337866078683142),(613,572024229395415071),(614,70730720768154582065520845),(615,125908377215149),(616,12913288357382577635358),(622,1008928926708973726),(623,1144037465621479582),(631,454910296507981849),(639,1153047412648313005),(640,135805726679142),(643,17114718310),(644,15235047526),(649,1058473471150235812),(660,5977402678003781607449),(664,140202900643942),(665,9076870068534930620518),(666,7969961826475842773094),(667,9076843043636752203878),(668,9076870068534930358374),(669,1071984267951915110),(670,15638012006),(671,1130522268021588116),(677,128108474212454),(678,16577388646),(679,139103590260838),(680,1908838),(681,16577650790),(682,1153060605378404436),(689,572024229395619902),(690,549500184615862322),(692,139105000063169),(703,123315045777652445849600045),(708,106115691405456),(709,139103792046273),(722,77380587633854030900600916),(729,572024229798092847),(730,1648386740300103726),(731,16040943718),(734,17114783846),(735,16040452198),(737,1148547113166618726),(738,7969961829224621981798),(745,9224214310602019152016),(760,1112518865903722660),(761,1112507869512106132),(770,1031442525658071142),(773,1031441426146426982),(774,1148545463496523878),(791,436878302859436054),(792,9408965492959381577830),(804,9445881498006969516134),(806,1024099),(813,1153061708313116862),(814,77380661420849021664624742),(817,9334908288042517389469),(818,140204713017537),(826,1148541614467260518),(827,262470492148165809933201719312),(828,14499438098204019703812),(829,14647012050793696116740),(830,9445881521098123182152),(831,1148541614467653792),(832,14610172612439680614406),(833,123706736386201),(834,633901773232526024268838346928),(837,3252489),(838,3318025),(839,9371954912322101182517),(840,123155570753588),(842,1153061707440644309),(843,15033639008),(844,14462598659850004201478),(845,14499618272979467206722),(846,1024083),(847,3252501),(848,15089787958356128956422),(849,1703885825068828578298268649308164),(850,1044961019779457172),(851,25994340245071138465660932),(852,3252519),(853,25994783020972103023345680),(854,140203102093414),(855,1148541614467653825),(856,8449581680389965250713),(857,8449410519962276364451),(858,56523665410635824920395908),(860,2760999),(862,3350823),(863,3219755),(864,46732801359897),(865,23575861470594266571079686),(866,68725181227033),(868,486444289992597549),(869,3350833),(870,9445777926760882086064),(871,959369537115160723),(872,89070240825351),(873,563007134804385837),(874,3252549),(876,3837377677628564643910),(877,89070240825423),(878,14610298737421724516418),(879,141304223744096),(880,140200686117008),(881,15053020595190753755202),(882,119688341966159519812812806),(883,74357129229059453252870342),(885,77380661429821032251269145),(886,6510207008),(887,1053962173263740972),(889,140200551866512),(890,8043699253277296402579),(893,55531042054180),(894,100067638255641),(896,1144003375592931454),(897,1026909785281298532),(898,729668911339962396),(900,1153061709117907046),(902,17614319690372888063741562890643193862),(904,963859390498111574),(906,139103590449254),(908,140204712640614),(909,8389484645),(910,619044377214654560521313239220),(912,864780198695960640),(914,954852191243370580),(915,129757741351014),(916,810737003167514676),(918,100066430959748),(920,8191327264458147430550),(921,1108014716520022118),(922,106114751766686),(924,729666712316706840),(925,77078318979195458072092697),(926,12214337564),(928,65893984305373307922112576),(930,38085258972452033805811718),(931,129207046316134),(932,9445881511200907837542),(934,15369347174),(936,9076829499850306502758),(944,1053962173800874068),(947,140754468798693),(952,102815948365926),(961,986391133604241540),(964,1053962173263609884),(969,8191322758109136601190),(977,463924643527991334),(979,138548666687512),(981,9408947492306915049574),(984,1148542163283918950),(991,120409074008211),(994,8389435437),(999,9224403478281526370406),(1005,7859155233203050152083),(1008,15053110669932885622814),(1013,9445881513400602271846),(1018,125356809224317),(1019,1062975420436734116),(1020,1139515171880214682),(1021,1139539362880946240),(1023,125355869315179),(1026,5704687621),(1030,135802438246554),(1033,77380661326254730275094572),(1038,1153052362329661542),(1042,14647012061241271173124),(1044,140202900504678),(1045,7933059316282608001171),(1046,120409074065540),(1048,9076856556085707235506),(1050,70125667436400930001584260),(1052,240183944110109239443512786950),(1054,1108016365586137190),(1055,9335160516012076843110),(1056,9445881521099733712991),(1058,4612122903329598840857),(1060,9335083942173625352294),(1062,7121285480700766822554),(1065,8707655931444088512657),(1070,9335106460171761852500),(1072,1139539362880618520),(1074,1139527260400418844),(1076,954846692409614360),(1077,1139536614034833510),(1078,1139541012483932224),(1080,1148542163887808695),(1082,1053962173263970376),(1086,125907370434662),(1089,486444289992597540),(1091,1108016365787439206),(1095,626472017155182905445623824486),(1098,140202900766822),(1101,1144045712696500327),(1102,124258102992998),(1104,139105066270805),(1105,9445804950007443751057),(1106,75566940483364826897465493),(1107,110514207752337),(1108,75566571431390861570900125),(1109,1024059),(1110,8389492795),(1111,1153052362061652113),(1112,1130529414847176891),(1113,15905824890),(1114,2150158270771006118228631549427716),(1115,864796144299327633),(1116,66195699228917205757567124),(1117,16980598910),(1118,3959857188),(1119,83015275585544),(1120,53330676531229),(1121,1044961022799421613),(1122,53330676531225),(1123,15033172020),(1124,3959857172),(1125,120409275457714),(1126,1153027620231028896),(1127,55528894382125),(1128,75566940577960761782321298),(1129,11073396786),(1130,1941629),(1131,193140409191569816914415919108),(1132,5839167508),(1133,69219342074153467959779474),(1134,13423026248),(1135,9076798002144061595846),(1136,95668317429913),(1137,9076798002144061595798),(1138,35737349365785),(1139,69825498636320),(1140,77378373718300618474578066),(1141,129757741858980),(1142,9335160511064274591922),(1143,53332622712861),(1144,9076770979996407218326),(1145,140754603188460),(1146,2150158270771006118235229424582662),(1147,1139541010738053148),(1148,1153052362061512897),(1149,15033966688),(1150,15033171992),(1151,15034122336),(1152,1076417492458709027),(1153,56631627382820),(1154,98966314680372),(1155,10268180532),(1156,8560320691627646886052),(1157,11878793260),(1158,76472823191293119345205301),(1160,9445881521099062640742),(1162,1031441426146705561),(1165,8560320698775009566884),(1166,1139548708125474840),(1167,69827377799213),(1170,29139205824517),(1171,1153060608398721197),(1172,139103590695076),(1174,99517413482644),(1177,563003284097572889),(1178,139104127500332),(1179,119989614136321549061472262),(1180,1053968221517553861),(1181,486444290798067748),(1182,130307497607301),(1183,12953501748),(1184,9445881521099197046974),(1185,17181941995),(1186,29139474128901),(1187,1031448024021803206),(1188,1139539359122522136),(1189,8389492827),(1190,127558718357677),(1192,8707908163813708046537),(1194,1053962173935091798),(1195,1024051),(1197,1153061707910348975),(1198,1157564206682996820),(1201,46733808017433),(1202,468414498119122961),(1204,499958389490360388),(1205,1324083581831913481),(1206,8523849836),(1207,77078097870493995576549554),(1208,495453140528439334),(1209,486445941273698340),(1212,8560248627436069265541),(1213,8449581680390569140357),(1214,1062978720045375689),(1215,129208187396292),(1217,9445872507302671352016),(1218,1148557008972873936),(1220,1044961022799683717),(1222,131403183644834),(1223,1144045712361414830),(1224,311984466277949301900057903110),(1225,59380540940324),(1226,46732801245209),(1227,8389492835),(1228,563009334029361188),(1230,1112518865903722669),(1231,8707786537483153735837),(1232,1153051262549885121),(1233,46733204037661),(1234,13221142548),(1235,116558433640501),(1237,1139536614974365860),(1238,55531042054164),(1239,454910296507981853),(1240,463922444504834121),(1241,486445391383535689),(1242,5839167556),(1243,35738288889881),(1244,1031423832416952468),(1245,17047134334),(1246,53330676416541),(1247,1053962173263904832),(1248,55529297059885),(1249,60480052568134),(1251,463926292795432998),(1252,5704687636),(1253,46732801245204),(1256,954846687443263509),(1257,382835107532316680),(1258,9408825884121054503059),(1259,436895895246839833),(1260,29140413816857),(1261,102816485245076),(1262,5704687645),(1265,14351864145614343290884),(1267,9335110950025614958756),(1268,1062977070778040453),(1269,1053962173263806516),(1270,1139539363954860229),(1271,8389042196),(1273,1139541013557887076),(1275,1040509),(1276,1153051262549860528),(1278,9335119974269716103252),(1279,47834460635158),(1280,8255086660),(1281,8389304388),(1282,68726255165485),(1283,2576128492272046993798200480104454),(1284,463926291855884326),(1286,129208187396260),(1287,15772459172),(1288,47834460495901),(1289,100615515013144),(1290,2576128492272047016320048250077190),(1292,1108005919353659590),(1293,128657491853494),(1294,1008892082800304153),(1295,9076798002144061104275),(1297,8560262142083443769353),(1299,9445881512850846253229),(1302,8187830322),(1304,8523825231),(1307,3006759),(1308,99517749108884),(1309,141304223744064),(1310,141304223498319),(1311,35738087579673),(1313,1062977069368344687),(1315,549473243359518746),(1317,53330676416537),(1318,1139548708125704244),(1319,1139541008322428956),(1320,1139541009933041716),(1321,70730720768154582065520804),(1322,1135035763589218428),(1323,8707894651364618567812),(1324,119686534126683053747281926),(1325,696387),(1326,794703),(1328,1153061708850094302),(1329,486447590608248900),(1330,842272647731642501),(1332,1044961019779457187),(1333,486445941139349572),(1334,5192928283521803164900276073914438),(1335,1022435876964696212),(1339,128654404575399),(1340,1126004372997906579),(1341,53330676531231),(1343,7859258841836089974932),(1344,1153060607123472442),(1345,1148520721598955670),(1346,128657155653660),(1348,4058752127208774099017),(1350,959382182840967301),(1352,4058752127208505663558),(1353,982954919263072627079889969158),(1354,51682885673030),(1355,1582216129874555527191914881269764),(1356,9076770979996407218271),(1357,3837386685927331012616),(1358,53332622417945),(1359,21103644591356310488466182758950109190),(1360,563009334029361220),(1361,486445941139087396),(1362,12961311729172318836749695477174288388),(1363,14647012061240264695814),(1364,13958232726010703620644103808673267718),(1365,1024091),(1368,14462814860124271362078),(1369,8389484589),(1370,29140413898787),(1371,139103926132832),(1373,1153052360450842800),(1376,1139539361068720186),(1378,112711553024157),(1381,91882088771732427979923472),(1383,468429891147571236),(1384,3557007379),(1385,17046904958),(1386,1026937271796375576),(1387,12483502138),(1389,619044377030187124733630783666),(1390,7084364974254185283648),(1393,468430992672432175),(1394,486445391383437348),(1395,9445804952208547651729),(1397,633902378359595186578265948374),(1398,9445881518900173562039),(1399,53331213426705),(1400,32439150026777),(1402,1153060609606901989),(1404,1144042962843959422),(1405,3837377684774920298501),(1406,1153052362330144913),(1407,1153060609606901933),(1408,8449581680390569533588),(1410,980477830443131674390876635142),(1411,486445391383273517),(1413,8707894644217054699668),(1414,71335183677956398759051412),(1415,1053967671761666148),(1416,130306759041148),(1417,8389435469),(1418,16912924799),(1419,140754468946155),(1421,1058471821681655972),(1422,986392784549593245),(1423,116558500888628),(1424,69827176415279),(1425,1062946280693801093),(1426,55528894341140),(1427,1044931881579372553),(1428,1153052362061488304),(1430,1026920774155780141),(1432,46734747541529),(1433,1053962173263577112),(1434,139103926132918),(1435,140754468946125),(1436,29139474292761),(1437,7969952822025367298181),(1438,1148541615004516551),(1439,954868682507943989),(1440,15905841277),(1441,57181517660167),(1442,68726255427657),(1443,123616244075262640916799494),(1444,105009870544921),(1446,12818325536),(1447,1153061708313092311),(1448,8707894651364685750405),(1449,1148522371134759059),(1450,1148548761561784510),(1451,941309501624598596),(1452,139103925674117),(1455,79792941346134117385961476),(1458,53332622712863),(1460,4058752127208773902383),(1461,572010483352559645),(1463,69825498456095),(1464,9335119983066211582004),(1465,7379400247656378327068),(1466,9372085528807668424830),(1467,6899798442230055862412),(1468,117656267792451),(1469,138552693219412),(1470,60480119693379),(1471,3837386685926861209608),(1472,19948973299755241034530820),(1473,47833453600787),(1474,1765480330611736622),(1475,14026547232),(1477,1139539359054856220),(1478,53332622581777),(1479,8449581680390435315910),(1480,423386199232077855),(1482,468429891147571245),(1483,837769594772398143),(1485,1153060608197222573),(1486,138546988474418),(1488,119988322805685196861521924),(1489,12215066676),(1490,53329602543633),(1493,12147949592),(1494,10200973336),(1495,139103590686916),(1498,125358554259588),(1500,986392784549421203),(1501,59380608049219),(1504,9335119983066211598509),(1506,140754468429997),(1507,100615514914840),(1509,12281471000),(1511,3556933651),(1512,125357748199527),(1513,7859128216003466666008),(1514,959369536578232467),(1515,139104127500470),(1517,896319142197739652),(1519,116560514154520),(1520,125356607307800),(1521,14228332628),(1522,15302074468),(1524,119988322805685195720671236),(1528,14227767320),(1530,1253443),(1531,1253383),(1533,46732801318917),(1534,119989023840511191697997830),(1535,1253428),(1536,16912687228),(1538,140754468774089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243e33086211221 0x23fa488c4af0f1d 0x1db2486c891121a 0xcd40a1891395e2) (w 0x250409888b6922f 0x1824197865a8263 0x244a197caeb09ba 0x254049832f0262)) (q (w 0x175c2ae82910826 0x2adc2558a270b72 0x245c33086210932 0xa542d083351002) (w 0x72a098c4af0f1e 0x78c4db801d05fe 0x50c4f3876d03e2 0x198455b84ab0932))) (q (q (w 0x12bc3c78131178a 0x95a098c335052a 0x1db439f883710c6 0x16e44be80ba8397) (w 0x15642558ab7130a 0x2ee36f88930b32 0x72c05d8b251119 0x4c43d6876d01b6)) (q (w 0x19843138b168177 0x2ec55b83350286 0x188458b8ab68177 0x2ec40089170cc2) (w 0x23fc448890d1222 0x4c623888da8177 0xa742c785b70bad 0x25f20e5c5510cde)))) (q (q (q (w 0xdbc38a432f8b26 0x1f9c16a88188dbf 0x1f2a05dc0bb1123 0x118c2e248db85b6) (w 0x24362a8853a91ff 0x195205dc0bb118d 0x166439348c78a0e 0x244e1c081189223)) (q (w 0x245e2de85070cad 0x110248cc50506b1 0x13c41a842301e6 0x1ac448a81e703f2) (w 0x16d2358c36f00ce 0x8f4165491584da 0x287406d863d0682 0xea490c0bb0f1e))) (q (q (w 0x283428f842703ce 0x15642c685031062 0xad4490848b1063 0x206411c80631002) (w 0x20dc39f860911f6 0x1eb405d863310c6 0x224a3f3c76d0fce 0x1f9e05d87e713ee)) (q (w 0x1eb43f38a051119 0x266234bc6970176 0x1f9e2c181db0a86 0xe0a41bc91f0f59) (w 0x1a5c34848fb969e 0x142410588288d23 0x20de41b80ba9053 0x236a48dc5571235))))) (q (q (q (q (w 0xb4c39d48db8d2e 0x206405d86331243 0x1f2c348876d11b6 0x25b405d49238d2e) (w 0x2541648afc9257 0x9c41b783730826 0x19cc49585790a4e 0x156450689231126)) (q (w 0x21e405d863303ee 0x1db446d88190042 0x9c634b87cb0d22 0x247c164c9211125) (w 0x1db43d68271111a 0x18cc46d88190d22 0x9c634b87cb0176 0x1eb60fb8b410e4d))) (q (q (w 0x1f2c05d8837111a 0x18cc16482710d2e 0x206434b87cb0176 0x9c6348876d11b6) (w 0xcec130817504ed 0x4cc13882350682 0x1f2c06d873f10c6 0x5d650e878f0436)) (q (w 0x2c8c12885710915 0x7210dc27100f2 0x7613881cf17aa 0x7600e88ab1001) (w 0x9c414a80bb0436 0x86e010887902ea 0x5d410d81f10039 0x9c405d802110f2)))) (q (q (q (w 0x1bcc5a9401d91fa 0x7444840bb90a6 0x5d6124828a803b 0x299210dc28b04a1) (w 0x11c417842498212 0xcec143427186de 0x1a9c044808102da 0x27dc3ba4081826e)) (q (w 0x1e5a13bc1130113 0x9de0a1827713ee 0x2082143c70d0535 0x12b457c428b93ee) (w 0xad43da824b163a 0xc0c3f783931012 0x10446282ff04ee 0x7414581a10dda))) (q (q (w 0x9845d286c284ef 0x1043768341118a 0x9dc00e828b0342 0x68437680410726) (w 0x9de4fb801d0516 0x9de13b89f7108d 0x8413b81151101 0x2260a180890516)) (q (w 0x1be0a1806f0ee9 0x2a9213bc4af0ea5 0x10441c80df1742 0x6841a082830dda) (w 0xb2625781148517 0x8416484af1101 0x12b443f42c980de 0x178457143938042)))))) (q (q (q (q (q (w 0xc1c2d985470672 0x201c4218a1507f2 0x2cea1fcc55f07d6 0x108c1fc885708c6) (w 0x239c27484e51112 0x126c02083930022 0x21fc5ea81cf0a52 0xfac40387b30042)) (q (w 0x1bc44f801d0342 0x5621c9c0890592 0xd0413081598516 0x210c1c98b6f118a) (w 0x10404482c9113e 0x7403781a10dda 0x1e5442182568517 0x1bb402081588593))) (q (q (w 0xd04462826116de 0x92c1fa41598342 0x1df43bd81590eee 0xa2c16483eb04ae) (w 0x2240d080410dda 0x1bc46282ff022a 0x2a43554115803a 0x18bc06d84430272)) (q (w 0x98408a878116f2 0x2dbc462834107ca 0x7403781a10dda 0x36c41c41158516) (w 0xa2c08a8797108e 0x1bc0d080410dda 0xaac265406f803a 0x29c590830e822b)))) (q (q (q (w 0x45435384c70ac6 0xb2c2f282a70046 0x36c0cc82c70272 0x29e1f2862f15e2) (w 0x202c05384af0efd 0x20443ae88210e3e 0x207c347801d0286 0x13a2037c08900de)) (q (w 0x97c14d408987fe 0x66c23b861707a6 0x231431e863909d2 0x68437680410682) (w 0x13a40578310822b 0xd22145c2610342 0x73c37a85911646 0x1e041e583c10f42))) (q (q (w 0xfbc1f9852a8593 0x108c251810a861f 0x251c236897f009e 0x216c085c49f06de) (w 0x1a0c33f43938042 0xfce206866712b6 0x20421fac04b10b5 0xfcc43983f505be)) (q (w 0x19c20683a9009e 0xfce2ac84730d62 0x20421faca5d0039 0x216c01081cd0d5e) (w 0xfd41f987650216 0xfe62ac82c110e6 0x162c408839300dd 0x50a1c9c2c10eca))))) (q (q (q (q (w 0x3241c983f305be 0x151c42583f90c86 0xc3a0a1c559061e 0x50e0a188670a86) (w 0x28c21c9c5590ecd 0x1521fcc1430bc2 0xe6c01586790d12 0xb1416386c10306)) (q (w 0x217c30381c510b6 0xa4442585470786 0x1cbc1f883ef07da 0x179c2f488270106) (w 0x50c1fc887309fa 0x716010885a80ab 0x17a436083f30ec9 0x50c27c886700aa))) (q (q (w 0xfce23886b08737 0x155c1cd885b0216 0x13e443382c100aa 0xfb427140558286) (w 0x15602a83f48217 0xc3a0a1c4e30039 0xfe6224839b8bce 0x1b620a1c4a10285)) (q (w 0x125449c44778a92 0x122e14e8685175e 0xd7c265c4a110b5 0x122c4338549072e) (w 0x15441f783ed0396 0x15452e801d0192 0x1d9401084ca8917 0x122c40887df05b2)))) (q (q (q (w 0x297400e80c9147a 0x1d2459e865a8917 0x1d92265c6670a0e 0x199c33a8695038a) (w 0x83438480a0838b 0xe0c306853b0bee 0x132c3708811038a 0x21cc2838667115e)) (q (w 0xe2402a85510916 0x14da0e2ca5d003a 0x1f7a245c5530702 0x2a5442d44cb85aa) (w 0x6400886da89fb 0x27743c345298036 0xfd4250885b0952 0x14de2c9895087eb))) (q (q (w 0x1be330866d00dd 0x722b1c5b71305 0x19ac00e446d88da 0x164e336801c8b17) (w 0x72250c4a10039 0x19c400e446f88de 0x13ae275801c8b67 0x72254c4a90039)) (q (w 0x199c00e44a38946 0x1296252801c8bcf 0x7224fc49f0039 0x135c00e44098812) (w 0x135626a801c89af 0x7226cc4d90039 0x13c400e44ed89da 0x1036206801c89e3))))))) (q (q (q (q (q (q (w 0x72279c4f30039 0x11cc00e44118822 0x119e233801c88e7 0x72234c4690039) (w 0x124c00e446188c2 0x125624a801c8927 0x7224bc4970039 0x6b400e44d389a6)) (q (w 0x6ae0d5801c835b 0x720dcc1b90039 0x13d400e41b7836e 0x137627084dc803b) (w 0x104a26fc4e109bd 0x138425a441389c2 0x12e627084b8896b 0x19ca23ac4e108e9))) (q (q (w 0x19bc03744e189c2 0x13d6250886480df 0x692306c5591299 0x11ac48941a5880e) (w 0x13361df84cc8c5f 0x2e2022c0451701 0x187c1334667866a 0x19ae337894284cf)) (q (w 0x2cdc336c4950a51 0x189425285288ce3 0x42c337866b0ce2 0xfb40a1410b87e2) (w 0xe043d8414387e2 0x20c2fe82f9040e 0xec41d6808d0116 0xf6c008466b8766)))) (q (q (q (w 0x136c338c3a9074e 0x18bc22a813b06b2 0xbe410383810b8a 0x20c3d586030c62) (w 0xec41d6808d0116 0x843b286210766 0x216c335810b1022 0x14a209dc8730286)) (q (w 0x170c1d384db06da 0xbe4103838108aa 0xacc15886db00be 0x22c041866b0276) (w 0xecc1d883ad011a 0x216c010876510e6 0x17e08588110286 0x4ee284820b0915))) (q (q (w 0x1d9402f846b0399 0x20440a1885b0042 0x18bc01d405f8216 0x26ac38a820703da) (w 0x2b5417c87650662 0x22c041842f0042 0xecc1d883ad011a 0x12820a1c10b1022)) (q (w 0xb743b241cd825a 0x50c42d81cd03db 0x17e02f810b1022 0x17a085c54d0fbd) (w 0x1f0a02fc10b0a7a 0x1f7a02fc05f07ea 0x212c0e287c305a6 0xfb423b405f80be))))) (q (q (q (q (w 0xe6c1e1410b87de 0x151c42f814387e2 0xbe620685de839b 0xe6e1f883ef07f1) (w 0x7b20a1c5470285 0x17c02a87c3025a 0x4b416d8810825b 0x17e02f80550f86)) (q (w 0x250c02f84a50cd9 0x1b9a02fc05f147a 0xac422d412d8702 0x127c24986db0a52) (w 0xe9e220810901f2 0xfd62a5833112a1 0xe9a1fcc1f70c15 0x32443943a786b6))) (q (q (w 0x50c02f86ad08b7 0xe6e2a4839a8287 0x32443984b30fbd 0x50c433839b8736) (w 0x11b442f884b0706 0x21ca0a1c05f08c2 0x3241cb8415074e 0xfc41f783ed0892)) (q (w 0xe9e0e287c300be 0x116a20ac1430a92 0x154c249852914c2 0x22c0418415040e) (w 0xecc1d883ad011a 0x212c433805f093e 0x2dc32d845a882b 0x124c29483330b6e)))) (q (q (q (w 0x105429e840d003a 0x50e02f8143093e 0x150c187c4f9061d 0x50e4338143082b) (w 0x14a2245c05f0191 0xdbc2ab897f0926 0x7320a1c143093e 0x14a453085bd0c0e)) (q (w 0x127c24588730926 0x28320a1c1431096 0x24e430641cd83ee 0x32443984d50dd6) (w 0xb6c16e88110eca 0x283402f814305a6 0x15640e287c303ee 0x120424f85288193))) (q (q (w 0xdbc2ab897f0c63 0x19ac064884a8cd7 0xa3c32440c98286 0x122c43984d9061e) (w 0x50c0648867081a 0x212c20a83a6861f 0x217c0648867061e 0x11441cd884a861f)) (q (w 0x17c42f830f08da 0xc3e0a180c910ce 0xc3c26b848b10e5 0xdac1d0430f8286) (w 0x11b426983810e8e 0x18c40a1439b881a 0xa3c26c845a874f 0x10341d385b70bba)))))) (q (q (q (q (q (w 0x15042a485431096 0x324433805f061e 0x179c43940c98286 0x297406481438916) (w 0x1d1c50c836a8193 0xc3e23185530702 0x13f20a1ca5d0285 0xe9e1f783f10192)) (q (w 0x10ac1ab85350a51 0x170c26b84550852 0x2974233848b10e6 0x154c1c086050416) (w 0x22c04183a7040e 0xecc1d883ad011a 0x23ec49e40838a96 0x122c43985070d5a))) (q (q (w 0x5840fb83e30a42 0x1f0c06483310286 0x20e041884b038a 0x219c064810b10b5) (w 0x184431b408b8106 0x1fac14785790e12 0x50c02f886f0c92 0x17c045884b08b6)) (q (w 0x17c52e840c80bf 0x17c23b884a80bf 0x32442d83ef07da 0x7b202fc08310ce) (w 0x1f0c064885b0042 0x132c408805f00aa 0x1d54010879e80ab 0x20e0108baa80bf)))) (q (q (q (w 0x1f5a045c55914d1 0x1244301408d85a6 0x122421a40c9891e 0x50e03a85888217) (w 0x17dc2ac85990a3d 0x71631186251272 0x6400d80110099 0x17dc494404d937e)) (q (w 0x82e2ac851e83db 0x16642fb83e10a3d 0xec10543a78ab2 0x188c2fb80190036) (w 0xee2cc81ed0c4a 0xea0f6c20f1079 0x1544c8403b874e 0x78602a81e08417))) (q (q (w 0x1b721d3c0550d01 0x15404743ad80aa 0xec602a8698811f 0x1b8a1d9c0550d41) (w 0x15434d43e180aa 0xa6e02a829a87c7 0x1b921f6c05511e9 0x15408843ef80aa)) (q (w 0xfc602a8a968223 0xc3220ac0551609 0x1545a3430d80aa 0x10ae02a86c28853) (w 0x5ba1eac05507a9 0x15452c416f80aa 0x114602a8a9e886b 0x22d2034c05500d1))))) (q (q (q (q (w 0x1542bf445b80aa 0x122602a88d688ef 0xdc2245c0550ced 0x154122437180aa) (w 0x123e02a8838848b 0x95a031c05500c5 0x154036425780aa 0xa1e02a828680db)) (q (w 0x10b2053c055014d 0x269428f405580aa 0x12462cb8bc0885b 0x132e1b286d50759) (w 0x4b62a984230259 0x26a27ec5bd118d 0x1534301409b8b6e 0x14f41cd4529855a))) (q (q (w 0x108c2a983810dce 0x127c2498af88737 0x152e1b7897f0a6b 0x1322bfca0d14a5) (w 0x1aca2cbc495094a 0x15340f642098412 0x17b406382c683db 0x143e0c7850f0552)) (q (w 0x194c2e1c28f0bb9 0x19410b460589b2 0x1e2c4998bde80cb 0x502318c62d1152) (w 0x22ac3fe4141888a 0x1f8c2bc81d10c62 0xbe62ae82f8888b 0x18c62d185910ec1)))) (q (q (q (w 0x175a329c4110039 0x2843b085bb0b1e 0xea2335c4090822 0x160c4c9466d881a) (w 0x19d62ae85d68ce7 0x27f233bc66110fd 0x44c3c5467f8b3e 0x1a0624a849710fe)) (q (w 0x11409b84470101 0x10ac36380a9171a 0x75c571818f147e 0xb141a080d301be) (w 0x13e434081a1058e 0xa9439b882f0a86 0x245c5a484d48103 0x22b2223c62b09fa))) (q (q (w 0x1ea440988bd088a 0x21ec4558812888b 0x20644084470102 0x27dc3c5849d10fd) (w 0x282040c08115e2 0x176a0d6c1ad0372 0xb4c3f141b9848e 0x1a0e06881548d03)) (q (w 0x1a162a983811431 0x1962344c5071039 0x29ea196c32d09b2 0x12943b0468f8606) (w 0xa3c3354691892a 0x13f438484d50c0a 0x18162a886210e32 0x263a335c4d509f9)))))))) (q (q (q (q (q (q (q (w 0x9ee29085d704f6 0x1a5628f83db0ba9 0x182433c89010cad 0xbfc18087e30762) (w 0x274234bc737105e 0x1a043e388c917c6 0x18c5f846998ffa 0x1a043e38737105e)) (q (w 0x220234dc2950f52 0x1d8409785b907d6 0xd6c1fe83db073a 0x167430684ff0bae) (w 0x20bc03187a90102 0xb1c42785590e6e 0x2fc434087c7054a 0x4be34d884f0a8e))) (q (q (w 0x1f1c39b882f00c5 0xc3444043db8d02 0x167417c84450d43 0x4bc5f883db0f52) (w 0x1f1c39b882f0d36 0x684274412f8d02 0x18c42ef82f907fa 0x27043d482950102)) (q (w 0x157434087c70ffa 0x21fa040c87b17e2 0x17b430886190b4a 0x1cdc41786a3018e) (w 0x1a043e387fd054a 0x1a5c19d43db8f16 0x188427a8aef0342 0x28fc069802b10fe)))) (q (q (q (w 0x452069c6810f8e 0x22ac06944458e36 0x150c45e82a5058e 0x1a043e3812f10f6) (w 0x34c10e888081a7 0x1ea4040884f07b6 0x22f44e0802b03ae 0x4bc43d84f9058e)) (q (w 0x1ff41528737105e 0x20634c86810f8e 0x176a069c5471511 0x10341bc412f851e) (w 0x19fc1c2856315aa 0x1254348855115e2 0x181444084f5094a 0x2dec10ec6810f8e))) (q (q (w 0x111c3188238870b 0xb642fb87690cba 0x1f8c2de83350a62 0x87610e83851102) (w 0x18c3d486310d11 0x1f8c16c8769088e 0x1a043e38737105e 0x1cdc417821d0d42)) (q (w 0x19ea10ec6810f8e 0x9740de84350056 0xcec45e88c907ca 0x97615282e50672) (w 0x2063fe80810439 0xf5c162806d050d 0x280c31e89570c2a 0x8760c18aab0c72))))) (q (q (q (q (w 0xb961b8818317f9 0xbe017802d0595 0x2e121b8c9b51115 0x75422d438587c6) (w 0x106c073843107b7 0x39e21984390832 0x10662a8820f0e65 0x106e2a4835f14d5)) (q (w 0xf6e2c2857d07b5 0x1d12218c3411041 0x25940bb826b12d2 0x26c44ff89c70a56) (w 0x111e1be84f906be 0x2202302c4a30f2d 0x126c33fc89f0172 0x12c433f4689893a))) (q (q (w 0x1f4c3448af9095a 0x45e0e78169022e 0xbb40a4832115f1 0x6a418b8735022e) (w 0x20842c48075062a 0x2aac56882868353 0x1fba143c5810af6 0x12745ba42ed85aa)) (q (w 0xc8645d8640862b 0xde218ac3150b1e 0x26ec3e943798ab2 0xc5618a806f0cff) (w 0x8a43808bb915f1 0x267c12c825300f2 0xc43804689839e 0x45a018c1cf028e)))) (q (q (q (w 0x2e0ba800b066a 0xc60a4803115f1 0xc4179824d0015 0x1a22005c3350352) (w 0x2c14b85890526 0xcd40b381168017 0x5a208bc031109a 0x2be408b88b90286)) (q (w 0xc4426800b07ce 0x1e40f8821a8017 0xf2c11486f50e02 0x2e0e7800b0782) (w 0xb145678a9300a9 0x2e6a018c9990af6 0x1bc5e2411780de 0x5d657784a08287))) (q (q (w 0x1d8a0d4c4c71719 0x19bc1c9421b85be 0xa4e4828756849b 0x18da14bc38b09c5) (w 0xb7c40f43938ac2 0x16260a582f28ac3 0xc9c19481af0975 0x18b40788a790de6)) (q (w 0x6be143863c81e3 0xa1e1418281074d 0x105225dc42f0095 0x1a3c0e9867b050e) (w 0xec56a41d3917a 0x1056010842f1142 0x12f2344c42706ad 0x6ac05041af835e)))))) (q (q (q (q (q (w 0xf4c1cb41ab836e 0xc1412e43d787ae 0xaac105425d8c3e 0x1a6624084dc8d2f) (w 0x1a6e30f8305148d 0x2322350c2a708b9 0x54e1f5869b02a6 0xc34325826702dd)) (q (w 0x5be15283050c3e 0x99e03384730cd9 0x1f4230fc3e31561 0xd6c5ab466d923e) (w 0x99e2ae82668d37 0x1aae090846111e1 0x245a34ec69d0899 0xb4c3cc46ad8bce))) (q (q (w 0x1ac6282891a8d5f 0x128209dc53d0275 0x93c32046b3898e 0x1ecc455879c849f) (w 0x1bc4208b8c8d83 0xc04310870f0856 0x182451f833b05fe 0x68418683410f6a)) (q (w 0x1e743cf87a10e1e 0x1b0425086c10d5e 0x1b0416c87548d83 0x1ea416c805e8d83) (w 0xbc05246c18d82 0x2b3c55182a70552 0xa2c1a040a5858a 0xb643aa88c50342)))) (q (q (q (w 0xbd2145c79f0f66 0xa2c2f38aed131a 0x1824192862d056a 0x1bba145c6c10f6a) (w 0x20c414584ab0932 0x1b0415a87b50c12 0xa2e16c805f0f52 0x79c43884250afd)) (q (w 0x1b042ac828b0a0a 0x1ed416c805f0f52 0x1141538ab48517 0x95c3bb46c387ca) (w 0x1e84387806f0aaa 0x1b644fb87b28db3 0xa2c357879f0eaa 0xa2e36082d900be))) (q (q (w 0x14ac297826b0409 0x81413480cc8db3 0x9b41318338819b 0x98c4fb85b484c7) (w 0x19e435b80cd0a5a 0x13e405281df03ae 0x1be438d83890a86 0xb3a066c3e5126e)) (q (w 0xa1417f80a9117e 0x1c3c21a83410676 0x1d5436082b50f3e 0x1922167c6c705b2) (w 0x27dc20687b50bce 0x192613f8261118a 0xc1c3da862d0d59 0x192419c8a4b05fe))))) (q (q (q (q (w 0x3342a6820f059e 0x1e8438783e5126e 0x1d54360879f0d5e 0xa2c3d782d900be) (w 0x65c0d084f4819b 0x15543bb46498682 0x192413089b700de 0x1a9c05481108c93)) (q (w 0xaac1a082a703be 0xb1c16581330272 0x36c0cb8ad1136e 0x192425787a10eee) (w 0x1d5414587af0223 0x17c3d486c10f3e 0x1abc06687b305b2 0x1ea408886c0819b))) (q (q (w 0xa2c3d7879f00be 0x17e16c87550d5e 0x83a088c2630b69 0xce2099c20312e2) (w 0x13e42968ae304d2 0x141c22983828c93 0x2a0c16786490966 0x1c6c2a481110266)) (q (w 0x1c3c1f289370df2 0x18b419286090f42 0x17c3d989f70f6a 0xa2c3d780cd0f4a) (w 0x1e7c35782d90eaa 0x1bc2aa405f8d82 0x4ce2d982f8819b 0xeaa145c5510bb9)))) (q (q (q (w 0xb5402f4035806a 0x185430b83ac80bf 0xeae283865e859f 0x148a1d6c4bf0785) (w 0x2b52229c33102c2 0x9409c44b38042 0x1902012c365005a 0x15e4320436580de)) (q (w 0x15962b385648aab 0x1e6a2b3c0af0915 0xf2c49a405f80be 0x19d648586748d4f) (w 0x616246818509b9 0x72a246c6230aa9 0x1d840ed848d15ca 0x2bd2246c49d0962))) (q (q (w 0x123443d45558c46 0x127425887610aaa 0xb6c3e3448d8cde 0x2172246c815091a) (w 0x1232356c4b10aaa 0x2b9c209448d895e 0x197414685d68d5f 0x1c242de85070aa2)) (q (w 0xd7c52d80e68cbb 0x1b062c2857d0a92 0x1d1437b84c507c5 0x14ac1358a070b6a) (w 0x1b6e27c8b431412 0x57423f80c307b5 0x14640ee823f02b6 0x15245a186db0716))))))) (q (q (q (q (q (q (w 0x8fe2c2857d09f2 0xcf40bc86450e89 0x282428c826b047a 0x8fc1a6834b16fa) (w 0x2d0c0ce84e909ca 0x1524577857d09f2 0x1e04257882e847f 0x160c421823f14b6)) (q (w 0x2d7c34686ba847f 0x9a410243db8db2 0x146411e834084d3 0x11fe27c85490a2a) (w 0xce4136c26d16d1 0x6545a183b10d1b 0xb645e346dd8346 0x2c7c25787ec8dc3))) (q (q (w 0x5f6370875902fa 0xf8c33c84210866 0x11fc0ce81a10dba 0x160c2be8585047e) (w 0x76c0ee81d5047a 0x15245a185190a2a 0x2bbc228423f89f2 0x1bdc21485b5067a)) (q (w 0x113219ec3e307c2 0x11420f85650196 0xcf42be899303aa 0xd841ae834b1686) (w 0x14ac135841d047e 0x15244e384f906fa 0x11340bb83c28197 0x11435d841f011e)))) (q (q (q (w 0x14ac1358b430db2 0x10a4272408f86fa 0x264c2be83e10982 0x32c141808f0376) (w 0xd841ae834b1686 0x14ac135841d047e 0x15244e384f906fa 0x252c3ff8384811f)) (q (w 0x8d42868583123e 0x16d45b783ec8197 0xf8c19e86f70506 0xe160bc833a867b) (w 0x1344271838b0db1 0xecc1d386f10d52 0x10765778b430b62 0x10740ca838509c9))) (q (q (w 0xcf4047899303aa 0x2d0c11f834b06ba 0xcf42be854909f2 0xd2c1ae84f91686) (w 0xec219ec549047e 0x13921c2c1950346 0x1914272441d898a 0x13e45a1841d0e8a)) (q (w 0x10762a48aef076e 0xa5c504441f8676 0x70610f82410382 0xc140e081db02f9) (w 0x130c30e864b066e 0xe143a283f10d7e 0x107c0ca81a30342 0x13e45a1833d076e))))) (q (q (q (q (w 0xd74065836106be 0x32e2a4823f0696 0x8120e0c47d09c5 0x11ec27141c38386) (w 0x65421487e0843f 0xf8c30d84e909c6 0x292c0be41c18382 0x90c4c982371566)) (q (w 0x87c1f1857d0ad6 0x70429681c30bda 0x23c065852b0716 0x8fc1a5835f06ba) (w 0x23e2a484f91686 0x13a40ca81a3074d 0xe2c5a1808f0d52 0x8fc27c80cb0a56))) (q (q (w 0x754102408f8a92 0x13a20bec57d1326 0x14ac1c5808f070a 0x13e42a48b430196) (w 0x13e4346408f847e 0x23e2a4808f0502 0x14aa065cba30eb1 0xb643ab41958716)) (q (w 0x70e4de808e8383 0x107c273864509a1 0x28244e3852d0716 0x1bc4047819d047e) (w 0x70c14182810766 0x87e27c85491686 0x87c1ae817d07d9 0xa0414183a70d52)))) (q (q (q (w 0x2d0c11f834b0386 0x6520bec4f90a92 0x152427c84e9083a 0x31c2b283e2832b) (w 0x1140aa86b7018a 0x1160ea823b040a 0x15f41f186f71229 0x282429580451326)) (q (w 0x5e40b984e70716 0x13e40ca817d16de 0x8fc1b0835d0696 0xa04047819d0a92) (w 0x11604788c10386 0x23e2be858507c5 0x237a063cbcb0fb1 0x12c223417d88c2))) (q (q (w 0x65627c8b43085e 0x1e420e1c6810f8d 0x87e43d8897095e 0x2211bc0db1649) (w 0x9cc29c400995e2 0x220211fc98d045e 0x12c3f1424186e2 0x9bc32b42418482)) (q (w 0x9be19382f48487 0x17a139c58f16e1 0x843ab42978532 0xdf453689b0867b) (w 0x6d60da805e86c3 0xdc63e685490f81 0x18f21c5c1ab0039 0xa0c1d98aab08ee)))))) (q (q (q (q (q (w 0x13245c843b78672 0x2954254878887e3 0x10742528366883b 0x10761be881686cf) (w 0x21da0f9c1f300bd 0xd6220fc76b0042 0x230c02f44218a12 0x4400c83548853)) (q (w 0xf9c46844338036 0x2c043008427084a 0x1c544f6886a884b 0xc5e18b858888ef) (w 0x1eda23dc5591339 0x840e0447d85b2 0x10341c5447f8f8e 0x12a62ce805e8717))) (q (q (w 0x130613f8b870bbd 0x1a241c187510d61 0x21a2261c423084e 0x54c0b744c58942) (w 0x5be26287a682a7 0x13162c7859f0099 0x189c320810d10c1 0x230417f8759056a)) (q (w 0x1d5c03784af0ea6 0x1dcc0b788691756 0x23040b7410d93ee 0x9dc086875b060a) (w 0x43643489f70ee6 0x13f20b7c1fd00bd 0x2cca0fec5e709ae 0x166c34a44c9894a)))) (q (q (q (w 0x270a271c16109a3 0x1254599451986fa 0x14ae479858f0b3e 0x292264c4950991) (w 0x15962a1804503b6 0x1e0c050807303fd 0x52e31682f70296 0x19020ffc5930a55)) (q (w 0x163c252891d0b26 0x16e459944c98992 0x198432b84990956 0x13240ce833b05fe) (w 0x9dc08687750c42 0x16602c805e84ef 0xb1c06c80eb03a6 0x1c1c3af82770ed2))) (q (q (w 0x4343ba86210992 0x3661698757054a 0x21843a989dd0ed1 0x198432b85b91292) (w 0xc9416987570c42 0x4343ba80d90eb6 0x4343ae40d99426 0x9de57f886081d7)) (q (w 0x16ac337829901c1 0x39c3608a628533 0x1d62073c54906be 0x15ae2f7852b81b2) (w 0x2ed21d9c3b30dd1 0x2a34138436d86da 0xd4429742718bfa 0xb643eb452f869a))))) (q (q (q (q (w 0x4ec4bc88348b13 0x18bc1c080670a7a 0x94402f459d8aa6 0xfce2ad83f284a3) (w 0x2aa110c22100bd 0x38c4e589d30046 0x7a60f4805e8157 0x16ae2c38be9059d)) (q (w 0x17a2d8c1e10c79 0xa5402f41ef83de 0x7ee0fd805e852b 0x17a0f1c1e300bd) (w 0x169c02f41f183e2 0x16862d0805e8b4f 0x17a2d1c5a300bd 0x96402f45918b22))) (q (q (w 0x94e129805e84b3 0x17a2d4c5a900bd 0x8d4117425584aa 0x8c611a8230845f) (w 0x17a112c22500bd 0x8d42d6407980f2 0x16562ca805e8b5b 0x17a113c22700bd)) (q (w 0x88c02f42298452 0x1ce039805e8447 0x17a03ac07500bd 0x249c02f45d38ba6) (w 0x186e496805e8c03 0x17a125c24b00bd 0x8d44c64247848e 0x1916429805e8c3b)))) (q (q (q (w 0x17a325c6b500bd 0x233402f468d8e82 0x1ac611a8a768d2b 0x17a119c23300bd) (w 0x8d43df46b5958a 0xb5e16b805e8d77 0x17a35fcb1100bd 0x73c02f46dd9372)) (q (w 0x1b863a6805e839f 0x17a371c90900bd 0x153c02f46a58d4a 0x3a611a80e88a9f) (w 0x17a372cb2300bd 0x169402f44cf899e 0x1836306805e8b4b 0x17a289c51300bd))) (q (q (w 0xa2402f46e797aa 0xa6014805e8513 0x1cea374ca3900bd 0x13fc02f46eb846a) (w 0x1bb611a87f489ff 0x17a02dc23500b5 0x4c02f46ef903a 0xfee1fd805e8027)) (q (w 0x17a378caff00bd 0x2ec02f46f58ee2 0x5e00b805e8177 0x17a045c08b00bd) (w 0x8d411c42498492 0x1c065e2805e8473 0x17a0a1c14300bd 0x2d4402f4117822e))))))))) (q (q (q (q (q (q (q (q (w 0x3c6078805e8e13 0x17a318c63100bd 0x124402f41b98372 0x2e005805e8923) (w 0x17a04bc09700bd 0x8d411f40e181c2 0x8fe23d805e846b 0x17a0a5c14b00bd)) (q (w 0xa6402f427784ee 0xa6631186f080bf 0xd8223dc8a513b5 0xe1c39c436189f2) (w 0x1c3600c80110de3 0x1f8c387c0210eb1 0x169c29247198fae 0x89c2bb416f82de))) (q (q (w 0x51432542278a16 0x191405d86e505ea 0x6c38640bb85ee 0x1924361852c8a17) (w 0x6bc37c86a30222 0xa9c0628825048a 0xb142c0834b005e 0x1f9c4c989030596)) (q (w 0x150c38d84f91686 0x2454134852c818b 0x2b8c0568aca8223 0x150c27c83390676) (w 0x1d8c010884e815b 0xd601a80bc835f 0x2f63b9802110fd 0xbc2122c2d90fc9)))) (q (q (q (w 0x6d428f8b0d006e 0x53456d40378952 0x53645882bd0fb6 0x6d631c8b13059d) (w 0x152a134c3e5126e 0x9fc21842cf8aae 0x16dc2ea85d90b66 0x1812178c40d0a6a)) (q (w 0x164457c443181b6 0x10c416581db0b46 0xbc6167889905e2 0x2082292c54d0831) (w 0x1adc0998111015a 0x164414a86ff0d8e 0x4e41e2867b0cf2 0x75c0ef81db07ca))) (q (q (w 0xd6c1b589030abe 0x13e41d483a100a2 0x211c3a7804f0a86 0xb3c44c846d081a) (w 0x1b62028c49305e2 0x19e436b86b706fe 0xf9405281d703be 0x110c1cd854309f2)) (q (w 0xb3c44c855d00a2 0x10bc423874f0712 0x2a4218813880a3 0xd0419d8261050a) (w 0xf940c786c703b6 0x94a099c8470e9e 0x10c416542cf8aea 0xdae176882085e3))))) (q (q (q (q (w 0x10aa099c2f10266 0x98409c82ab00a6 0x94a1bfc43105e3 0xc4c34a81ad0442) (w 0xb2c40487ef03a2 0x128c3cb80db1192 0x226425485b3052e 0xdfc19d41338266)) (q (w 0x1d3c09988210682 0xaaa028c05110b2 0x1d3c10541338862 0xa0c140833b0266) (w 0x211c3a7834100c6 0x1b32028c36b00a2 0x83441e41338812 0x841b542538b7e))) (q (q (w 0x18e2028c0511102 0x2082189c63d0b56 0x1e5c06d82ed091e 0x144423874f062a) (w 0xdfe5f4819a862b 0xdcc13d80b50825 0x18340f984ff0952 0x37c2ac837f099e)) (q (w 0x123c270827f1132 0xcd41a088c504d2 0x2ac44088470e9e 0x14418a889f07ca) (w 0x2c455880880a3 0x2494423874f0626 0x1e5c1f280511042 0x2e18a889f0226)))) (q (q (q (w 0x19fa028c5a10c81 0x3e436e400b8016 0x17fc36e40ab8566 0x220205ac1090e12) (w 0x208401081970c0a 0xdaa13dc00b05da 0x2e005827b0342 0xb6c026829501c1)) (q (w 0x190431186251176 0xb543bd40e18b42 0xbb616c875284f7 0x1dec13d877f0042) (w 0x5de0bb861e862b 0xdae3a982d90ef5 0x282196c6090659 0xa5417c439b914e))) (q (q (w 0x1bc2d0865c878b 0x6e620481b88863 0x19c09d862f1069 0x108c47f413b8a7a) (w 0x4241c38bd28a6b 0x1d4a080c10101f2 0xfec542454b8342 0x27dc3ca45758c66)) (q (w 0x9743be888f0b4f 0x1e3416c84230ea6 0xc543c587810e16 0x15344148797001e) (w 0x1de43bd8509113a 0x169a007c77f02ae 0xc543c586470d66 0x169c3098a848b4f)))))) (q (q (q (q (q (w 0x16bc00783150f16 0x1dec2a684190422 0x3e2a888290f2e 0x1c9a0a9c25d02a5) (w 0x15343bd42118952 0x15d413487948833 0xb643a983150f16 0x1e52134c7810e16)) (q (w 0x14c42fb84311156 0x9a43be825d0f2e 0x8443c882d90ea6 0x55c3bc87810e16) (w 0x9763bd81d10efe 0x12f2134c5750f29 0x9a40ab877904ba 0x22f43be83150f16))) (q (q (w 0x9760ab877904ba 0x20fc351801f0d11 0x1e5c2508b8b02b2 0x12f43ca806f007a) (w 0xa8c15382a90ef6 0x22f416282cb0efa 0xc543c587810e16 0x1df200fc7790832)) (q (w 0x15fc3ca88ab0d76 0x1c140e88727149e 0xc543c581611312 0x7c0ed87910662) (w 0x1de412e877f001e 0xa041db400f82ae 0x7c0c982ec803f 0x1e0438583370ef6)))) (q (q (q (w 0x1dfc18a84f50f2a 0x179c304805a803f 0xf63be877b0f2e 0x16e17f83030612) (w 0x16c143825f06d5 0x1e04385833b0682 0x97c1d3405b8efe 0xfbc180803c8327)) (q (w 0xdac12f819f086a 0x16c00f833905fe 0x7e3bf87810e16 0xd0424780df06fd) (w 0xf61f281a10676 0x151c3c283f30ea6 0x1e2c00787810e16 0x16e00f877f062a))) (q (q (w 0x1e5c3c684c70785 0x1dec47688710c1e 0xb143be82a30bd6 0x74421d8785117a) (w 0x283c4bf84b90a6e 0x3c1e083cb0a06 0x67e2ac83150f16 0xce41a0826d0709)) (q (w 0xb142c3823d07c6 0x18e44ab863d0bc2 0x1e043858ab31556 0x2a1212ec77f001e) (w 0x7c02d825d033e 0x113200fc3150f16 0xb4c3bc405b82ee 0x1a9200fc77b003e))))) (q (q (q (q (w 0x1a720bbc01f0ab2 0x43c090878d16e6 0x1e2c0a1814d0f2a 0x27543c6414d862a) (w 0x1e5c22e81bb0f46 0x232445e81530056 0xd6405f814d0efa 0xddc27b85fd0a0a)) (q (w 0xa4411f85211272 0x1564507860d0f0a 0x1e0438584cf0952 0xc543c5850d001e) (w 0x1de400f81f30efe 0x2a12015c77b02ee 0x4043bc814d93de 0xc543c585030a0a))) (q (q (w 0x5de01580d10efe 0x34416581d111d5 0x4020bbc1770056 0x1e2c0bb87790116) (w 0xac00f877f062a 0xcea00fc01f0952 0x63417f82d90a96 0x1e5c2508609150a)) (q (w 0x50c037877d02a6 0x1e543bf87810e16 0x1de43bd83150f16 0x2b40eb81108057) (w 0x1af436586f7018a 0x16041f083e313ee 0x3c27c85430f02 0x7c3c8877f0e36)))) (q (q (q (w 0x18f43bc802b1556 0x1de2015c1570056 0x3c583808b82ae 0x2b6015801f0f22) (w 0x18840568579013d 0x7c3c887c50f2a 0x1594045409f8056 0x1c2c18a877f001e)) (q (w 0x13d400f87910056 0x1e5c015891f0f2a 0xc5400f8791013e 0xf9403d8312801f) (w 0xae2ae88a2803f 0x186431b850f0369 0x9ec007407b917a 0x22e38080e0801f))) (q (q (w 0x1dd204fc0db001d 0x128c007400b8016 0x2e569800a815b 0x15343e789890985) (w 0x21f40b0820f0662 0x3862a9813a818b 0x4c4079842714fd 0x3f4007413186de)) (q (w 0x4ee16a87ec81fb 0xe0407082e70ce1 0x19c2ae87470aa6 0x19ac005406788d6) (w 0x55e360841a81c3 0xe841d4836d0065 0x108c2318b008067 0x41e083800e82ef))))))) (q (q (q (q (q (q (w 0x1fa20cfc5bb11c1 0x164449e87b7160e 0xabc15a85790796 0x17ec2ff819f0aee) (w 0xa22116c8e1045a 0x14e212ec07903e2 0x17d42ff820d0aa2 0x23840cf822d04bf)) (q (w 0x9e404c419f96b2 0xa3c2ac82170426 0x7e447085f504a6 0x1760d382b500ba) (w 0x1eda04cc5bf04bd 0xad415781a78fce 0x2643f482b50fda 0x67c47082b500ba))) (q (q (w 0x94202ec8e104ba 0xbbc5bb824703e2 0x1e407d805d02d2 0x1bcc175807082d3) (w 0x17ec093864080e3 0xb7c15a87d6824f 0x2b542ac89e8833f 0x12bc32086610016)) (q (w 0x127425880110b1e 0x67c2fd85ff0256 0x8b62ac85228427 0x1f643f6806d0fc5) (w 0x84c3db82a30e2e 0x1b615a82af02d2 0x17fc1bb81f91635 0x12042568011165a)))) (q (q (q (w 0xabc0b487b70546 0x42036c06d056a 0x1c432f85b9095a 0x84e24d85fb0bea) (w 0x3ec1098b150015 0x84e15a806d00ba 0xb92129c04b16f5 0x148443d88971076)) (q (w 0x1c5c46782c503a2 0x173c2e482a30bfe 0x2c03886590cbe 0x17d43db821304a6) (w 0x3ec15782b50bf6 0x1b6036816900ba 0x440388661024d 0x1b424e80fb0962))) (q (q (w 0x1bc3db405d80ba 0x1740058ad50aaa 0x4415782b50256 0x12bc036849d0962) (w 0x2cfc40f405d80da 0x1740cf406d8f76 0x1c615a872c80bb 0x17615e82bb00ba)) (q (w 0x1c1c3af82e50ee5 0x18842c98b1681f7 0x12542528954824f 0x67e040881482d3) (w 0x84e24a84a5137d 0x7dc52b4253824e 0x1ca40ca8b0f00ee 0x642a38a1106b2))))) (q (q (q (q (w 0xd9c0b4801b0022 0x11a433e8495094a 0x94c01084c908e6 0x13f40938633085e) (w 0x67a129c6210b26 0x1bcc129825d8942 0x12843f142538b26 0x9762c9825d064a)) (q (w 0xde212fc3251435 0x18241b08b0f00ee 0x151c1ac825f116e 0x5a400d80110032) (w 0x11a433e8495094a 0x10bc01084c908e6 0x164c27e812704ba 0x1eea129c2530c42))) (q (q (w 0x94c109425d85a6 0x129450d4253824e 0x19643048127092a 0x13ac31082530b26) (w 0xd641aa889484a7 0x135400d80110032 0x49c310859309fa 0x1254587425f8b3e)) (q (w 0x9a62cf8599024e 0x9b612f85791326 0x64285835504cd 0x49c24a801b0022) (w 0x70c4d9867c84f3 0x18842c984d50932 0xf1c4d9872484f7 0x6c008801910ea)))) (q (q (q (w 0x9b40ed827904f6 0x16842cf8579024e 0x49c109825f04d2 0x174428f8b0e8427) (w 0x21d400e854706c2 0x17040b4838b0356 0x142c129865508aa 0xd641a98357137e)) (q (w 0x4400d801906aa 0x125410984a10ec2 0x18842c984fd024e 0x5a43048a1a82d3) (w 0x4ba0b4c127092a 0x84c26c85930ca2 0x176a097c16909da 0xeb20d5c5c10486))) (q (q (w 0x1d8426b8955082e 0x6ac02488750942 0x164c3108213025e 0xd540b484d909da) (w 0x6400d801106a6 0x125412989bf0a16 0x1294109890f024e 0x122097c6650093)) (q (w 0x3744e4416985be 0x84e16d89ea8357 0x1a4431983670356 0x5a40ff84950942) (w 0x4bc2cf8049024e 0x25cc0ed82128093 0x167c4f985a10af2 0xd541ac889c824f)))))) (q (q (q (q (q (w 0x167c008801b0032 0x49e093812f97ae 0x1a4458780dd1359 0x18cc12683670942) (w 0x164c14e82f910ea 0x129409382df0992 0x13ec2be8516824f 0x6ae14e82f882d3)) (q (w 0x163c1e0850306f1 0x84e2c9894283ff 0x7fc43a4127824e 0x6ac2ef88550812) (w 0x164c2a3854300ee 0x1de14e81270a82 0x1024587854910e9 0x164c0d585df10d6))) (q (q (w 0x72c14e81270a82 0x1dc0e5812f00ee 0x84c2cb40778942 0x1254024800b00ee) (w 0x37406d87c68093 0x49e05e881e80ef 0x1f72097c0db0159 0x126c00741ab85aa)) (q (w 0x84e24e800e83ff 0xe52121c8b30e4d 0x32408580cf087a 0x72064c1210846) (w 0x100a067c46709a6 0x17ec166410b8766 0x94e35785d48243 0x36c071848d001d)))) (q (q (q (w 0x9a6238859c84bf 0x81a136c4d70015 0x21c5a181fd089a 0x10c023807f010a) (w 0x75c2c0851103c2 0x184c30b800b0c7a 0x18e430885e10bc6 0x28141f282c5007e)) (q (w 0x142a01fc9570e36 0xa5416486b50936 0x74430c800f0fe6 0xb1c1628a2d01b6) (w 0xfc09589a7140a 0x10e054842a807f 0xd0409c82ab04c2 0x255c01f4047936e))) (q (q (w 0x288a042c445007f 0x43c273813707fa 0x4b41c085c5097e 0x21e23184230a7a) (w 0xe7c27386071531 0x175c10b83fd09c2 0x80c2bc855d0bb2 0x14bc28a81d10b5e)) (q (w 0x21c2a1890316fa 0x21e1a8834b08c6 0x24540f0ca370409 0x1c2a18b7d0a5e) (w 0x17ec0b841fd876a 0x1f6430481fd0756 0x1124005810f097e 0xd344198b79089a))))) (q (q (q (q (w 0xc42087c2ff069e 0x259456782c3173a 0x21c411854905e2 0x9fc1308a05021e) (w 0xfc46281a10682 0xd34391834b105e 0x18cc0108335010a 0x16bc5be8506807f)) (q (w 0x16342cd850a810b 0x15640428b550bb2 0xd34095839707fa 0x7b437540858696) (w 0x2142a386e10a0e 0xbfc01f883b0c66 0x6841a0827f118a 0x25fc068814c810b))) (q (q (w 0x21e1b7855702ee 0x208c04289f70015 0x20ec010882f010e 0x2164628845007e) (w 0x18b405182830ba5 0x1f6445587f30416 0x20cc5bc83f10016 0x3c391834f010a)) (q (w 0x6841a08261108a 0x127c2194085918a 0x10342ab8b8f12fe 0x21e249846d06de) (w 0x98c4b586b90809 0x2df42978399072e 0x744121854712ca 0xd3416382cb0bca)))) (q (q (q (w 0x21c41183af0696 0x20bc01f883b010a 0x20bc042812f0042 0x64c21540858042) (w 0x43e2a3839c8147 0x2a097caab0535 0xb74086414d8bce 0x67c4ae887e82e3)) (q (w 0x1f1a0bbc33505c6 0x67c43f806f02e2 0x5dc462833505c6 0x9f417e4171860a) (w 0x24a448885ff1136 0xd6c12041778c4e 0x212438a82d900ce 0x187441682fd04fa))) (q (q (w 0x121c0bb81e703f2 0x4341ee84b50796 0x3340ac85df0bae 0x1242cc855900de) (w 0x20bc19a81c3022e 0x5c43fe86270c86 0xb2a033c27f10fe 0x70a03bc2c100ee)) (q (w 0x3c417873704ae 0x2b5403389bc822f 0x432033c00f022e 0x169208bc2dd118a) (w 0x1bc3568ad502b2 0x20bc03386810f8e 0x21fc0b887fd0c4e 0x19e4fb887f0092)))))))) (q (q (q (q (q (q (q (w 0x5c643d803f0385 0x21fc33087010101 0x2fc4033800b02e2 0x5c6110826e8103) (w 0x1dc3fe80cd001d 0x1da40ed80630472 0x1cdc16982d90f8e 0x21ec033800b105e)) (q (w 0x67a03bc7e30102 0x19c00583350bce 0xad411282088103 0x4cc3b0417783e6) (w 0xcb432c828f09aa 0xc942ac85e7031a 0x20431687e30c12 0x20603b80670016))) (q (q (w 0xc8a0c9c23917bd 0x19c00583250c12 0x19c0c9800a83f3 0x1824327896e8327) (w 0x19c0058325056a 0xad40bb814a83fb 0x8e4005414b864a 0x64c0a5417780ce)) (q (w 0x19840fe865f0b82 0x18b4304876103f2 0x1dc033800b064a 0x8a433081928297) (w 0x16342dc8577031a 0x18b430480770a06 0x636033800b064a 0x64e2cd866113f1)))) (q (q (q (w 0x24cc0f980bb001d 0x1da40c9887f02ee 0x2040a5859b05b2 0x2c19282b50c5a) (w 0x63403b855900ce 0x5dc33087668103 0x20414a82d90ed2 0x1dc033800b0ab2)) (q (w 0x2c455867680ef 0x1dc0cf87fd00ce 0x2a033c7e3066a 0x7043db40778cc2) (w 0x1c1a040c021043a 0xd2c04080bb97ee 0x1eda040c0211406 0x204033414b88fe))) (q (q (w 0x28437986628103 0x1cc0f8825882ef 0x1620c6c093048e 0x2ec0e94193882a) (w 0x8420a805914b6 0x1dca02cc8050306 0x8405dc7ed05b2 0x8402c80ba833f)) (q (w 0x166033804b0016 0x50a0e0c4bb0015 0x7440c087e903b6 0xf320c0c7d500de) (w 0x19c20a800f093a 0x7e603389dd00de 0x12740bb84910319 0x174078872d02e2))))) (q (q (q (q (w 0x3c3ea87190776 0x3c60fc814a80bb 0x298432c83251581 0x704078860900de) (w 0x19c4ee800f082a 0x2040a58059097e 0x3c60cf806680b3 0x3c202cc08100b2)) (q (w 0x9941ec40818102 0xd0419c81a3070a 0x209433c8693050e 0x362078c2c5054e) (w 0x840e0860905b2 0x3c20b8c08100ce 0x60c3ec871716ca 0x22f402e89dd17f6))) (q (q (w 0x105402c89dd066a 0x19c0a580810382 0x64c0e0405982e2 0x74a02ec0670102) (w 0x60c5fd81810e2e 0x16402e8a5b00ce 0x19c0a5808102e2 0x52e1e084cc80b3)) (q (w 0x35e07280d708b5 0x19c01080590991 0x5de353836482e3 0x12640bb84ab0a15) (w 0x16a42ca850a82ef 0x60e249850a8303 0x4e415581350085 0x36c4db8261164a)))) (q (q (q (w 0x189c0bb4043832e 0x4d601080670256 0x10e0cb80430681 0x10c41d874304ad) (w 0xa0c1408696831b 0x36c1a089b700c6 0x1d0c0c68193832e 0x5da0c6c0431076)) (q (w 0x84033812b0c42 0x65c06d8046833f 0x10e021818d0e86 0x11e01084a300cd) (w 0x1c0a0c6c043001e 0x25b437385790dca 0x9fc09a81cf112e 0x68418683411006))) (q (q (w 0x19c3a1883b031a 0x2c021800f0042 0x1fb412583f6826b 0x12bc0d1c021100e) (w 0x68419d83eb05fe 0x2c007802100ce 0x19c09a803f0946 0x4d6021800f0042)) (q (w 0xbfc0cf803f0345 0x66a0e0c1a10676 0xf940e088bd031e 0x210c0d083410676) (w 0x6340cf803f0e96 0x4da0e0c1350086 0x2e3417485ed0282 0x28c0de81bf0152)))))) (q (q (q (q (q (w 0x1a3c15288bd08ba 0x98455580430c32 0xf940d08341118a 0x1d0c41d848f01be) (w 0x4d40cf81c1112e 0x15c42d18b0e8147 0x7c403c825104b2 0x73c5a9849b0e06)) (q (w 0xbfc13f80a31006 0x19c0d088c50682 0x704021800f0042 0x10c0078047026a) (w 0x20ec01e818c8147 0x2e5201ec0a30e86 0x15c27385490722 0x278c0b681790d0e))) (q (q (w 0xa0c0ed804301e2 0x1041f2833b0682 0xa9c59280df0342 0x15e051803d119e) (w 0x15c42180cd0fe5 0x10c00780211382 0x634051803d007e 0x128c04f89ee807b)) (q (w 0x2a01fc02100ce 0x19ec143404389aa 0x14b430a839280af 0x231413086c3022a) (w 0xf40e882111496 0x21424780df0626 0xfc1f281a10082 0x2a9c0cd409f8c9a)))) (q (q (q (w 0x27c051c8c51496 0xfc04281a10082 0x10404280a2813f 0x24e2051c03f0342) (w 0x7442938a0d0936 0x12a404f85410146 0x3c0108067007a 0x123c06f83130226)) (q (w 0xf940d08041010a 0x7140bb403f807e 0x21601080670256 0x36c0ae823b0595) (w 0x6842578341001e 0x840338049010a 0x95c0c94085807a 0x2143a58843001e))) (q (q (w 0x8c350409f807e 0xf9416582c70272 0x3c06d8197013e 0x210c3a5803d0a1a) (w 0x11c04fc03f010a 0x215c1ad810e808f 0x133c30680af0152 0x1a3c0e8842b0422)) (q (w 0x1d2c0108067117a 0xfc042833b04c2 0x11c0d08341007a 0x68419d82ff0346) (w 0x544042803f008e 0x20c41fb4047813e 0x201c3f68609056a 0xf40ac80630016))))) (q (q (q (q (w 0x210c3a5802100ce 0x27c0a8803f010a 0x128c04f403d808e 0xf60108067007a) (w 0x19c09581810e11 0x9c4098403f8042 0x18e024881e808f 0x19a042c0671029)) (q (w 0x12cc033404b8096 0x28e254823e813f 0x13fa014c0730051 0x15640e64073852a) (w 0x26e0b0809a819b 0x17a00bc2bb002d 0xa7c015405f8782 0x36e239838a8057))) (q (q (w 0x132a06fc33109c5 0xf405340f18696 0x32615c80c8814f 0x1b6a048c4f90121) (w 0x118c471410f8a8a 0x4c6316800a822b 0x2a09ac6090015 0x18a400541378c0e)) (q (w 0x546315800a8283 0x2a0acc5bd0015 0xc94005416d8cd2 0x636283800a8303) (w 0x2a0c9c5b90015 0xc6c005419f8b82 0x6f618c800a8347 0x2a0dfc4db0015)))) (q (q (q (w 0xc7400541c18656 0x73618f800a838b 0x2a0e7c3290015 0x162c00541d3864e) (w 0x7e626c800a83e3 0x2a0fec65b0015 0x196400542038cae 0x81e32a800a840b)) (q (w 0x137a005c65f0015 0x51c00742098c86 0x5160a2800e828f 0x3a0a4c149001d) (w 0x12b4007420b8962 0x3d607a800e8423 0x3a07bc0f7001d 0x6cc0074217895e))) (q (q (w 0x40e081800e8367 0x3a082c105001d 0x59c007407980f2 0x1d603a800e82cf) (w 0x632007c497001d 0x80a114c5af0a32 0xa3c55d4239833e 0x9062a88532847f)) (q (w 0x12f456881d70b61 0x26fa121c71b0da6 0x3d439042478426 0x82c12342578206) (w 0x6260c48208848f 0xbea104c9c10fe1 0x5e11280170292 0x192112c1810405))))))) (q (q (q (q (w 0x1960748231038e 0x4dc13681150e61 0x2432074c42308c2 0x14f44514115831a) (w 0x74414b8258838f 0xfa410586fb01ce 0x1f043e68273079e 0x1c4c3de87c713d6)) (q (w 0x98e4d7820a81cf 0x180412c80b10825 0x1bec0e881db0b42 0x19bc1318551053a) (w 0x277410540b18092 0x21ac0588b0f0417 0x98e16a87e28163 0x2c643580e70162))) (q (q (w 0x2c443a820b109d 0x2682058c86b01ce 0xb6c05840e78aa2 0xb6c14940b18396) (w 0x2c4109833501ba 0x26b43e6420b8386 0x6ac0e1886b05b6 0x18942b4420b8416)) (q (w 0x84a137c0b104cb 0x1b2443d427193ba 0x9bc2bc85a104e2 0x21ac05881ab0416) (w 0x189c004856a8163 0x19042bc88828357 0x143433782df0356 0x1dba0d5c21703b6)))) (q (q (q (w 0x1d0c41d80a705be 0x82e02481cb08ee 0x5841c685b704a5 0x9be02484770b32) (w 0x10bc319820b043d 0x82e337826f0162 0x208c39580a70435 0x12410581ab042e)) (q (w 0x5ac54041ab8162 0x5ae3378aa30af2 0xd2405382df1665 0x6c00c80110da2) (w 0xa6402f8a850932 0x12431981ab0e02 0x190202fc66f0162 0x12ac24c8a4d04e6))) (w 0x2c402f82db0357 0x5f8cde 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1026922973178863641),(5,9224480053219892379774),(7,14697627676),(8,128657491853445),(9,139104798384172),(10,9445872513890881675300),(11,9224214307852568068124),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(15,4611983285142872596486),(16,5704785945),(18,97926090784102505085403161),(19,102266795630643),(20,882786900556947500),(21,140753461911697),(23,4630945797),(24,2535558722512811341258236180594694),(25,70126110225840185393356998),(26,38552236802006370609541773780141088904),(27,70126147119328881762574380),(28,954875284611965077),(29,16980599013),(30,4362510361),(31,69219342083116677621710873),(32,2147688455),(33,122610244370528),(34,3800484196077745479725),(35,125908377215129),(36,2072672),(37,14228119617),(38,9335106463470297022591),(39,14362927207),(40,140754468945964),(42,1783494179029614658),(43,1338799980857118997800977933844484),(44,116560312934465),(45,20937491106743614927114551351960977474),(46,116560312672300),(47,1139520669840564326),(49,105561438552128),(50,4848075321336248710787372625829933),(51,14227767361),(52,262470491963567748312358699024),(54,1135023667216285760),(55,17249050677),(56,842271547481800836),(57,140752857989164),(58,79724055724060),(59,17249050750),(60,77524495597596),(61,4612140918277595897862),(62,1062977070777671843),(64,138552693653569),(65,99516003557441),(66,14228652116),(67,125908377215072),(68,53331481927712),(69,140754468380716),(70,12886384704),(71,14499631789826468495405),(72,486445941273698309),(75,102816485113900),(76,12013920358),(77,1153050712592744550),(79,125358553686081),(80,11678236816),(81,16577765420),(82,31435797930625202546573318),(83,38386973738381490360885254),(85,1031441424804110380),(86,14294974492),(90,8707894644215712358444),(91,12819243169),(92,68725181513781),(93,16912449560),(94,1135023664531472449),(98,1126025815219691622),(99,548888),(100,609134811717857617114618585235),(101,12214239256),(102,15772459189),(103,77379333097628834548940896),(105,495452590436966473),(106,8389238829),(107,2150158270166174214993048353546246),(108,1139545957937119256),(109,9445732875369163464800),(111,1153052361860161638),(112,9445858986051112845408),(115,1153051260939149414),(116,968391027940376672),(117,105563317854232),(120,32039855012065095822385156),(122,99515802738716),(123,117107988783132),(125,9297843607025775648792),(126,117108257234972),(128,959366237305086017),(129,99515802624028),(130,117107988668444),(131,117110136283164),(133,24483552076579908591157254),(134,83571407069208),(135,17614360282432519330025268116074283024),(136,7424089861764685674801772756459554),(137,68723033743385),(138,108862792253542),(139,815221358052515902),(140,9076770979995400216723),(144,138000857333908),(145,819742003801809042),(146,53331682893849),(147,1135023667216056444),(148,963870386419859607),(150,999917329072070758),(151,37782953730601771575296044),(152,16845856894),(153,9445777926760680521824),(154,16577388670),(155,16577650814),(157,16913014908),(160,16846250110),(161,139100770705452),(162,102815008776220),(163,102814740275228),(164,120409073868828),(165,1044961022799683789),(166,17248010336),(167,9224241334399142150288),(168,16846119038),(169,4685770268035720323078),(171,3726625148992850468870),(172,16576921702),(175,9224389968582357172326),(176,15638241382),(177,9224480046622017118371),(178,16912916604),(179,10000375836),(180,481942341511651364),(181,626462042299208540444873367588),(182,17248559230),(183,9335083949869669720108),(184,1139527266038120513),(186,1139527808612573201),(187,76473782422012437952110636),(189,1153027619291390103),(190,9076798001594171441248),(192,105015911309438),(193,8634035605377087438913),(194,122609909063777),(196,1004422573805527137),(198,16040050790),(199,119989614136321549866778630),(200,69825498669088),(201,16040943742),(202,31435871794170939535073345),(205,14610258190179724689414),(207,16040452222),(209,106115691372670),(210,1153052361860161737),(211,6715425559489593253933),(212,572010484828872721),(213,1153060607123423284),(214,106114550341728),(215,954873082366459969),(216,12953501724),(217,106113677795356),(218,217711691735106),(219,88520954880096),(220,77380034168477575533035564),(222,106115691405438),(223,122610245099646),(224,105015642808446),(225,14227767348),(226,106115691307134),(227,9445804932963335544934),(228,53330542067743),(229,139103993077862),(230,106115691176062),(231,105015911112830),(233,105015911243902),(240,201763471024162),(241,11074297900),(242,99517749026964),(244,8707705475438841454636),(245,139103590695093),(246,130857253134438),(247,12148056108),(248,141300197212256),(249,15369281580),(250,100067706183826),(252,122606217838688),(253,99516876365868),(254,1153052361390276734),(255,14698586140),(257,9445859000902036734078),(258,9445859000900962992254),(259,9445859000902036996222),(260,7084387449364791337005),(262,11745419366),(263,12282290278),(264,14295867420),(265,16980336668),(267,16980287516),(268,15302303844),(270,562996687095111686),(272,102816082649132),(273,129204361715756),(274,77380476935389484724707454),(275,9224444023324233981996),(276,1076429586952806473),(278,125909249589412),(279,837765199679471661),(280,1053937981793255469),(281,56221544649710708374732844),(282,609136625364710828609026965549),(283,454892702442692633),(284,9445859000898815385726),(287,1153052360450842782),(288,1108016365385072742),(289,2535558722513327818559954220007428),(290,14362550358),(291,1139539361470611484),(292,959369537114906668),(293,1058450378587562028),(294,16980418753),(295,1153060609606721580),(296,792727003912568876),(297,77380034168492422027870305),(298,1062946280492335148),(299,7084364964907463475228),(300,1062946280089681964),(301,102266662002740),(302,105565397712948),(303,76467251603519573124653077),(305,14228660308),(306,139104060399809),(307,110514207400032),(308,968391031363149926),(310,122609975935072),(311,1153060608197328998),(313,1139541012483833908),(315,77380587633854579246202904),(325,1153052360450637926),(326,12953460894),(328,13423403111),(330,1450028),(331,12953460780),(333,32947139744651717296799788),(347,37480722275692617059024940),(359,8818606645949653876780),(363,1126004372997955628),(370,4612068860683155251206),(377,104466155389082),(380,1153051260469248096),(389,139103590326435),(391,968391031363510374),(392,311998672410739905349424455696),(393,37781367071890411840651268),(395,986394433816969375),(400,140754468831358),(407,1139539913710674121),(408,15369789542),(409,77379812726489948396003504),(414,810731501515186228),(420,89070240825411),(425,108312768168068),(426,109412279795844),(428,124805442584708),(434,139105000063029),(436,11953940565911115702276),(440,1026930678283706420),(445,1026937276964839556),(448,118210990497894),(449,14362935495),(451,729663412841750553),(461,905332389907382430),(467,1783450743219552262),(472,1765436344710070278),(476,9224480051020600803506),(478,112710814679172),(481,463922444504809545),(482,1153051260468592684),(484,129203489095812),(490,250083837167232510801697964038),(491,490949539156009030),(493,2109625644049242632909679321350148),(496,1837526928123854914),(497,1769972933713297474),(502,262470491963644309505084358662),(505,1031441426146336871),(506,1062975420436652134),(508,1031441426146566246),(509,129205166456876),(518,14027399264),(520,14026940512),(525,59380406591561),(526,7896071211305891586112),(527,963886878691082305),(528,124804368728166),(530,5071211539049734932918414081597588),(532,1044961022799421484),(534,8707908163813706997780),(537,128657491853511),(539,47834460299289),(547,311992325771710000214114377734),(551,6308945927),(552,2576128490155725788161253572739078),(553,125907236061286),(555,8191327264457341788313),(557,262470491963644302907209203716),(564,119311441272928),(566,119311307448416),(567,119311307055200),(569,119310501748832),(570,977398781111894113),(573,619044376439751685192142848162),(574,12080848948),(580,21763063050494030152540164),(581,32039854998554296940249104),(585,14698586208),(591,14295867488),(595,138550948839549),(596,15906676780),(603,130307497607292),(606,8389042212),(608,9445795942801208647712),(610,1139541012483932287),(612,139098422247448),(615,125908377215020),(616,9445804950009323208909),(622,1004422578033639521),(629,14967054432),(630,14966988896),(631,454910296507981849),(632,14966595680),(633,122609573568608),(640,135805726679142),(644,15235047526),(645,1053962173263577153),(647,982961267451935292378220634118),(649,1058473471150161964),(658,15772082278),(660,9224389965831564861542),(661,139104730939416),(665,9076870068534930620518),(666,968391031363125350),(668,9076870068534930358374),(669,1071984267951915110),(670,15638012006),(671,1130522268021588116),(678,16577388646),(679,139103589679148),(680,1908838),(681,16577650790),(688,138548733771840),(689,9445872505653202387046),(690,255046177048780294421918097414),(691,32039854998554296940249137),(693,139105066483736),(703,8560320698775345209508),(708,12886155328),(712,15906725932),(720,16980484140),(721,15906480172),(725,2535605766651786799972926737137668),(726,9298226494919463764013),(729,17248559200),(730,1648386740300103726),(735,16040452198),(737,1153052362061512862),(760,1112518865903722660),(761,1112507869512106132),(773,1031441426146426982),(774,15369535532),(781,99516742271020),(782,131403116462125),(792,1067472972682002476),(809,9445732883614561083488),(819,106111261384757),(822,9297969730908307488813),(825,563006585048506404),(826,9445804952206466089004),(829,14647012050793696116740),(833,671053938610618380),(834,986407080079990886),(836,117112149655684),(837,3252489),(838,65893984305373307787018284),(842,1153027620230922284),(844,122609909088353),(845,941360630995689542),(847,3252501),(851,139104127639596),(852,3252519),(853,74356870965626973914816608),(856,128654337433645),(863,130306758639660),(866,68725181227033),(869,3350833),(871,959369537115160723),(872,89070240825351),(873,563007134804385837),(874,3252549),(879,1139536614101950566),(880,15368765484),(881,8560320691627646812204),(884,99517748903980),(886,125356808839213),(887,1153052362329079852),(888,729666712316706881),(890,102815276777516),(893,55531042054180),(894,100067638255641),(900,8707894651364685422636),(903,100065759371329),(904,963859390498111574),(908,116561118937240),(909,8389484645),(910,619044377214654560521313239220),(912,864780198695960640),(915,129757741351014),(916,810737003167514676),(926,12214337564),(936,9076829499850306502758),(944,1053962173800874068),(947,140754468798693),(961,986391133604241540),(969,8191322758109136601190),(977,463924643527991334),(979,138548666687512),(982,1031423828994007142),(994,8389435437),(1011,563006585048571949),(1019,1062975420436734116),(1020,1139515171880214682),(1021,1139539362880946240),(1030,135802438246554),(1045,7933059316282608001171),(1046,120409074065540),(1072,1139539362880618520),(1078,1139541012483932224),(1082,1053962173263970376),(1086,125907370434662),(1091,1108016365787439206),(1102,124258102992998),(1109,1024059),(1110,8389492795),(1117,16980598910),(1118,3959857188),(1120,53330676531229),(1122,53330676531225),(1125,120409275457714),(1127,55528894382125),(1129,11073396786),(1130,1941629),(1132,5839167508),(1134,13423026248),(1138,35737349365785),(1139,69825498636320),(1140,77378373718300618474578066),(1143,53332622712861),(1147,1139541010738053148),(1148,1153052362061512897),(1153,56631627382820),(1155,10268180532),(1157,11878793260),(1160,139103590187110),(1164,125909316288644),(1167,69827377799213),(1177,563003284097572889),(1180,1053968221517553861),(1181,486444290798067748),(1182,130307497607301),(1183,12953501748),(1185,17181941995),(1186,29139474128901),(1189,8389492827),(1195,1024051),(1201,46733808017433),(1206,8523849836),(1213,8449581680390569140357),(1215,129208187396292),(1220,1044961022799683717),(1225,59380540940324),(1226,46732801245209),(1227,8389492835),(1228,563009334029361188),(1233,46733204037661),(1234,13221142548),(1239,454910296507981853),(1240,463922444504834121),(1242,5839167556),(1243,35738288889881),(1246,53330676416541),(1247,1053962173263904832),(1248,55529297059885),(1251,463926292795432998),(1253,46732801245204),(1259,436895895246839833),(1260,29140413816857),(1261,102816485245076),(1262,5704687645),(1269,1053962173263806516),(1271,8389042196),(1275,1040509),(1280,8255086660),(1282,68726255165485),(1283,2576128492272046993798200480104454),(1287,15772459172),(1292,1108005919353659590),(1293,128657491853494),(1295,9076798002144061104275),(1309,141304223744064),(1311,35738087579673),(1313,1062977069368344687),(1317,53330676416537),(1320,1139541009933041716),(1322,1135035763589218428),(1325,696387),(1333,486445941139349572),(1335,1022435876964696212),(1352,4058752127208505663558),(1357,3837386685927331012616),(1358,53332622417945),(1360,563009334029361220),(1364,13958232726010703620644103808673267718),(1365,1024091),(1369,8389484589),(1384,3557007379),(1387,12483502138),(1389,619044377030187124733630783666),(1390,7084364974254185283648),(1393,468430992672432175),(1399,53331213426705),(1405,3837377684774920298501),(1411,486445391383273517),(1413,8707894644217054699668),(1415,1053967671761666148),(1417,8389435469),(1418,16912924799),(1427,1044931881579372553),(1428,1153052362061488304),(1432,46734747541529),(1433,1053962173263577112),(1434,139103926132918),(1435,140754468946125),(1436,29139474292761),(1440,15905841277),(1441,57181517660167),(1442,68726255427657),(1446,12818325536),(1455,79792941346134117385961476),(1461,572010483352559645),(1463,69825498456095),(1468,117656267792451),(1471,3837386685926861209608),(1473,47833453600787),(1475,14026547232),(1483,837769594772398143),(1493,12147949592),(1494,10200973336),(1501,59380608049219),(1507,100615514914840),(1511,3556933651),(1512,125357748199527),(1517,896319142197739652),(1520,125356607307800),(1522,15302074468),(1530,1253443),(1535,1253428),(1536,16912687228),(1538,140754468774089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6aa058c89d1435 0x14ac168820b814e 0x2cd4337804905be 0x4400d86d10692) (w 0x12642f786230032 0x4b210dc2170956 0x2182096c5350312 0x2cd416f85290416)) (q (w 0x1a2421086d10692 0x163c00c80110036 0x12ac10b821b0c82 0x626024866f0932) (w 0x10841aa83bd0161 0x167c07340b18792 0x42105c40701cf 0x14f4337856301ce))) (q (q (w 0x101c4a1801081cf 0x17c33780b101ce 0x250c105801a8163 0x62073c05f0cde) (w 0x17c33789430416 0xe6a058c0e70162 0x23a4006811f06f6 0xb7c23a8793001b)) (q (w 0x17342e5803305aa 0x14f4024853b0b7e 0xefc0c4805f180a 0x189424084830c82) (w 0x32073c0b10cde 0xa741df8a1908d6 0x24c16f8128801b 0x24c0bd80a08127)))) (q (q (q (w 0x14aa006c29d001a 0xea41fe84e90332 0x12416f821508ea 0x834006845f0426) (w 0x17c602853d05aa 0x19bc24084830312 0x58a006c0e70162 0x268c3db40938a12)) (q (w 0xb6c073c7e30faa 0x11d4019840f029e 0x301429e804905be 0x154c2fa818900be) (w 0x3424382130a9a 0x36058866f0c4a 0xc5a019c2650161 0x47e1e5809d0462))) (q (q (w 0x4a6358861d0a71 0x232c0a78343038d 0x19bc2fa8501090e 0x19401541638c4a) (w 0xa740a782fb012a 0xf2c337853d090e 0xd1401a40658c4a 0x121c05082f3081e)) (q (w 0xaec030811f0252 0x1942ff8099105a 0x58c14e82df08ea 0x19bc602853d0092) (w 0xe0405883cb0312 0xcc2d0805f001a 0xb6c0738212801b 0x3416a80b10312))))) (q (q (q (q (w 0x167c20585da801b 0x6421082408067 0xcc0e580110866 0x73414681c50142) (w 0x6340ac88bb0406 0x81c240866f001a 0x340c681591176 0x10cc299400d8cde)) (q (w 0x17dc0a881410067 0x68c102403582b2 0x4d4103405f826a 0x5440a08b0e80c3) (w 0x25628589be80cb 0x18204cc19f03f9 0x5640194061829a 0xce0a6803501c2))) (q (q (w 0x80c276818b0b85 0x2c62a88159040e 0x157420685b311f1 0x7340e280a081cf) (w 0x124c46a8126823f 0x15b41f38049012a 0x39c094c2db05ba 0x3c4ee887e82c7)) (q (w 0x2640d6417b8926 0x89204cc5b309e2 0x5340584189826a 0x9b409b817c8397) (w 0x9ac0f085b482fb 0x271c06989930376 0xa4427c817d1112 0x15e402488570162)))) (q (q (q (w 0x16c1e141bb829a 0x7861be835d00b7 0x15bc2b688d50375 0x1241f385ad0abe) (w 0x6ec31e88968377 0x2c20ddc0490af2 0x185c28a81e1031a 0x18442f085e30c2a)) (q (w 0xd2438885490c76 0x6c00c887502fa 0x1afc58784330022 0xf9c2bc81bb0b22) (w 0x81a0ddc493029a 0x21fa0f0c26d026e 0x82e42b88970836 0x265a106c5791541))) (q (q (w 0x17c3f142158af2 0x76c3188481090a 0x70c04282150a2e 0x5342bc820d06be) (w 0x1242bc81bb0416 0x5440a08874841b 0x3c0ef8242842b 0x21d43e0899308f2)) (q (w 0xf9c2b68129031a 0x208c02485790416 0x86e0dd820d0e56 0x21d424080610fb9) (w 0x8341f382150436 0x81c2fa82cc843f 0x252c22d4225829a 0x89425f844b0182)))))) (q (q (q (q (q (w 0x1cac41181d103aa 0x5340f08851082e 0x26641b1802d01a2 0x26d446c85790416) (w 0x86c0f08851109e 0x157c106814d042a 0x6ec1f3821f0b22 0xb943e0402d8092)) (q (w 0x213c10f8591005a 0x82c10688230e56 0xb602485790376 0x2f440c680350161) (w 0x5341f3802d0a82 0x12fc03087e8805b 0x78444281cb1362 0x6ec43d8855029a))) (q (q (w 0x1961f3802d00ca 0x2c3c3e689dd001d 0x21ec032856d0252 0xb61f381bb005a) (w 0x235425b817b0fa1 0x19601680490252 0x1214030863d0fd9 0x1942bc80490902)) (q (w 0x12446a8a5480c3 0xb42c683e700c2 0x2540d18122805b 0x117c23481fd030e) (w 0x10cc136813708aa 0x47c04a40618032 0x13ac23980b303fa 0x17741a983a1074a)))) (q (q (q (w 0x24f4219801b0032 0x5341f3858d0aae 0x252032c02d081a 0x17741d0829708e6) (w 0x441a98433081a 0x16b42ae801b0032 0x194016814d07ce 0x71404c40198092)) (q (w 0x1574016401b835a 0x26631e812680cb 0x7f405b801d08da 0x10340a6823f03f2) (w 0x15e402782670092 0xb4206814d0bba 0x2c62b7814d0162 0xa3408f81f903f9))) (q (q (w 0x1942ee80b10542 0xb4206814d0032 0x196073802c8033 0x107a058c1970159) (w 0x1f22059c04f04ce 0x2cc40b80b902c6 0x2ce024888910ee 0x11cc00e813d0745)) (q (w 0x26d41ad8099081a 0x13c0598065010a 0x1204242849301c2 0x5342bc80490032) (w 0x5040304019805a 0x640f085f902a2 0x2e200cc14d07ce 0x11b423987610a16))))) (q (q (q (q (w 0x12452a833313d6 0xb4206814d07ce 0x4a42e6856d0b8e 0x10dc3ab401d8032) (w 0x2cc2027c0b90f92 0x22243e88773082e 0x17c06787e3009e 0x4a4206806d0036)) (q (w 0x3c24984850092 0xb400e848101b6 0x3e0a68019033e 0x36c00788d50179) (w 0x67c00e84810926 0x1240a6802d0032 0x4340108066801f 0x6e5a0800e8033))) (q (q (w 0x56c0ae80c30cf5 0xc24141823b074e 0xd040ea81dd060e 0xe200ec9930676) (w 0x1614012402d887e 0x402012c9031326 0x1a14096403985ae 0xac40f2404f88c6)) (q (w 0x13c47387e480bf 0xb74075404f8342 0x27c1698335009e 0x7d4166404f8092) (w 0x1961578107028e 0x7441d8808f1325 0xabc04b82cd0506 0xb5c035848880cf)))) (q (q (q (w 0x344080813902aa 0xd04032819100ce 0x32c313813f0342 0xc1c5cb87f90fb2) (w 0xb045b7811705fe 0x150c27c8b430712 0x13c024809f0fd2 0x25a027c2d302ca)) (q (w 0xd7422840398072 0x23c2a481690a36 0x19e18483070762 0x74411d86830599) (w 0xa0c024819100ce 0x65c09f80390682 0x32c31382af0ff2 0x2e5c3f487170fb2))) (q (q (w 0x27c16082d30fba 0x13e17f804f02ca 0xb4c5cb80650ff1 0xbfc0b2809f009e) (w 0x1964608048809f 0x27a027c165009e 0x13e0b2804f042e 0x1f5438b87d902a5)) (q (w 0x19e02782d90f6e 0x23040d4830707a9 0xd045bc844f16de 0x9140ce8443098e) (w 0x15940a1406b842e 0x1c5c035842f04d2 0xb6404f87b705b2 0x19e027806717ca))))))) (q (q (q (q (q (q (w 0xf40d088e70f91 0x2bc2c2845080d7 0x26f4460801d0abe 0x13a4096804d0322) (w 0xcd42558499042e 0xf44078401d8342 0xadc28a8091011f 0x6442a184f90abe)) (q (w 0x1264274812d009a 0xcd4035801d0956 0x1ef40d08389085e 0xf43e6803d0e26) (w 0x27c0278067021a 0x12ac026401d8092 0x190424c862300cf 0x1ac24c84c480d7))) (q (q (w 0x24619a809f00de 0x1edc24c852500cd 0x1f040248335008a 0x13e4571833e80cf) (w 0x157c1fd8a0708a2 0x1394274804d07fe 0xcd4255849902ea 0x2dac3dc404d8092)) (q (w 0x6740c88067009a 0x12438987bd042e 0x2441b887cd0f82 0x76027809f003a) (w 0x743e8803d0175 0xb5440f401d809e 0x19e11082f4809b 0x2460c6816d0405)))) (q (q (q (w 0x26629981e10705 0x2ce40b803d0f91 0x1f4205bc18d0405 0x1eda05ec03d04b6) (w 0x2f601e80bd056a 0xcd409582b505c1 0xc1403b81aa8183 0x21402481a10676)) (q (w 0x1ee405e83350042 0x25205ec03d0182 0x80411640c18326 0x80a065c5ff06ee) (w 0x17d4117861d04ea 0x33e15882af0bf6 0x8404281a10161 0x129c3f640b1866a))) (q (q (w 0x39e05e82ad055e 0x4435380770c81 0x18cc2558499009e 0x8404285fb01ce) (w 0xac415986f1066a 0x1fb2073c12b017a 0x5bc0ff84931266 0x17fc0738377007e)) (q (w 0xac415986f1055a 0x8404280bd0256 0x32c378403f866a 0x8404282b10566) (w 0x32e05e812b066a 0x18fc2b68b4d0405 0x33a073c5fb0bea 0x39c0c9857700ee))))) (q (q (q (q (w 0x12ac24c804f0022 0x1bc42fd85ff0c66 0x2f409582b10566 0x2c419a8021010a) (w 0x1fb2008c0cb007e 0xfc06580110dda 0x4605e82af055a 0x1f4201cc1310071)) (q (w 0x1dcc01e803f82ca 0x11a40fc8456809f 0x47c01a80908163 0x80a05ec159031a) (w 0x1eda065c1a3026a 0xb543db40cf8346 0x3c629287d681cf 0x3c4086c9f70039))) (q (q (w 0x45e0a282f681e3 0x19a08fc0770115 0x45a033c13103a6 0x28208bc131039e) (w 0x104405e41238366 0x4a60c685dd1652 0x4b60a781450141 0x6000800501dd)) (q (w 0x7f410181370309 0xabc03340058262 0xd1c27985da81df 0x4fe16a87e8827b) (w 0x206a00bc2bb002d 0xf45f0413f827e 0x4fc3f482190f9a 0x5160c0824a827f)))) (q (q (q (w 0x1544094c1f10251 0x474074414f853a 0x36e0fc80da81d3 0x122a08ec01b0789) (w 0x2ca405e415387a6 0x5560b6853d038e 0xffc189812f0c79 0x27bc274861501ca)) (q (w 0x4be0ce8ad10c72 0x58e09881d30471 0x2820b4c15101c1 0x1ca2077c0ef022e) (w 0x51e0988017028e 0x62200bc131002d 0x13243b941758262 0x36e04e80da82f7))) (q (q (w 0x6160a0819303c1 0x127c0c284930129 0x18408d81b8830f 0x17e40a884590d7e) (w 0x11a4136813703c2 0x127c0c14061830a 0x5440a0850a8237 0x15ec55583ec8307)) (q (w 0x2c4c19d86370606 0x35c5e741858c32 0x77c555871b08b6 0x35e58984bd03ae) (w 0x95c45580170fe1 0x646319806c8313 0x642077c2af01dd 0x6343774191811a)))))) (q (q (q (q (q (w 0x6e606e84388353 0x1eec06b80ad0321 0x23409f871f1016 0x36c11f419180c6) (w 0x1f9422387dc81b7 0x18f42bc83c50352 0x19c05041bb8e2e 0x6c0d44067822e)) (q (w 0x1afa08bc1bb0a86 0x8a40ca86ef02d2 0xbe20b4c8570a92 0x5a4007c295001e) (w 0x21416c81171112 0x5a63878084822f 0x1c1c3af821d0ead 0x5ec0b482d30042))) (q (q (w 0x214010811702d3 0x6c17c4117829a 0x6560db86528037 0xa5400d8b450fb9) (w 0x6e0a682d9010a 0x63405082910161 0x3c0308195033e 0x6c0a6846904da)) (q (w 0x5a409f8191022e 0x3e0c880850042 0xb9200dc18d0515 0x36a030c72b1046) (w 0x63403080b1881a 0x1edc0ed8b071276 0xb6416e814d0b06 0x3c0428c01027e)))) (q (q (q (w 0x3ec041875680c3 0x184042800f0042 0x1ba2007c0490322 0x16441e24061820e) (w 0xf6c41140838236 0xd3400180070696 0x150c27c8b4301ae 0x83c0708a1a81b7)) (q (w 0x4541ef8591006a 0x6a40c685510036 0x53414a838301b6 0x31c38b80d68037) (w 0x2b408e801b01d2 0x3004007813f029a 0x237200dc2dd08fa 0x19cc2a4818d0162))) (q (q (w 0x30040a681db0da6 0x4fc16e847d0036 0x1d7c06b80ac8037 0x1dcc3ac8bc70e0e) (w 0x6e09f800f0036 0x2c6114817504b5 0x4fa056c0ad001d 0x2c43e040c78f8a)) (q (w 0x5340c380830f92 0x2c601e812b0f6e 0x14c0578a9b0351 0x152445681850af2) (w 0x1f643f287dd0faa 0xd044db82610082 0x2d3401c4041832e 0x20c16981970082))))) (q (q (q (q (w 0x4ac058814d030e 0x3c09f81910f8a 0xf401f80ad0036 0x3e02481910036) (w 0x6e16f81a30eb1 0x10600781a30361 0x104067802713b1 0x68c0de82db0036)) (q (w 0x7c434a401b801e 0x168c50d4027801e 0x7f409e80430b22 0x7c401381ad033e) (w 0xb6c0d3800f053a 0x4fc007814f0036 0xb543f6800f05aa 0xbda007c049001e))) (q (q (w 0x144425e401b8292 0x23c55040278c7a 0x1064a584e90e36 0x14e07b8105070d) (w 0x22ec51d88f70c81 0x6e0c0801a8107 0x362047c1770ead 0x56405b40ad826a)) (q (w 0x190424c886c8163 0x13a40bc810a816f 0x29ac032836311de 0x26f4140828302ae) (w 0x1c7c10e40cf833a 0xb743dd881f1016 0x1c7c03d87f081b3 0x19a06dc81f1016)))) (q (q (q (w 0x9542bb80750bfe 0x26fc34685910326 0x242c098821103fe 0x1d7406c808501b6) (w 0x1c7c06b40d98f76 0x207c3dd80d91016 0xb3206cc75d05ba 0x1e402fc05f15ba)) (q (w 0x18f40c4857904b2 0x242c05c87bb03de 0x6644eb40e1810a 0x3c04280e101d3) (w 0x6c10889be81c3 0x4c41708145056a 0x36c3dd81130256 0x36e06c881f0f76))) (q (q (w 0x2c04a81bf0d31 0x67c11182750b46 0x8cc1288259013a 0x186c02f85f500f2) (w 0x41c0308121012e 0xe3c087400b83de 0x102044c0890802 0x15e404489990046)) (q (w 0x34437a81e90272 0x92436789db0e42 0x2a74092871b0fe2 0x202c00581991156) (w 0x7bc485842f0256 0x4c4157847a8017 0x63444388ab0fe2 0x2c2a0854302b2)))))))) (q (q (q (q (q (q (q (w 0x36407080db03de 0x2e007813f103e 0x26f42748aab0acd 0x3ba011ca5b033a) (w 0xb743ad825900ea 0xa544558b450046 0x15e42bd858103de 0x8e04280810c7a)) (q (w 0x1d403c807100cd 0x2b5c020c01704b2 0xa5434f80ed017e 0x1c45fa81b480e3) (w 0x17841628afb03a2 0x22ac4f7863912ae 0x1d403340718af2 0x10bc038847c80eb))) (q (q (w 0x5e403440718c7a 0x2bbc555826100d3 0x6744de88c109ca 0x22416e80708113) (w 0x1c631e857b0b02 0x63c0e880bf0081 0x22ac0da80310eb6 0x15ec2c080890af2)) (q (w 0x1c45d687070ebe 0x1d2018c2950c7a 0x2b5c0208259057a 0x22ac4ab82c503a2) (w 0x15e416e847d052a 0x1fc14240718c7a 0x2fd41f080d70d96 0xd0446082611556)))) (q (q (q (w 0x15ec0388bff033a 0x1d6a038c63d0b02 0x143c05f86190082 0x75c55581b508b6) (w 0x15e405281d103be 0x1c1c3af85810af6 0x2eb2020c42f175a 0x1d7c383804101ae)) (q (w 0xa54018863d00e2 0x9c23e40238046 0x9c3ab403185ba 0x4fc01180311756) (w 0x8e05d800b001e 0x149410881ff0a15 0x24cc01080850256 0x51c1ba8028804f))) (q (q (w 0x14c0a282f713d6 0x5c03381810036 0x5e008803d0262 0x2a408880010271) (w 0x2c4c1f183ed0dee 0x28fc571869f0d52 0xcec38d8aab036a 0x150c00b87b91496)) (q (w 0x1ef43db802709f2 0x4fc49980610e26 0x3c0d08011007a 0x2c0118021010a) (w 0x2c011803d007e 0x28ec2d083208003 0x93c02c400b8002 0x22ec005811f00ee))))) (q (q (q (q (w 0x207a000c00f0002 0x409f800b8f8a 0x11f45028c00802f 0x4fc00082dd0037) (w 0x9e37e87588047 0x108c231830f0881 0xc616987dc8053 0x13a01fc2d30e31)) (q (w 0x4fc00b80230f8a 0x85c02c40178002 0x8e16e8017001e 0x1dc0ed88bb0029) (w 0x2840e98208802b 0x2c401582070316 0x203c00a8159031a 0x1dc0ed88bb0df6))) (q (q (w 0x401187bb002e 0x5c10b8085027e 0x163c04a401585ba 0x1dc59b86410426) (w 0x5600a80171176 0x2c42a18b430ac9 0x19446782ff0bd2 0x423e80771176)) (q (w 0x164217813f002a 0x2b40134017801e 0x1dc00b81ab007a 0x1f4200bc00f00b2) (w 0x6c3e28773007a 0x5e000813f002e 0x177c2a18579019d 0xbfc13f83fd0162)))) (q (q (q (w 0x1c1c19d834109d2 0x1dc45d819d0042 0x5cc06180568037 0x56c0ae8b431776) (w 0x264c0ea81dd0476 0x150c27c819d0676 0x1372010c19d0682 0x4040c580290932)) (q (w 0x6340588887040e 0x1dc45d855d02b2 0x175c25580c08047 0xd042bc827f0932) (w 0x6c04280230042 0x15740ce807705ba 0x8e16e80168037 0x592014c63d02c9))) (q (q (w 0x400d80290b06 0x3c09f8017002a 0x2c417f80648037 0x10603b88bb002a) (w 0x8f401286d50335 0x1d8c1a0833b085e 0x114010872b035e 0x54000819d0082)) (q (w 0x8c00d800f027e 0x215c49987628043 0x9fc5c385d8804b 0x6340148579137a) (w 0x8401280450aa2 0x40ce813f0046 0x6c0078017002a 0x29200dc589002f)))))) (q (q (q (q (q (w 0x862a181db132a 0x1c7c010808d0f75 0x41c4801b0eba 0x21200dc017027e) (w 0x7043eb4021816e 0xac103818b0142 0x56445d80770162 0x400d800b031a)) (q (w 0xd4a005c13f002e 0x55c09f401b8562 0x203c38f80150002 0x1dc01080170016) (w 0x1f1440f80171176 0x600b813f0002 0x5fc091400b85be 0x6f40b18347040a))) (q (q (w 0x1cf200ac16d0262 0x29200bc335015a 0x26541658b4304be 0x13e419a81db002e) (w 0x84c13940178a86 0x64c4f540218c82 0x22ec33780208047 0x2b43ac4017802e)) (q (w 0x12640114021846e 0x843db40238bae 0x2c09f8001002e 0x187200bc00105aa) (w 0xbd4002812d0456 0xd1c2fa880d0366 0x5b40de8131002a 0x27044038237053a)))) (q (q (q (w 0x1f42002c7e70ee6 0x5c00280218f8a 0x2c000800f027e 0x2002c00105b6) (w 0x34000400f85b6 0xa745944017800a 0x5543ee4025806a 0x24406581cd051a)) (q (w 0xa60c6816d02b2 0x5b42a08549004a 0x1b4c09d4025831a 0x4fc0028001004a) (w 0x5c0104005802e 0x160078005027e 0x445d866f00a1 0x4ec0004017800a))) (q (q (w 0x6cc0334017802e 0x5b400a86950bea 0xa5c03d875b037a 0x2c3ab875f0e0e) (w 0x5c0008005027e 0x1d7c38380d6800b 0x409f82df0eae 0x6c2002c017000a)) (q (w 0x56000800b85aa 0x5c00a81130009 0x140738000800b 0x742c44001801e) (w 0x1582002c2df0002 0x1ac042400f8092 0x264c0378579132a 0x4fc00e881f01d6))))) (q (q (q (q (w 0xb5439e40158002 0x740ed8015002f 0x5609f80050002 0x7440f80f1048d) (w 0x400e80170002 0x5ac3b44015802a 0x5448f813e8043 0x39c3dd40158002)) (q (w 0x54012c001003a 0x160c4b68000802b 0x3aa00ac13f002a 0xae405871f014e) (w 0x1d2c42180a70ee5 0x8dc45e80208083 0xac020800d0a86 0x4fc0ed89dd000a))) (q (q (w 0x16000801d002a 0x14010c9f70001 0x409f891f004a 0x400e800e800b) (w 0x4fc000891f000a 0x5ec11b813e801f 0x247c0078015000a 0x19b2007c13f0002)) (q (w 0x4fc002800f0092 0x7404640058002 0x1416d80050002 0x7441674005818e) (w 0x4c295400f848e 0x1622009c0050ee6 0x3c4e5401585be 0x1bc07180e90cea)))) (q (q (q (w 0x207c40780eb0b42 0x3e002890b0002 0x3c00980e9002d 0x3e000809f002a) (w 0x4fc4d780170b11 0x4fc27780ea8027 0x26bc00980170002 0x409f809f001e)) (q (w 0x1e40b3805e801f 0x16840f7825901d2 0x440f87bb01d6 0x39a009c0051216) (w 0x56002866f0116 0x5400bc2db0fa1 0x27c00789070026 0x98c042400f8002))) (q (q (w 0x84007c00f0027 0x18c024813a802b 0x1c82012c001003a 0x8401240418202) (w 0x11602487d0804b 0x13e0fd81030599 0x5621780150049 0x14610881ff1665)) (q (w 0x207a029c03d0fad 0x2c0108001003a 0x540058085042e 0x8400b881e803b) (w 0x5c33781aa802f 0x540e187d705b6 0x5c12e82d5002f 0x7408987ec802f))))))) (q (q (q (q (q (q (w 0x22010c0010f4e 0x84002801d0286 0x1bc13b4009802e 0x1401080090ad6) (w 0xb540154005802e 0x740128001000a 0x44c0074005802e 0x143b48025003a)) (q (w 0xb7c002c015002e 0x242c480048013 0x140868000800b 0x2002c50d0003) (w 0x7dc07340098dc2 0x44b685790e4e 0x17741fe8124801f 0x5b405e82a10252))) (q (q (w 0x52c0d8800f031a 0x3e000833102c2 0x7dc02f80110599 0x419881611312) (w 0x5e3d68000802b 0xcc40b0818d0a65 0x5200ec00102b2 0x7dc2918373005a)) (q (w 0x41fc833102c2 0x57a007c00f0f6e 0x182c1c183730306 0x5840fb801d0a46) (w 0x1fb200ac0010662 0xacc00d400f801e 0x26240fb80150a46 0x1d74000833102c2)))) (q (q (q (w 0x1edc49f82dd01d6 0x6340f6400f801e 0x1f444fb80158002 0x156c000401b801e) (w 0x861b78000803b 0x2012c1f70001 0x1564000402b8b32 0x15e2548000805b)) (q (w 0x202fc4290001 0x141400040618a06 0x196293800080c7 0x2033c5210001) (w 0xddc000406b8a3e 0x1d628e800080e3 0x203cc00506d1 0x148c000407b83ce))) (q (q (w 0x2264c4800080ff 0xa6a045c00514a1 0x1d9c0004091800a 0x2760f58000812f) (w 0x204fc7510001 0x12dc00040a18be2 0x29e49c8000814b 0x2054c7f70001)) (q (w 0x2c2c00040ad92f6 0x1f603e80008163 0x205dc4cf0001 0x144c00040bd8c1a) (w 0x3060d28000817f 0x2061cadb0001 0x1c9c000407380e6 0x32e1988000818f))))) (q (q (q (q (w 0x2067c87d0001 0xc2c00040d79222 0x36e4bf800081b3 0x2070c3f30001) (w 0x33400040e7885a 0x26e04d8000819b 0x2074c57f0001 0x93400040ed83da)) (q (w 0x3c6268800081df 0x201dc03b0001 0x114c00040f787ea 0x406212800081f7) (w 0x2082c6e30001 0x1c2400040df81be 0x28e05180008217 0x2086c54f0001))) (q (q (w 0x7cc000410f865e 0x4560b780008223 0x208bc1330001 0x11c0004037806e) (w 0x3160628000808f 0x2055c0ab0001 0x283c00040b5816a 0x47636f80008237)) (q (w 0x2043c0870001 0x14097411f8296 0x48648c8000800b 0x102000c26f0001) (w 0x6a020c10901f2 0x31a007c00f05a6 0x1d6200dc96d0af2 0x6c0e881b11672)))) (q (q (q (w 0x3e616f87ed001e 0x3c07c805301d5 0x1d6400f800880a7 0x1f64319800f0e2e) (w 0xd4c21f861a81f3 0x35c02941098156 0x1f7412f82ca81af 0x940e887b7004e)) (q (w 0x9c00680ea804f 0x14c08680d7023a 0x2940a88028804f 0x3dc3b9803d103e) (w 0x6fc1c140298712 0x94c1038533014a 0x6342a880df006a 0xa40ac80cb02da))) (q (q (w 0x3c01e881f004e 0x207c0a780f90ee6 0x3e43b9800f007a 0x42408a4029804e) (w 0x2029c5a10216 0x9c014811d00ee 0xa616a80ea804f 0x1ac1c180c9014d)) (q (w 0x2d042a680cb01ee 0x33c062809f0ae6 0x83c07685510036 0x9c01e804d0a9a) (w 0x6e0138029001e 0x9c00d803b0189 0x6c00a80268037 0x2c54013c2d90037)))))) (q (q (q (q (q (w 0xe0c5ed815e8053 0x6c0238089110e 0x6342a880cb0a66 0x15da026c13102b2) (w 0x6fc074871d00ea 0xafc0798a1f0882 0x108c0af8093046a 0x14e401a838308ca)) (q (w 0x6342a8811f0a66 0x11c0ac801b0196 0x6c00782c1009a 0x2601380090052) (w 0x6c023806f0001 0x6c16e80090f6e 0x4440634001804e 0xb9400f87688013))) (q (q (w 0x6e4b687d0801f 0x1edc38b800f0fd9 0x3e00080090fb2 0x10e40e8835b01f5) (w 0x21fc3b980e3132a 0x3c2bc801b12da 0x1fb2007c2df0002 0x22007c00f002e)) (q (w 0x184c17286350af2 0x207c405871f0f76 0x5c00080850102 0x24025881e8013) (w 0x25a004c001001e 0x1f5a007c55100de 0x32c04e401780b2 0x1fb433387b68037)))) (q (q (q (w 0xb6c00680010fc6 0x15e45008634801b 0x9e03f806706b6 0x5e0068001002d) (w 0x2140658027024d 0x154401282dd0002 0x5a006c017001a 0x1eea006c00d0036)) (q (w 0x53404c4017867a 0x6e0ac80cb031a 0x6340a680f10069 0xca00dc01b0196) (w 0x6c20680c10136 0x32c0c68551029a 0xacc07a86e88037 0x34004801a8053))) (q (q (w 0xb54004c00d0092 0x400c806d001b 0x6c00a80088037 0x2200ac00905b2) (w 0x3c00ac01505a6 0x3400a81710f76 0xb4c00482d90002 0x1841dc40018012)) (q (w 0xd62004c5f70bfe 0xa42ff8063009e 0x3d40818120801b 0x402007c2cd004e) (w 0x2c406d853f0be6 0x74010847101fa 0x1d6408987b6802b 0x2e09d800b05aa))))) (q (q (q (q (w 0x11c4010801d006d 0x2ac05a81208037 0x19a014c5a100a6 0x2a019c06303c6) (w 0x29c032400b85be 0x2e077800a806b 0x1fb201bc07b01d1 0x2a4400040478092)) (q (w 0x2e16d800a8097 0x2c3e0803d101d 0x13e00582e0809b 0x2c3e8803d103d) (w 0x1eec03780b680a7 0x1ae00580638076 0x1b601d802b06c9 0x7c3dd407580a6))) (q (q (w 0x7e005880b0e3e 0x2cc5bf8b270f45 0x19c1a984f70d56 0xa54019835b00e2) (w 0x15c05e80a30222 0x21c02685470522 0x1360058001005a 0x3ac4fb806300a5)) (q (w 0x12ac00440638016 0x183c21186030932 0x2c07580110076 0x2447380b28013) (w 0x12403181a1009e 0x2c07589f700a6 0x5c05c80748013 0x3ac00480850032)))) (q (q (q (w 0x2c04640098016 0x9416640178012 0x24cc0088107009f 0x2c0758009002e) (w 0x2c06687fa80c7 0x2c0318009103e 0x10602082cc80eb 0x44012816501b2)) (q (w 0x3ac03180750016 0x102031c00b0012 0x444b6857900fa 0xb4012801701d6) (w 0x240b2800b0012 0x17a00bc0630092 0x64046400d801a 0x260058009002e))) (q (q (w 0x2f405f81ff014d 0x1eea00bc02d0222 0x2f4006835b12c6 0x1d7400b8085005a) (w 0x1b3c3dd400d8016 0x2c45581130fe2 0x1c8404a8499103e 0x41403880bf0066)) (q (w 0xb400680570eba 0x6600580bd0222 0xd6c00c81b90109 0x2c006875d017a) (w 0x2c046801e801b 0xec51d80b68033 0x1d740058019103e 0x660058009001a))))))))) (q (q (q (q (q (q (w 0xac123806101cd 0x1eec00f805301c6 0x17fc007401f8016 0x20c012881f004e) (w 0x3e005802d003e 0x3400789dd0f75 0x6404280090eba 0x2694032401f8016)) (q (w 0x374016801f004a 0x3c362881f0056 0x1d740068019010a 0x1dca006c00b0012) (w 0x134170400f80a6 0x1a6c03940198016 0x2ec3b1401f817a 0x1c1c3af8757000a))) (q (q (w 0x5e00b800d1266 0x30a00ec01d00c9 0x44405e80a30152 0x23c00885a10932) (w 0x72013c00d0076 0x9c007401d8042 0x6600c8017802e 0x151c3b5837d003d)) (q (w 0x21c0a68763030e 0x400c80170012 0xa0c18840178016 0x68446283410502) (w 0x6600b800d0012 0x1444ab88d30235 0x54a00cc0190eae 0x13a431e86150506)))) (q (q (q (w 0x1431c8aab0682 0x24cc3af87070eae 0x3400b8019033a 0x1410b800e800b) (w 0x1dc25580228033 0x239413f808b005a 0x7e0068009007a 0x21840c9810f04a5)) (q (w 0xb403b802b0956 0x3c00c801f0012 0x161c02d4005800a 0x18e431e85e30c2e) (w 0x1f040be87c906fa 0x1ef40438ab30522 0x400b80050012 0xb145c18aa8801f))) (q (q (w 0x1dac1be895713de 0x21c148876302fa 0x3c01e875f0e0e 0x5c217800d0012) (w 0x112007c001000a 0x14006817b007a 0x16bc25f804a8033 0x60c101820506fa)) (q (w 0x45c17f85470f92 0x5344db87c1030e 0x9fc09a802d010e 0x2401e88e50f6e) (w 0x64007800d000a 0x16aa002c00b0002 0x18e44f7863d01ca 0x1d7c383875715a2))))) (q (q (q (q (w 0x5c00c800f000a 0x140b88080800b 0x440278005801a 0x3e0028107001a) (w 0x3c008cbab0009 0x144998164802f 0xd200cc00d002e 0x33400c802b0932)) (q (w 0x660028025005a 0x23043ad82ff0071 0x5c00680091156 0x6400280290ee6) (w 0x9446a801c803f 0x7241f6401d800a 0x1854140828307fe 0x2aac1a084e91182))) (q (q (w 0x67400e87630c72 0x7c00c87070ebe 0x218200bc00d002e 0x5c3b98005019a) (w 0xc400240178032 0x178406987e48033 0x2842d785790c6e 0x254021820503fa)) (q (w 0xb406681170306 0x9fc002802505a6 0x644db82ff0682 0x21c004814d030e) (w 0x5c007800d032e 0x11a004c00b0002 0x2400b800505a6 0xfc00240098022)))) (q (q (q (w 0x4ac002c00b0012 0x2c2c480048013 0x20ac20e83d6801b 0x1fc430a87830122) (w 0x11e445586390c7a 0x19c4df87210bfe 0x41405f803300e2 0x202c02b80bd0222)) (q (w 0x3844078547005a 0x3e002800b0002 0x29c0c98141044d 0x4640ff844106a6) (w 0x4dc2118465015a 0x1400d829100ae 0x91400240118002 0x1400d88dc802f))) (q (q (w 0xff452180d28033 0xd6c033839709ee 0xb414a80bd0222 0x41be854700ae) (w 0x27dc00880170032 0x13941e980688023 0x185405782610c7a 0x18e4460834109d2)) (q (w 0x4400cc19d1556 0xdc1a94011801a 0x4640ff84410242 0x4dc2118465015a) (w 0x400280150522 0x7646e80048037 0xe645af81d91289 0xbc03c401f8012)))))) (q (q (q (q (w 0x7e36a868b003e 0x1c1a5835107b5 0xdf400f80550006 0x742a380d5002e) (w 0x10bc23e802d0036 0x240008ab3002a 0x600889f7000a 0x18f2001c47d0009)) (q (w 0x26f42f282c5047a 0x400180078c72 0x3a000c00d0022 0x1c2c440098032) (w 0x407e80090006 0x12000c00b000a 0x6000800785ba 0x85c004c0051802))) (q (q (w 0x4035881e801f 0x13041a040018016 0xc037819d005a 0x3c00080090056) (w 0x29c5374001800e 0x124c237811b01d2 0x2601680050002 0x74400184bd1801)) (q (w 0x402480050012 0x15e40e880668013 0xb1c2f286370596 0x3cc07f812101a2) (w 0x3004002802d0012 0x40248003000a 0xe0098001800e 0xa002c2d90009)))) (q (w 0x1fb438b87d905ca 0x1b43dd40038f6e 0x32004c04900b2 0x14001800100ba) (w 0x1c000800b0012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h110 h120 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4058,(R u1 Z6 1),(R u1 Z6 1)⟩,Z910,Z2029,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z304 7),Z4139,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1184,(R u110 (R u101 Z2304 101) 110),Z3325⟩,⟨Z482,Z1555,(R u121 Z2516 121),Z3854⟩,⟨(R u71 Z742 71),Z1799,Z2770,Z3966⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1051,(R u57 Z2083 57),(R u121 Z3132 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u120 Z1228 120),(R u110 Z2367 110),Z3390⟩,⟨Z535,Z1590,(R Z2589 u122 122),Z3910⟩,⟨Z777,Z1865,(R u120 Z2794 120),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1097 u30 30) u150 150),(R Z2167 u122 122),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u1 Z389 1),Z1288,Z2383,Z3524⟩,⟨(R Z621 u5 5),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2647,Z3926⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),(R u120 Z2841 120),Z4022⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4117,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1137 7),Z2250,(R u120 Z3292 120)⟩,⟨Z455,(R (R u92 Z1443 92) u124 124),Z2435,Z3668⟩,⟨(R u110 Z682 110),Z1728,(R u37 Z2703 37),Z3947⟩,⟨(R Z887 u20 20),(R u110 (R u101 Z1936 101) 110),(R u57 Z2923 57),(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4064,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z945 84),(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z314 7),Z4145,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1209 84),(R u101 Z2313 101),Z3352⟩,⟨Z486,Z1563,(R u121 Z2529 121),Z3896⟩,⟨(R u71 Z749 71),Z1818,(R Z2776 u56 56),Z3970⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4082,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1058,(R u121 Z2102 121),(R u121 Z3142 121)⟩,⟨(R u7 Z340 7),(R u57 Z1245 57),(R u110 Z2371 110),Z3425⟩,⟨Z544,Z1595,Z2594,Z3914⟩,⟨Z787,Z1869,Z2798,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4102,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1103,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z398 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2389,Z3550⟩,⟨Z635,Z1659,(R u60 Z2661 60),Z3930⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u120 Z2887 120),Z4026⟩⟩,⟨⟨⟨Z261,Z4121,Z261,Z261⟩,(R u7 Z1146 7),Z2256,(R u120 Z3299 120)⟩,⟨Z459,(R (R Z1472 u30 30) u157 157),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3696⟩,⟨(R Z699 u94 94),Z1737,(R u37 Z2716 37),Z3951⟩,⟨Z895,(R u110 (R u101 Z1940 101) 110),(R u57 Z2927 57),(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u120 Z2057 120),Z3105⟩,⟨⟨(R u71 Z319 71),Z4151,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u120 Z1217 120),(R u101 Z2322 101),Z3372⟩,⟨Z497,(R Z1579 u27 27),Z2554,Z3902⟩,⟨Z761,Z1831,(R u120 Z2783 120),Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),Z2126,(R u121 Z3150 121)⟩,⟨(R u71 Z364 71),(R u121 Z1270 121),(R u110 Z2375 110),Z3446⟩,⟨(R (R Z567 u28 28) u140 140),Z1604,Z2633,Z3918⟩,⟨Z797,(R u37 Z1879 37),Z2817,Z4012⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R Z1123 u94 94),Z2201,Z3254⟩,⟨Z440,(R u92 Z1421 92),Z2408,Z3613⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),(R u120 Z2679 120),Z3938⟩,⟨Z864,(R u37 Z1906 37),(R u120 Z2891 120),Z4032⟩⟩,⟨⟨⟨Z284,Z4129,Z284,Z284⟩,(R u71 Z1165 71),Z2264,(R u120 Z3310 120)⟩,⟨Z467,Z1493,(R u110 Z2465 110),Z3757⟩,⟨(R u7 Z716 7),Z1753,(R u101 Z2736 101),Z3955⟩,⟨(R u84 Z902 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z327 71),Z4157,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1223 120),(R u110 Z2361 110),Z3384⟩,⟨Z523,Z1583,(R (R Z2565 u58 58) u178 178),(R Z3906 u27 27)⟩,⟨Z771,(R (R Z1842 u44 44) u164 164),(R u120 Z2790 120),Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1080,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z369 71),(R u121 Z1277 121),(R u110 Z2379 110),Z3501⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2642,Z3922⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u120 Z2834 120),Z4018⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4113,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1128 u94 94),Z2219,Z3260⟩,⟨Z450,(R u92 (R u84 Z1428 84) 92),Z2418,Z3661⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u101 (R u65 Z1704 65) 101),(R u120 (R u84 Z2686 84) 120),(R Z3943 u27 27)⟩,⟨Z881,(R u37 Z1915 37),(R u120 Z2908 120),(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z290,Z4133,Z290,Z290⟩,(R u71 Z1172 71),Z2276,Z3319⟩,⟨Z476,(R Z1497 u94 94),(R u57 Z2490 57),Z3821⟩,⟨(R u7 Z725 7),Z1760,Z2753,Z3962⟩,⟨(R u84 Z906 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4059,(R u1 Z7 1),(R u1 Z7 1)⟩,Z917,(R Z2034 u56 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z306 7),Z4140,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1196,(R u110 (R u101 Z2307 101) 110),Z3327⟩,⟨Z483,Z1556,(R u121 Z2519 121),Z3866⟩,⟨(R u71 Z745 71),Z1813,Z2771,Z3967⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1053,(R u121 Z2093 121),(R u121 Z3136 121)⟩,⟨Z334,Z1235,(R u110 Z2368 110),Z3412⟩,⟨Z540,Z1591,(R Z2591 u122 122),Z3911⟩,⟨Z778,Z1866,(R u120 Z2795 120),Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4099,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1098 u30 30) u150 150),Z2170,Z3211⟩,⟨(R u1 Z392 1),Z1296,Z2385,Z3545⟩,⟨(R Z625 u5 5),(R u92 Z1637 92),(R u60 Z2649 60),Z3927⟩,⟨(R u1 Z825 1),(R u101 Z1895 101),Z2843,Z4023⟩⟩,⟨⟨⟨Z185,Z4118,Z185,Z185⟩,(R u7 Z1139 7),Z2251,Z3293⟩,⟨Z456,Z1447,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3670⟩,⟨(R u110 Z687 110),Z1729,(R u37 Z2710 37),Z3948⟩,⟨(R u84 Z891 84),(R u101 Z1937 101),(R u57 Z2924 57),(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z947 84),(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z315 7),Z4146,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1210,(R u101 Z2316 101),Z3353⟩,⟨Z487,Z1568,(R u121 Z2532 121),Z3897⟩,⟨(R u71 Z751 71),Z1819,(R Z2777 u56 56),Z3971⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4083,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1060,(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u7 Z341 7),(R u57 Z1253 57),(R u110 Z2372 110),Z3427⟩,⟨Z546,Z1597,(R (R Z2615 u59 59) u179 179),Z3915⟩,⟨Z791,Z1870,Z2799,Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z401 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2392,Z3551⟩,⟨Z641,(R u37 (R u1 Z1666 1) 37),(R u120 Z2674 120),Z3935⟩,⟨(R u65 Z851 65),(R u101 Z1901 101),(R u120 Z2888 120),Z4027⟩⟩,⟨⟨⟨Z264,Z4122,Z264,Z264⟩,(R u7 Z1148 7),Z2258,Z3300⟩,⟨Z460,Z1485,(R u110 Z2462 110),Z3752⟩,⟨(R u7 Z710 7),Z1749,(R Z2722 u181 181),Z3952⟩,⟨Z897,Z1958,(R u57 Z2928 57),(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z2059,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z320 71),Z4152,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1219 84),(R u110 Z2356 110),Z3375⟩,⟨Z500,Z1580,Z2560,Z3903⟩,⟨Z764,Z1834,Z2784,Z3975⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3158⟩,⟨(R u71 Z366 71),(R u121 Z1271 121),(R u110 Z2376 110),Z3469⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1605,Z2637,Z3919⟩,⟨Z798,(R u37 Z1880 37),Z2824,Z4015⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R Z1124 u94 94),Z2214,Z3257⟩,⟨Z443,(R u92 (R u84 Z1422 84) 92),Z2409,Z3632⟩,⟨Z653,(R u101 (R u65 Z1692 65) 101),(R u120 (R u84 Z2680 84) 120),Z3939⟩,⟨Z869,(R u37 Z1908 37),(R u120 Z2903 120),Z4033⟩⟩,⟨⟨⟨Z285,Z4130,Z285,Z285⟩,(R u71 Z1167 71),Z2267,(R Z3313 u124 124)⟩,⟨Z470,(R Z1494 u94 94),Z2470,Z3810⟩,⟨(R u7 Z719 7),Z1755,(R u101 Z2740 101),Z3958⟩,⟨(R u84 Z903 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4073,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1030,(R u57 Z2074 57),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z328 71),Z4160,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 Z1224 120),(R u110 Z2362 110),Z3385⟩,⟨Z526,Z1586,(R (R Z2567 u58 58) u178 178),Z3907⟩,⟨Z772,(R (R Z1843 u44 44) u164 164),(R u120 Z2791 120),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1088,(R u110 Z2148 110),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R u71 Z370 71),(R u121 Z1279 121),(R u110 Z2380 110),Z3505⟩,⟨(R u92 Z580 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2643,Z3923⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),(R u120 Z2836 120),Z4019⟩⟩,⟨⟨⟨Z180,Z4114,Z180,Z180⟩,Z1129,Z2220,Z3261⟩,⟨Z452,(R u92 (R u84 Z1431 84) 92),Z2420,Z3663⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1712,(R u84 Z2689 84),Z3944⟩,⟨Z882,(R u101 Z1932 101),(R u120 Z2909 120),(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z293,Z4134,Z293,Z293⟩,(R u71 Z1174 71),(R u37 Z2287 37),Z3321⟩,⟨Z477,(R Z1498 u94 94),(R u57 Z2493 57),Z3823⟩,⟨(R u71 Z736 71),Z1763,Z2758,(R Z3963 u27 27)⟩,⟨Z907,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z938 u20 20) u27 27),(R Z2035 u56 56),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z311 7),Z4141,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1205 u20 20) u56 56),(R u110 (R u101 Z2310 101) 110),Z3328⟩,⟨Z484,Z1557,(R u121 Z2523 121),Z3868⟩,⟨(R u71 Z746 71),Z1814,Z2772,Z3968⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1054,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨(R u7 Z337 7),(R u57 Z1242 57),(R u110 Z2369 110),Z3415⟩,⟨Z541,Z1592,(R Z2592 u122 122),Z3912⟩,⟨Z780,Z1867,Z2796,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1100 u30 30) u150 150),Z2183,Z3231⟩,⟨(R u1 Z395 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2386,Z3546⟩,⟨Z628,(R u92 Z1638 92),Z2650,Z3928⟩,⟨(R Z833 u145 145),(R u101 Z1896 101),Z2858,Z4024⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4119,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1143 7),Z2253,Z3294⟩,⟨Z457,(R (R Z1469 u30 30) u157 157),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3689⟩,⟨(R u110 Z693 110),Z1734,(R u37 Z2712 37),Z3949⟩,⟨(R u84 Z892 84),(R u101 Z1938 101),(R u57 Z2925 57),(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),(R u120 Z2054 120),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z316 7),Z4147,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1213 84),(R u101 Z2317 101),Z3357⟩,⟨Z490,Z1569,Z2541,Z3898⟩,⟨Z754,Z1822,(R u120 Z2780 120),Z3972⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1064,Z2112,(R u121 Z3144 121)⟩,⟨(R u7 Z342 7),(R u121 Z1265 121),(R u110 Z2373 110),Z3430⟩,⟨Z547,Z1598,(R (R Z2616 u59 59) u179 179),Z3916⟩,⟨Z794,(R u37 Z1873 37),Z2804,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4104,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1108,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R (R Z1339 u94 94) u122 122),Z2404,Z3608⟩,⟨Z644,(R u37 (R u1 Z1672 1) 37),Z2676,Z3936⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),Z4028⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4123,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1149 7),Z2260,(R u120 Z3304 120)⟩,⟨Z462,Z1487,(R u110 Z2463 110),Z3754⟩,⟨(R u7 Z713 7),Z1751,(R u101 Z2729 101),Z3953⟩,⟨Z899,(R u37 (R u7 Z1962 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1004 84) 92),Z2064,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z321 71),Z4153,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u120 (R u84 Z1221 84) 120),(R u110 Z2358 110),Z3380⟩,⟨(R Z514 u27 27),Z1581,(R (R Z2562 u58 58) u178 178),Z3904⟩,⟨Z768,Z1837,Z2786,Z3978⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R u121 Z1274 121),(R u110 Z2377 110),Z3488⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1606,Z2638,Z3920⟩,⟨Z800,(R u37 Z1883 37),(R Z2830 u56 56),Z4016⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4108,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1126 u94 94),Z2217,Z3258⟩,⟨Z444,(R u92 (R u84 Z1425 84) 92),Z2411,Z3635⟩,⟨(R (R Z673 u30 30) u142 142),(R u101 (R u65 Z1698 65) 101),(R u84 Z2683 84),Z3941⟩,⟨Z871,(R u37 Z1909 37),(R u120 Z2906 120),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,(R u71 Z1169 71),(R Z2272 u124 124),Z3317⟩,⟨Z472,(R Z1495 u94 94),Z2486,Z3816⟩,⟨(R u7 Z722 7),Z1756,(R u101 Z2742 101),Z3959⟩,⟨(R u84 Z904 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4074,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z330 71),Z4161,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 (R u84 Z1226 84) 120),(R u110 Z2365 110),Z3386⟩,⟨Z529,Z1588,Z2586,Z3908⟩,⟨Z774,(R (R Z1844 u44 44) u164 164),(R u120 Z2792 120),Z4001⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,Z1089,Z2158,(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z386,(R u121 Z1280 121),(R u110 Z2381 110),Z3506⟩,⟨(R u92 Z589 92),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2644,Z3924⟩,⟨(R u1 Z817 1),(R u101 Z1890 101),(R u120 Z2837 120),Z4020⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4115,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1132 7),Z2221,Z3262⟩,⟨Z453,(R u92 (R u84 Z1434 84) 92),Z2430,Z3665⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1724,(R u120 (R u84 Z2692 84) 120),Z3945⟩,⟨Z883,(R u110 (R u101 Z1933 101) 110),(R u120 Z2910 120),(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4135,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),(R u37 Z2290 37),Z3322⟩,⟨Z479,Z1499,(R u57 Z2503 57),Z3824⟩,⟨(R u71 Z739 71),Z1773,Z2760,Z3964⟩,⟨Z908,Z2011,(R u121 Z2942 121),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4063,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z942 u20 20) u27 27),(R u120 Z2049 120),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z312 7),Z4142,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1206 u56 56),(R u110 (R u101 Z2311 101) 110),Z3351⟩,⟨Z485,Z1562,(R u121 Z2525 121),Z3895⟩,⟨(R u71 Z748 71),Z1817,Z2773,Z3969⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4081,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1056,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨(R u7 Z339 7),(R u57 Z1244 57),(R u110 Z2370 110),Z3424⟩,⟨Z543,Z1594,(R Z2593 u122 122),Z3913⟩,⟨Z785,Z1868,Z2797,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4101,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1102 u30 30) u150 150),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2388,Z3547⟩,⟨Z631,(R Z1656 u94 94),(R u60 Z2655 60),Z3929⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),(R u120 Z2886 120),Z4025⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4120,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1145 7),Z2254,(R u120 Z3298 120)⟩,⟨Z458,(R (R Z1470 u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3694⟩,⟨(R u110 Z696 110),Z1735,(R u37 Z2714 37),Z3950⟩,⟨(R u84 Z894 84),(R u110 (R u101 Z1939 101) 110),(R u57 Z2926 57),(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4067,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z952 84),(R u120 Z2056 120),(R u121 Z3041 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4148,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 (R u84 Z1215 84) 120),(R u101 Z2320 101),Z3359⟩,⟨Z493,(R Z1574 u27 27),Z2548,Z3901⟩,⟨Z758,Z1825,(R u120 Z2781 120),Z3973⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4085,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1070 u69 69),Z2117,(R u121 Z3149 121)⟩,⟨(R u7 Z344 7),(R u121 Z1268 121),(R u110 Z2374 110),Z3443⟩,⟨Z557,Z1600,(R (R Z2618 u59 59) u179 179),Z3917⟩,⟨Z795,(R u37 Z1874 37),Z2806,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4105,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1121,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3245⟩,⟨Z436,Z1393,Z2406,Z3610⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),(R u84 Z2677 84),Z3937⟩,⟨Z859,Z1905,(R u120 Z2890 120),Z4029⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4128,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1163 71),Z2262,(R u120 Z3305 120)⟩,⟨Z465,Z1490,(R u110 Z2464 110),Z3756⟩,⟨(R u7 Z714 7),Z1752,(R u101 Z2734 101),Z3954⟩,⟨(R u84 Z901 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121),(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1019 84),(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z322 71),Z4156,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1222,(R u110 Z2359 110),Z3382⟩,⟨(R Z519 u27 27),Z1582,(R (R Z2563 u58 58) u178 178),(R Z3905 u27 27)⟩,⟨Z770,(R (R Z1839 u44 44) u164 164),Z2788,Z3979⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4089,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1077,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u121 Z1276 121),(R u110 Z2378 110),Z3500⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1614,Z2641,Z3921⟩,⟨Z802,(R u37 Z1885 37),(R u120 Z2833 120),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4112,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1127 u94 94),Z2218,Z3259⟩,⟨Z446,(R u92 Z1426 92),Z2414,Z3644⟩,⟨(R (R Z674 u46 46) u142 142),(R u101 (R u65 Z1703 65) 101),(R u120 Z2685 120),Z3942⟩,⟨Z873,(R u37 Z1911 37),(R u120 Z2907 120),(R Z4035 u27 27)⟩⟩,⟨⟨⟨Z288,Z4132,Z288,Z288⟩,(R u71 Z1171 71),(R Z2275 u124 124),Z3318⟩,⟨Z473,(R Z1496 u94 94),Z2488,Z3820⟩,⟨(R u7 Z723 7),Z1758,Z2748,Z3961⟩,⟨(R u84 Z905 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121),Z4053⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,(R Z1049 u5 5),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z331 71),Z4167,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 (R u84 Z1227 84) 120),(R u110 Z2366 110),Z3388⟩,⟨Z532,Z1589,(R Z2588 u122 122),Z3909⟩,⟨Z775,Z1851,(R u120 Z2793 120),Z4002⟩⟩,⟨⟨⟨Z88,Z4093,Z88,Z88⟩,Z1095,(R u110 Z2161 110),(R u110 Z3198 110)⟩,⟨Z387,Z1282,Z2382,Z3519⟩,⟨Z599,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2645,Z3925⟩,⟨(R u1 Z821 1),(R u101 Z1891 101),(R u120 Z2839 120),Z4021⟩⟩,⟨⟨⟨Z182,Z4116,Z182,Z182⟩,(R u7 Z1135 7),Z2222,Z3263⟩,⟨Z454,(R u92 (R u84 Z1437 84) 92),Z2432,Z3666⟩,⟨Z680,Z1726,Z2700,Z3946⟩,⟨Z884,(R u101 Z1934 101),(R u120 Z2911 120),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4138,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1182,(R u37 Z2291 37),Z3324⟩,⟨Z481,Z1553,(R u57 Z2506 57),Z3825⟩,⟨(R u71 Z740 71),Z1787,Z2762,Z3965⟩,⟨Z909,Z2022,(R u121 Z2943 121),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
