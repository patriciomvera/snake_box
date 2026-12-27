import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648446742556) (lf 57349) (lf 57349)) (lf 12953460881) (lf 119311441764553) (lf 1810621)) (node (node (lf 1269909) (lf 125357748158536) (lf 1269909) (lf 1269909)) (lf 1548461) (lf 69825364418591) (lf 3490073)) (node (lf 10478164980977407000588) (lf 117111747322053) (lf 57731273498697) (lf 3260747)) (node (lf 127555161342088) (lf 663631) (lf 7449944145) (lf 3506547))) (node (node (node (lf 581639) (lf 105565330604086) (lf 581639) (lf 581639)) (lf 34638307680295) (lf 123709622395033) (lf 2040001)) (node (node (lf 1745045) (lf 17046683727) (lf 1745045) (lf 1745045)) (lf 69823216705567) (lf 15101305049) (lf 3227943)) (node (lf 10805829783) (lf 1646665) (lf 16712016073) (lf 3539287)) (node (lf 26941055131685) (lf 6510223377) (lf 1666398938913718322) (lf 3473791))) (node (node (node (lf 42334217805837) (lf 116560715481146) (lf 42334217805837) (lf 42334217805837)) (lf 35737953558553) (lf 16846135515) (lf 3424517)) (node (node (lf 118209782161559) (lf 139653010145376) (lf 118209782161559) (lf 118209782161559)) (lf 9371810785588483047582) (lf 13134550210374361710628) (lf 3506487)) (node (lf 8265006124671624773776) (lf 8560262138234951729288) (lf 15772442795) (lf 3490145)) (node (lf 8707655931444491223180) (lf 51132995625029) (lf 16577781943) (lf 16643981319))) (node (node (node (lf 1695919) (lf 136352327729216) (lf 1695919) (lf 1695919)) (lf 35738222026797) (lf 14832853149) (lf 3244303)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 13208364209916567371846) (lf 3506497)) (node (lf 56628540203047) (lf 5436448837) (lf 1957999) (lf 3441003)) (node (lf 12819226791) (lf 990910679573102740) (lf 8523833403) (lf 136349643374616)))) (node (node (node (node (lf 872488965) (lf 11543273516) (lf 872488965) (lf 872488965)) (lf 3959840803) (lf 136904298930391) (lf 69827243663455)) (node (node (lf 115459056910484) (lf 14227767375) (lf 115459056910484) (lf 115459056910484)) (lf 35738356244535) (lf 123710025195735) (lf 3277083)) (node (lf 10478164998020038557708) (lf 116561924391109) (lf 8121032805) (lf 3211601)) (node (lf 58827026571307) (lf 1712335) (lf 7047094321) (lf 3424633))) (node (node (node (lf 40133852209157) (lf 116560447045686) (lf 40133852209157) (lf 40133852209157)) (lf 11437260579666835947542) (lf 8265118743802991411352) (lf 3162371)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 106115691405495) (lf 7181475939) (lf 3309867)) (node (lf 12819095703) (lf 12101532530700077023300) (lf 8255283307) (lf 3277149)) (node (lf 26941055082509) (lf 1728595) (lf 2056419) (lf 10469212167))) (node (node (node (lf 112160656195725) (lf 126456320278586) (lf 112160656195725) (lf 112160656195725)) (lf 1405158271937331224) (lf 9224371956933029675162) (lf 3522821)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 35738356260913) (lf 128108474179749) (lf 3359035)) (node (lf 6644097059) (lf 745551) (lf 59930565189677) (lf 3391845)) (node (lf 4228259887) (lf 1531274456545771588) (lf 25233924200) (lf 100065759117336))) (node (node (node (lf 3288473609) (lf 14227767363) (lf 3288473609) (lf 3288473609)) (lf 1423171021246398492) (lf 14832804045) (lf 3457297)) (node (lf 1270064574955225115) (lf 811075) (lf 13208364209366475784230) (lf 3195205)) (node (lf 15503581351) (lf 5167947789) (lf 8523735143) (lf 3342703)) (node (lf 35737416622125) (lf 1540282755446358038) (lf 2056427) (lf 102265050841116)))) (node (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (lf 1540244) (lf 136903762043033) (lf 1720444884831944766)) (node (node (lf 46730922074117) (lf 15033172047) (lf 46730922074117) (lf 46730922074117)) (lf 35738356211759) (lf 1843297) (lf 3440925)) (node (lf 2080595991) (lf 56630687899719) (lf 136904835916005) (lf 3424597)) (node (lf 10994520702001000833058) (lf 1712209) (lf 1657385142991847472) (lf 3539321))) (node (node (node (lf 10268844169) (lf 126456051843126) (lf 10268844169) (lf 10268844169)) (lf 105015642742935) (lf 1794139) (lf 3227907)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 106115691372703) (lf 15504023779) (lf 3522861)) (node (lf 106113677910169) (lf 12101532530700077006856) (lf 7449960491) (lf 3277151)) (node (lf 90671650296583557193433100) (lf 12470404365078758056002) (lf 17114800375) (lf 12885426183))) (node (node (node (lf 647185) (lf 109964048269376) (lf 647185) (lf 647185)) (lf 67624193450011) (lf 51133398294557) (lf 3211529)) (node (lf 10330428896601853558792) (lf 1441187619047702584) (lf 1062975421309026468) (lf 3244349)) (node (lf 55528357404677) (lf 1695949) (lf 59930162339885) (lf 3359079)) (node (lf 7449468967) (lf 1531274456545656852) (lf 206716307046456) (lf 109961363914776))) (node (node (node (lf 10805715085) (lf 15435874371) (lf 10805715085) (lf 10805715085)) (lf 12685107357) (lf 1826911) (lf 3227927)) (node (lf 14698127515) (lf 42336097181701) (lf 9076870068535266394278) (lf 3342663)) (node (lf 11208532105) (lf 100344827939109294114897932) (lf 69826438324271) (lf 3457393)) (node (lf 4362477613) (lf 119311441649815) (lf 17114816731) (lf 10469629980)))) (node (node (node (node (lf 78582687194285503361908741) (lf 126455380754476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 31339772796951) (lf 136903762026697) (lf 2089209)) (node (node (lf 10537345173) (lf 15435874383) (lf 10537345173) (lf 10537345173)) (lf 69823350956063) (lf 1585320401457348688) (lf 3522847)) (node (lf 6375596055) (lf 127008023060679) (lf 16712016103) (lf 3359063)) (node (lf 129205167038635) (lf 53331750395921) (lf 1007667) (lf 3359103))) (node (node (node (lf 109961364504713) (lf 12482797626) (lf 109961364504713) (lf 109961364504713)) (lf 135252682399910) (lf 6376087579) (lf 3318163)) (node (node (lf 10671562903) (lf 139652339056726) (lf 10671562903) (lf 10671562903)) (lf 140200551866543) (lf 1876069) (lf 3359031)) (node (lf 123705863938201) (lf 119310502125705) (lf 15906726059) (lf 3375457)) (node (lf 90673421238059478307602444) (lf 14698602707) (lf 17114783975) (lf 14362001415))) (node (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1126004373065261226) (lf 51132995575837) (lf 3195149)) (node (lf 720660063086346376) (lf 106115691421873) (lf 61029942616135) (lf 3375425)) (node (lf 1876133) (lf 1925327) (lf 15906676941) (lf 3506535)) (node (lf 12819243183) (lf 990910679573217476) (lf 136905708339416) (lf 117657945423896))) (node (node (node (lf 14027071633) (lf 13893173320) (lf 14027071633) (lf 14027071633)) (lf 12953559213) (lf 69825498701911) (lf 3375385)) (node (lf 981886983952629915) (lf 46734412128261) (lf 9076870067985174806694) (lf 3490121)) (node (lf 96768164659336) (lf 15906480325) (lf 1076488969238724782) (lf 3359091)) (node (lf 11879702701) (lf 9076770979996205891734) (lf 2056429) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 100067101294636) (lf 286725) (lf 286725)) (lf 864788446912544912) (lf 136903762043093) (lf 15906611389)) (node (node (lf 1728661) (lf 126457259802696) (lf 1728661) (lf 1728661)) (lf 1548445) (lf 105784551419033653416149022) (lf 3522841)) (node (lf 10478164998020038606868) (lf 125907840344261) (lf 8121032807) (lf 3342667)) (node (lf 127555161325704) (lf 647239) (lf 7449944113) (lf 3252619))) (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (lf 30239992635415) (lf 136904298930329) (lf 1843393)) (node (node (lf 10537345173) (lf 17047347326) (lf 10537345173) (lf 10537345173)) (lf 69823216672815) (lf 15101304993) (lf 3260711)) (node (lf 12819112095) (lf 44535120453701) (lf 1117020816129425608) (lf 3359067)) (node (lf 59926672416811) (lf 101553310987325458780586000) (lf 2056439) (lf 3506559))) (node (node (node (lf 9887797112474236461060) (lf 117660227125306) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 66524816023607) (lf 14832853147) (lf 3449251)) (node (node (lf 12282224791) (lf 126459138850916) (lf 12282224791) (lf 12282224791)) (lf 9371806279240076607646) (lf 13134568226422339960868) (lf 3522871)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 1941613) (lf 3514795)) (node (lf 8707709976289488486540) (lf 51132995624981) (lf 16577650871) (lf 17046683655))) (node (node (node (lf 113261375897744) (lf 139650862661696) (lf 113261375897744) (lf 113261375897744)) (lf 35738222026781) (lf 15101305045) (lf 3260687)) (node (lf 1269787) (lf 565315) (lf 13208364209916567371814) (lf 3522881)) (node (lf 10846928735012479320070) (lf 6241787981) (lf 7449960551) (lf 3457387)) (node (lf 16040452263) (lf 1761367) (lf 8255266875) (lf 139648178307096)))) (node (node (node (node (lf 1409359877) (lf 109962706092076) (lf 1409359877) (lf 1409359877)) (lf 12684927125) (lf 123709622509721) (lf 69826438225983)) (node (node (lf 1220629) (lf 14228774996) (lf 1220629) (lf 1220629)) (lf 35738356244527) (lf 140202699612375) (lf 3326235)) (node (lf 103914654638235) (lf 125358017413317) (lf 7047258185) (lf 3277139)) (node (lf 32438613270563) (lf 1695943) (lf 1657385143260479568) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 117659958689846) (lf 40133852274697) (lf 40133852274697)) (lf 11437233557518980268054) (lf 9150593986187843240088) (lf 3187075)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 106115691405487) (lf 6778806307) (lf 3391789)) (node (lf 14966579351) (lf 12101424440460528091144) (lf 7315742763) (lf 3162463)) (node (lf 59926672416805) (lf 5839167571) (lf 2056403) (lf 11543085063))) (node (node (node (lf 112161729937549) (lf 136351925076026) (lf 112161729937549) (lf 112161729937549)) (lf 1405189058262908952) (lf 1810525) (lf 3547567)) (node (node (lf 31337759301653) (lf 139653412798566) (lf 31337759301653) (lf 31337759301653)) (lf 35738356228145) (lf 1062977070778040516) (lf 3391803)) (node (lf 87650737709102135901454371) (lf 876623) (lf 7315693645) (lf 3424613)) (node (lf 7449485359) (lf 1531274456545771540) (lf 206716307046456) (lf 102264782405656))) (node (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 12953559227) (lf 14832803997) (lf 3227925)) (node (lf 1270064576834289691) (lf 1613893) (lf 131407143526599) (lf 3211591)) (node (lf 15503646887) (lf 7315628109) (lf 7449927727) (lf 3375473)) (node (lf 3288719405) (lf 1540278906820018198) (lf 2056411) (lf 105563585773596)))) (node (node (node (node (lf 2483200005) (lf 117659287601196) (lf 2483200005) (lf 2483200005)) (lf 1343636) (lf 123709622493385) (lf 1720444884026638398)) (node (node (lf 46731190509573) (lf 15034081376) (lf 46731190509573) (lf 46731190509573)) (lf 35738356211743) (lf 53332690051153) (lf 3473693)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 128108608659657) (lf 3473749)) (node (lf 10994736874783114616866) (lf 53331750395977) (lf 1657384043480219696) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 136351656640566) (lf 110511187435657) (lf 110511187435657)) (lf 135802505322663) (lf 6376104027) (lf 3252619)) (node (node (lf 10256632915856673923078) (lf 125358687682646) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 140200686117047) (lf 15772459235) (lf 3457327)) (node (lf 123705863954585) (lf 119310502125765) (lf 109412288176133265261609002) (lf 3293535)) (node (lf 90673421238059478307651620) (lf 14430150867) (lf 16712130791) (lf 13422362631))) (node (node (node (lf 385055) (lf 12885549120) (lf 385055) (lf 385055)) (lf 94905178124558541550665770) (lf 53332555767885) (lf 3227913)) (node (lf 1261038683667218440) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3277117)) (node (lf 1315075282931302404) (lf 1794253) (lf 15906726117) (lf 3408231)) (node (lf 7449600047) (lf 121510599237843) (lf 16712130793) (lf 10201194520))) (node (node (node (lf 10805715081) (lf 16643981379) (lf 10805715081) (lf 10805715081)) (lf 1548475) (lf 53332690034775) (lf 3277079)) (node (lf 120409073885339) (lf 55531042054213) (lf 8781695141208057757862) (lf 3375433)) (node (lf 15637733541) (lf 14027432133) (lf 69826438291503) (lf 3482023)) (node (lf 3288702993) (lf 9076798002144061571270) (lf 17114816699) (lf 13892812828)))) (node (node (node (node (lf 73735) (lf 136350985551916) (lf 73735) (lf 73735)) (lf 34638441930791) (lf 119311307448473) (lf 2089185)) (node (node (lf 1253525) (lf 15436734566) (lf 1253525) (lf 1253525)) (lf 34638576148511) (lf 193520556818512) (lf 3359011)) (node (lf 6375858207) (lf 117661570236615) (lf 15638257865) (lf 3424599)) (node (lf 128654538801323) (lf 6510223433) (lf 811091) (lf 3383707))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (lf 135252682399894) (lf 6107586587) (lf 3326211)) (node (node (lf 12282175639) (lf 125359358771296) (lf 12282175639) (lf 12282175639)) (lf 140200551833775) (lf 57731139264581) (lf 3408183)) (node (lf 106113677861009) (lf 128107668906181) (lf 16040943843) (lf 3408225)) (node (lf 130303739125925) (lf 1761491) (lf 17114783959) (lf 15033171975))) (node (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 1126004373065261210) (lf 12839366271999406604316) (lf 3244301)) (node (lf 972865490711134356) (lf 12953575613) (lf 61029942616103) (lf 3408193)) (node (lf 15369347237) (lf 1925339) (lf 15906676909) (lf 3539303)) (node (lf 11745452199) (lf 990910679573217428) (lf 2056315) (lf 123155503644696))) (node (node (node (lf 14027202705) (lf 116561655005256) (lf 14027202705) (lf 14027202705)) (lf 12953559197) (lf 53332690001951) (lf 3408153)) (node (lf 1286173) (lf 55531042021381) (lf 1908841) (lf 3162443)) (node (lf 127555161342116) (lf 15906611405) (lf 1144045712696787118) (lf 3391859)) (node (lf 12953460911) (lf 9076798002144061472918) (lf 2056381) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 102266124582956) (lf 548869) (lf 548869)) (lf 3959873587) (lf 119311441764505) (lf 137454792966332)) (node (node (lf 1269911) (lf 136352864600136) (lf 1269911) (lf 1269911)) (lf 12684992669) (lf 105785658228184424664121374) (lf 3195163)) (node (lf 10478164998020038606860) (lf 125908377215173) (lf 7047274569) (lf 3391821)) (node (lf 1400875) (lf 778319) (lf 7449747505) (lf 3375481))) (node (node (node (lf 13745036271621) (lf 12214460470) (lf 13745036271621) (lf 13745036271621)) (lf 34638307581975) (lf 136903761928345) (lf 16711950529)) (node (node (lf 14295441557) (lf 117661971955796) (lf 14295441557) (lf 14295441557)) (lf 69823216672799) (lf 1859683) (lf 3309863)) (node (lf 12819095707) (lf 40136939708425) (lf 1925227) (lf 3440987)) (node (lf 24741897609229) (lf 123709085524113) (lf 2023651) (lf 3539327))) (node (node (node (lf 9887797121270329483268) (lf 123157785346106) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 66524279136281) (lf 14967070931) (lf 3482023)) (node (node (lf 14429905047) (lf 136354743648356) (lf 14429905047) (lf 14429905047)) (lf 1581121) (lf 130307497681093) (lf 3211577)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 7315742821) (lf 3539297)) (node (lf 8707709976289488437388) (lf 46734814781461) (lf 9372063017957162926262) (lf 85772107743256))) (node (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 33539064438813) (lf 15101305037) (lf 3293455)) (node (lf 32437673631771) (lf 581699) (lf 13208337187768711561254) (lf 3547567)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 8523735147) (lf 3539307)) (node (lf 16040583343) (lf 52232641372183) (lf 8255135803) (lf 94568469331996)))) (node (node (node (node (lf 2483101701) (lf 11543371820) (lf 2483101701) (lf 2483101701)) (lf 12617810068) (lf 136903762043081) (lf 1720444884832075870)) (node (node (lf 15944596496389) (lf 14362001487) (lf 15944596496389) (lf 15944596496389)) (lf 35738356244511) (lf 8265145767599913156766) (lf 3375389)) (node (lf 8117414157133615939732) (lf 125358554316997) (lf 66527500738633) (lf 3375445)) (node (lf 58826892337187) (lf 1827023) (lf 1657385143260479536) (lf 3473785))) (node (node (node (lf 9739988966106397196292) (lf 123157516910646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11437260579666835849238) (lf 9150593986187843141784) (lf 3195139)) (node (node (lf 47830836387863) (lf 136353669906516) (lf 47830836387863) (lf 47830836387863)) (lf 140200686117051) (lf 7181492323) (lf 3440941)) (node (lf 14966841503) (lf 12101532526851584983048) (lf 7449960547) (lf 3211615)) (node (lf 59926672416781) (lf 6107603027) (lf 1859795) (lf 12214255623))) (node (node (node (lf 253969) (lf 139650460008506) (lf 253969) (lf 253969)) (lf 1531963) (lf 53332555817045) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 139654620758136) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11806208975238779568176) (lf 1062977070778040484) (lf 3522875)) (node (lf 1351717) (lf 876635) (lf 7315693613) (lf 3457381)) (node (lf 7449468971) (lf 1531270608053633044) (lf 25233924152) (lf 105563317338136))) (node (node (node (lf 5436219409) (lf 15033172035) (lf 5436219409) (lf 5436219409)) (lf 12953559227) (lf 14832738461) (lf 3326229)) (node (lf 10671595675) (lf 46734412161093) (lf 135805189808295) (lf 3227975)) (node (lf 126456052433063) (lf 6241755149) (lf 8523735087) (lf 3408241)) (node (lf 4362477615) (lf 1540282755446259734) (lf 2056379) (lf 10469531676)))) (node (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (lf 12617810068) (lf 136904298930389) (lf 17114718399)) (node (node (lf 1243008891927830532) (lf 15301640271) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 69823350956087) (lf 1585320401457348688) (lf 3490077)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 15638257893) (lf 3490133)) (node (lf 10994736881380318601250) (lf 5436448841) (lf 1007715) (lf 3219847))) (node (node (node (lf 13490069641) (lf 139650191573046) (lf 13490069641) (lf 13490069641)) (lf 135802505322647) (lf 6241869851) (lf 3285391)) (node (node (lf 10256777031044749778950) (lf 126458199326806) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 105015911309487) (lf 15772475619) (lf 3178801)) (node (lf 88521223381137) (lf 119311039013063) (lf 16040960235) (lf 3318163)) (node (lf 90673421184014633310388236) (lf 14698586323) (lf 16712130775) (lf 1695751))) (node (node (node (lf 647199) (lf 13893107776) (lf 647199) (lf 647199)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 3293449)) (node (lf 1261038683667202056) (lf 1441187619047669808) (lf 1892455) (lf 3277119)) (node (lf 1417381) (lf 1925325) (lf 130307900350637) (lf 3424615)) (node (lf 91277957943850287122169894) (lf 119311307530437) (lf 16712130777) (lf 13892780056))) (node (node (node (lf 11879456905) (lf 17046683715) (lf 11879456905) (lf 11879456905)) (lf 12685107373) (lf 69825498701915) (lf 3293463)) (node (lf 12550660251) (lf 55530236715013) (lf 9076843046387410583718) (lf 3424585)) (node (lf 15637733513) (lf 14832771277) (lf 110621361574202983892762670) (lf 3506545)) (node (lf 4362477585) (lf 8191327264458147414166) (lf 16846250171) (lf 116558702215196)))) (node (node (node (node (lf 188423) (lf 139649520484396) (lf 188423) (lf 188423)) (lf 34638441930775) (lf 136903762026649) (lf 2089153)) (node (node (lf 14295441557) (lf 16643981391) (lf 14295441557) (lf 14295441557)) (lf 69823216705591) (lf 193520556802128) (lf 3309861)) (node (lf 10551960982613777399830) (lf 126457663258823) (lf 16712016101) (lf 3473751)) (node (lf 128655344124075) (lf 53331750363153) (lf 811059) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 12482895930) (lf 24740957921293) (lf 24740957921293)) (lf 135252212498582) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 14429659287) (lf 126458870415456) (lf 14429659287) (lf 14429659287)) (lf 140200551833759) (lf 13134568226422340206660) (lf 3424567)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 16846282987) (lf 3440993)) (node (lf 130304812916909) (lf 1794259) (lf 17114783927) (lf 15301640199))) (node (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (lf 1126003273486385306) (lf 15101305051) (lf 3162383)) (node (lf 972861642219094152) (lf 12953575585) (lf 57731273252903) (lf 3440961)) (node (lf 1368103) (lf 128657491869900) (lf 15906480301) (lf 3359083)) (node (lf 12819226795) (lf 972894631594852500) (lf 8523833451) (lf 125354526933016))) (node (node (node (lf 7674638256168252833928) (lf 117661166649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1581245) (lf 69825498701855) (lf 3424537)) (node (lf 51129237069845) (lf 97926090784102505085681668) (lf 7047274597) (lf 3195211)) (node (lf 1044931881714614408) (lf 14832738445) (lf 7449976913) (lf 3424627)) (node (lf 12953460909) (lf 9076798001593970114710) (lf 16846266589) (lf 126454307012636))))) (node (node (node (node (node (lf 1161964990027055108) (lf 105564659515436) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 3691405347) (lf 123709622509769) (lf 2089087)) (node (node (lf 1728663) (lf 139651399532616) (lf 1728663) (lf 1728663)) (lf 1564735) (lf 105785658223678075989245982) (lf 3244315)) (node (lf 85837127663780156267462668) (lf 125908377247941) (lf 66527500755017) (lf 3457357)) (node (lf 32438747504683) (lf 909391) (lf 7315529777) (lf 3408249))) (node (node (node (lf 40133315338245) (lf 13893025846) (lf 40133315338245) (lf 40133315338245)) (lf 11437260579666835947558) (lf 9150593986187843240136) (lf 139654621561024)) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (lf 96111964126363120197550110) (lf 6913040483) (lf 3195179)) (node (lf 14966579355) (lf 44535120437257) (lf 7449976939) (lf 3178845)) (node (lf 59926403964965) (lf 1008921229322190992) (lf 2023635) (lf 10200743943))) (node (node (node (lf 112711552868493) (lf 125356808634426) (lf 112711552868493) (lf 112711552868493)) (lf 66524816023577) (lf 14967070875) (lf 3514795)) (node (node (lf 118209782210711) (lf 139653278580836) (lf 118209782210711) (lf 118209782210711)) (lf 35738356260921) (lf 130307766132933) (lf 3309881)) (node (lf 3422871587) (lf 647245) (lf 7315742765) (lf 3375461)) (node (lf 1433647) (lf 51132995510293) (lf 2039929) (lf 94568200896536))) (node (node (node (lf 1140957193) (lf 1695811) (lf 1140957193) (lf 1140957193)) (lf 35738221912093) (lf 15101304989) (lf 3326223)) (node (lf 50031738724379) (lf 680003) (lf 13208364209916567142438) (lf 3178821)) (node (lf 12282355879) (lf 7315497029) (lf 7449960495) (lf 3285391)) (node (lf 1450033) (lf 1540282755446358086) (lf 2089211) (lf 100066027552796)))) (node (node (node (node (lf 4630585349) (lf 13892943916) (lf 4630585349) (lf 4630585349)) (lf 1540260) (lf 119311441666201) (lf 1720444884832075838)) (node (node (lf 46731190542357) (lf 14362992726) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956091) (lf 9371954918371161129118) (lf 3391773)) (node (lf 8117414155484147122316) (lf 1630279) (lf 8121032777) (lf 3391829)) (node (lf 58827831877675) (lf 1958095) (lf 1657385143260282928) (lf 3506553))) (node (node (node (lf 9740205138888510980100) (lf 125356540198966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11437260579116744491030) (lf 9150593986187708924056) (lf 3219847)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 106115691372719) (lf 6913024035) (lf 3457325)) (node (lf 88521357631641) (lf 12101532530700077023240) (lf 8255299691) (lf 3244383)) (node (lf 33538124849165) (lf 6107619411) (lf 137455464104146) (lf 12482723847))) (node (node (node (lf 385041) (lf 12885450816) (lf 385041) (lf 385041)) (lf 34638576050203) (lf 53332555816989) (lf 3178761)) (node (lf 1261038683667218452) (lf 11806208975238779568176) (lf 1044961022799544484) (lf 3195197)) (node (lf 55528357404707) (lf 12175328519692063703106) (lf 7315497005) (lf 3506533)) (node (lf 4228243495) (lf 12544200348022960848916) (lf 206716307046456) (lf 10201096216))) (node (node (node (lf 10035389090457605734408) (lf 15301640259) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685107373) (lf 8265136760400524181660) (lf 3211543)) (node (lf 12550643867) (lf 55530505183301) (lf 9076870068535266394310) (lf 3293511)) (node (lf 11879637157) (lf 7315496973) (lf 69826438324327) (lf 3441009)) (node (lf 35737416605713) (lf 12617996332616565440534) (lf 17114816747) (lf 109961632350236)))) (node (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (lf 1499191) (lf 123709622493337) (lf 9408965512754617893054)) (node (node (lf 1243039678253408260) (lf 15302516836) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 69823350956079) (lf 193520556818524) (lf 3522845)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 136904835915977) (lf 3539285)) (node (lf 102816082665643) (lf 6510223437) (lf 1007699) (lf 3416479))) (node (node (node (lf 13490135177) (lf 105565599039546) (lf 13490135177) (lf 13490135177)) (lf 104465886920854) (lf 8255168603) (lf 3293443)) (node (node (lf 10256777044239291965446) (lf 136353804124246) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 140200551866551) (lf 128658297356515) (lf 3326257)) (node (lf 106113677893785) (lf 128107668906183) (lf 15906726115) (lf 3342687)) (node (lf 90673421238059478307651596) (lf 1745107) (lf 16712130743) (lf 14227767303))) (node (node (node (lf 647215) (lf 116561118134336) (lf 647215) (lf 647215)) (lf 94905178124558541550600218) (lf 53332555702301) (lf 3178765)) (node (lf 119307817394313) (lf 1441187618913452080) (lf 57731273482311) (lf 3350935)) (node (lf 15369347237) (lf 1794255) (lf 15906726061) (lf 3457383)) (node (lf 11879702695) (lf 121510330671253) (lf 16712016089) (lf 116558433779736))) (node (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 12685107357) (lf 53332690034719) (lf 3326231)) (node (lf 14698373275) (lf 55531042086981) (lf 9076870068535266164902) (lf 3457353)) (node (lf 15637815461) (lf 14832738501) (lf 140203773485287) (lf 3539313)) (node (lf 11215908654132681342992) (lf 9076798002144061571222) (lf 16846119099) (lf 117658213859356)))) (node (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 31339772698647) (lf 136904298930377) (lf 2040033)) (node (node (lf 1286293) (lf 16644694136) (lf 1286293) (lf 1286293)) (lf 69823216705583) (lf 15101321437) (lf 3211559)) (node (lf 10805829787) (lf 126458200178887) (lf 15638241481) (lf 3490135)) (node (lf 1417261) (lf 5436416017) (lf 679987) (lf 3441023))) (node (node (node (lf 24740957888517) (lf 13893058618) (lf 24740957888517) (lf 24740957888517)) (lf 1107989974220062870) (lf 14967087323) (lf 3416479)) (node (node (lf 100615985504407) (lf 136354475212896) (lf 100615985504407) (lf 100615985504407)) (lf 9371810785588751483038) (lf 13134568226422340206628) (lf 3473719)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 16040943787) (lf 3473761)) (node (lf 8707709976289488486564) (lf 1744981) (lf 16577781975) (lf 15435874311))) (node (node (node (lf 1695903) (lf 126456722931776) (lf 1695903) (lf 1695903)) (lf 1548349) (lf 14832853205) (lf 3211535)) (node (lf 972865490711134344) (lf 12953559201) (lf 61029808136231) (lf 3473729)) (node (lf 56628540137507) (lf 1679437) (lf 1067481769849749676) (lf 3391851)) (node (lf 16040452267) (lf 990909030104334484) (lf 8523833435) (lf 126454038577176))) (node (node (node (lf 1237141) (lf 123158724870216) (lf 1237141) (lf 1237141)) (lf 12684992669) (lf 69825364451415) (lf 3473689)) (node (lf 10478020865789331144716) (lf 97926681079912863791333380) (lf 66527500755045) (lf 3244363)) (node (lf 127554490237064) (lf 1695823) (lf 7449976881) (lf 3473779)) (node (lf 11879686289) (lf 123709622509781) (lf 1941693) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28de3ea80a902d6059c3ef80630a0628c43f185690b2228d63b78a338c861e242e44a318b7a0af411d4a17869a00944f58a090fc227d450b87c6945f05ac0bf4a09804a0d3401387d113d6038c054806b00ca002c0078023145a10644ab85d9141216cc2db817f0306075c0b64a2d8faa0b143eb8a2b083e27943ed4a2b8bb216944da89e902b205fc0c184cd041e075c0de82029453108420788a713be22c2513c9f706820d0c18183a6937726ec16b4a23936a17624e0c4a7135f130448fca230e910d361a684fb123e038c054806b004e002c0078023135e26b443d89e510fe266c20589c110f9279e0aa89289353008c4d4434d923e038c054806b004e002c0078023135e266c4d6887b13ca0d3443f880b0816055443e81830756279c1e68881144b1c3c2848a238c7e1e1c2e44a219412084a1a6c9eb04ce009c0358069004a0134006800b001e002400089e510fe102c43e83ab079a1c3c388863f0c861b6c34886ad021206c422c834d0c5e19bc46780b304e6090c41d8a1f85120b3250ec3190b7e0fe24e0c3ab1382172250dc78d120a27fa50cc3b707b9285e1338069142926be48f89eb01c602a4035806900ca002c0078023133610844cc82c501f6026c46780d90112097c0a083a90b4e048c11d8a171052090c16b890d135d285e12f89e5079a20b438782430c7e1b6c13982cd0512211250ac2d714271b74508c6430f121732371c6e305ad283e22a8108923f247c4fac1551379279e4f3820f037a13324dac5b30b6a0c7a48fc0230012003c00580270152038c48f89ea932f1694266491f923e202c442899704ce026c06e808908460ea44fa887e923f247c13389b5133610942108995117e0eac4fac45513ea0f32506c7110f161a424f5c06b004a002c00789eb0f9a281e5038a0b933e1f5a504c20b1355281e4f286230fb5281631087cc94070c142674a018842266a4ffc4a709fe13023a6c74d0ee61c4a4fec155030527e60b389f893f7048c03149f9855e08da4fbc38907160d0a4e4c9c913b527d638b81090d2f192c34b49eb804e27ac4e948f191e21d224f9c1fb00c527ae054800b001e002401189ea93e31db44f7c7970e9127364e689da93db26fc2e649eb93d6272e47a89ca93d7038c467809b04be0374044842107520f3438886430d22042422a827d10b527263888455139119d613e820e85bf109406f82df119d18e631c867493d30d0c1a083730619279e2d6809b011127964ed8455139d278e24e89e18c861cf24efc3ab0799247e4e8881a8dc71b8c48f85ca93bb0c6427a49db88aa0f424ecc66f0f2a1a12355c7970d55275e05089aa93ab166c1e649d391ea21424e8c4251335273e24e897792ee1c3a4e6c9bf0b9d246e48d87489397266442b49c78e9218fc4e349c98c861a4408449c78f0e173a4e2c7950d4d270e050821493830f344dfc8ff0f0d26f6140820e9377246c34749b982aa205a4dbc7490c7e1db42c94991933222b21a6c04f00061a9c1a68990936b26cc4cd4997932e21ea4d9c425083622b24d8c5030b9526be212841b0b9a22b24d6c0a513570edc04449a98152266a3a5c78b0e95269e30d885a934b09f44d1c159041d26863e6899f84fa255a4cec421027e037a4cdc09b01b92666052841b01b9265e4cb841d1109265e05280dc932b109420788b69327147c0ac817e869b0d34073819493231bf43428051009a0014075898f831e0d3a351c7670d4524e62a98938931b1e64169498b8c1a26264ad8738930f02941084985853a184235cc6b90f3619e24c1c059069e197c4c0c7950df925fe0ac888092fb1b843a0c7430e8125ee2eb84c907b925e620e85d892ef1e5c39d497587660fe24b9c95b0ed525c60ac896f8142084a4b6c5fb041d25ae2f6827312d3084449bc08104b51e6649b87988eab1e2c3aa4967817608ea4b2c27d042124b60528463082e24b24b1c51d0bb11b0e32586c292c31fbc4afc455092d2576300821092b71e6c3cc495984be255e050821092ab1d543c5879e92a717b42d749518f161e224a7c4b10a2a13c24a6c5690b19252e23c8496929311c43064947899a25162ff820e92871e7c35ec78b0d7925060b5823909ea13dc25a81e50af524fe1f4893d8f3e24ee3c5871a927315641ae49378f361b6249ac3b307e524ce3cb867a926313fc4958880925f0274496c3b707b524ae0ac89298136084a493c13d00c524963bc85a08c9f0164017865d0f26193a491c0a7042924861dd83fc8ccf1bc431ec0590c7a199a48fc64b0f21247617583cc8e2b191c38a41c3833a070a48dc7970db524660ac8212877b0ef42d747518f361d4248bc6d9122b1e6c35c491380fe08f2488c0bb0479243e168890d8f12242e3c586dc9213001c02c862d0f2a197a483c0070c6618c2482c7730e99240e32586e29203117c234835c91ff1e5c38748fd8612132a47dc45d08ca0d7247cc08b042923de18583d891eb09f446748f3869e1c0c31dc0070c7a18ea478c7970f0d1ad632e87930d6923be0aa820e91db20ec423884105e60f22475c4e311d3167411348e7815e0faa472c1610ad6138a471c3e90b3e08a2470c39708ae127246fc44f08e6125a46ec5031061236e18283d891b3142428188c291af142441748d5919e1f82469c84b1036098414488d183e20b3a467c09b0421) (q (ReplayFast.packedGroup 6 0x9840f882cf0b1a0a242b086fb10691c3e2f3827d041e29d44d188c7147a20040a682110116055440e8621119a233c3f18835048a188c2e688c10f0e14242a684550c7e1c3c3a48a6f079529d613e85e70422083c03f8155103a268c463814d0b4608f40b588cb0c422334539c4ff0a9a29c62e488f111f529be2cd84be94db0eac2e789bf079529ae03f8210878317ec2f383c114d3268c4634a6592fa12721e0c50b14ca0f02533c61f1181299604589d58bf608421e0c3c112db05344b6490b87360cc416a890b0de90f0617989d50c7e1cec2f383c1119a179c51e861f1002230422a8a638736127252ec08b04251de651e88008c9b098c1684631818a08f21e0c2f30bce228c4f6835f10ea1f0c45085db147a20042e487850f0e193431f87790e1e1d24318814d042626f4045881d079a0f440a8814f0b36167c1d68a5d0781298612382430fc620d449488cf147a17b42f585ab0b46082c05d823b0112297e09280f88c67053410946318e921c3c4ea84c10126166c25484ab000e0f2431884510c661bfe37f834e94bb152447949d58e1e1d244ea493392661c3a52dc3ab0791296625384bc86fb288440041c586fa071251dc5e90bce16a42d184ef147613d252bc52114ab10942ec4a5385e6142c2614a518b460a1c144823b1069293e22a8a48949b129c2a684be93ab27542604a4b85e6277a524c2f307a1291e0f882d6948b16a4521c51f09992906060823a9477078c2bd4a2d8a2a1332514c5070b9d1c062ac84cc8c6b0d3c31a8700833b076c0ce4a1f8ba2033c340c78f0e861a02506c23d047202a414380cf059a281e485867c924f04cc49349e5818208f24e9c4b10b7e0c6428984f49353117c4d449d18ad211e42c883e70ed61c663cd871893970aa412d46d58cc61d9c36a49c981420f7a4d4c3b507bd267614a82ce93370ed41ec453d8a7a16ba37dc16b09e118ae31586fb069d0f062d083c10979263e2b484790c2523ee25384be8e2307d437ec3a10b251abe18f851b063514b603482d48a4f149c29684bc824f049c223848e8d5b0eac1f446a7865a01ac1944695894e138a349c5e104a51a3e2cc86108d0b1e2c3884647853a08a2322c243143d18be1d483f6804b0c14265400581020842000c025000a003c005806b00021f3451e8a070f890d362b4858a832f170c11d419586320ff2000c025000a00040ca89590fad065601280050012002c032834d001e000451e825f0faa1f1413382630d0a1f1c3e587db02aa17b410a80830102096c12e81970332018c47d812d0c0a11242ae835c809b1bf41a74001804a0014004800b069a000407f83ce804f0554006c09f0429000634986450d5e1a3c31f86db004a00140118009001600340328069069a009c3e8800f00d602a432387e10faa013c026800300020b5c1698243050e02cc3e4866f0476274431785a30b7a018c35387e3051e1f2c0ca80f50f8e09bc12d46478a421ab43eb841912ae17642d885b70fc61f2414a8a3d04be0b4c3e286e101fe191c34a46ad8a420efc51683cf947a1f12002c34d0152009c005800f0012008c0028a1713a628ac1e7468593b6115451d43cf939626644cd83cf13921a121e7c99d1452283407f4005869a02a4035802700ca002c0078009004600145158a17058a1fbc07f86910c861c441e7887b014a26b406c80dd023e105c0a043cf93ca277c43f887d0816266a002ca1700090b7e141821083631c3c143863f0db60b4a002ca2b1352103c21080230152266416f834d00d601a40128051009a0034005800f0012001400083cf0fea1fe43fb89df142a1c3c38882430c7e190c46780b30e761ab413982810cde126c24e87e90fca18bc219845303621bf44c743cf881e108407f868f0d2218fc32186db0e761c4452088a7114a126c1e782d308f2090c14388af105216f411d4a4193ca28a251fc243142928ee5068100946f11e430849d182ce08da16fc34d015201a401380650016003c004802305be03ec51b49918146084216fc0a905be274c4e888f510c10b7e05482df13222214467825f01fe1a3c31f86db01520f3c1698287043a208c500c5b70475264616280a905be28044c88a2b01fe1a443218711133610841e88455117d28ae12f88ce94032664212852113ee28aa4ddc2b704750ad60b382b5046d10d630f885a879f26ec07f4195836206e42958194869b009421a80a901c60d343e28069001a002450087d7079e1c3c388863f0c861b6c3568a2104be09c413f827b0f961f1c3e68a3b036128f61418a21813e0842500c957014e288221aca17086910ee14382d2886b008c032802700d602a41a68a37004a01343f789990fea0f3c387863f0e7610ec21a82430d0b23d43f5443581520004059866f0c5e1a14074843514021fe251bc2df142f0a0c46742df8fe61fbc3ff84250a42266416f8a2a93db17a42f5835c886b10e421a8498933b1fac4ce87f8887727b41e7c34d004a0134005800f0002277c05a866f0c5e1a14074843b086a0f3a4f5c16700c5056e0ad855b099927063cb868e869b009c012800d001e0d343e889eb09f6146c28f85210fbe1f744e087e09413097c13388ef0f8d27ae1a6802500d627ac50487e100d201940118a17048628dc3e44a3b849e0b4a51bc2c5015228dc11b817f0302076451cc1550405) (ReplayFast.packedGroup 6 0x209c1ae4b0b91fe2bf2584c3ab160f033c1f487190cf12c164f784be960712fc580c9f10b192ba6574859095ff1d043ba4afd811e11541e54afb8bc228da57cc4b10a22133257bc5e115c12bd627784f503c615ea579c60d127a0f9a578c44d08a61c0a577c5e1051e0b3c576c79915c12bae1ce839313c52ba63ba874109392b9e2b2804c95cb12c437b87230b2616442a18561099613bc1758ae3861e0ca2570c5690c1d2b7e32086ed06292b7625384e493c711d423e8982895f278c1fe414b831612bc0a54adb8c4218644314a2390aa0d724dac54d14a525061cb8982921311c418783f48f370534107479786621e561e3849c8f2711c424b478b8e62120a3c1c62108691e060c389088eff1c3439c83d1093a0bac1c883448efb0e0c33383168ef707c42c947738ec61f9413087e88ee314443b2c4b10613133c266837906111d8e1318267100915de2dc857709dd0ad631e873681eb027405d80f501b20ad4018806285c307f417047618bee11223afc3f507ee16fc18e475d896616ba1bdc37b06f20f7a3abc5f701ee096a3a1c4a912490ec623a84790e0618d41d8863b0e6b12ac49240f5876e02e407a808889e713cc2d284f68e6717044a0472b8716288a357c38b0d5d1b5e1c589b4863f0e2c18f431b87160c6a18ec38b06390c5e1c18316862b0e0c18a431387060c4a18bc2e5062d0c56172831486270b9418946b78dae1ada345c6d70d1519de36b86768cdb1b5c33640598e6a0162003c735000d195639a86548e4b1cd439946ef8e6a1bba350c7830d4119c63c186708cd71e0c33546ed8f061bb2026c795009918b63ca862c8dd31e5437446cf8f2a1b3a32cc7950cb119263c986488dcb1e4c395411d8dca047200cc6e500311ac637286b08e0b1e2c38246378f1618da37ac78b0de91ace3cb86b28ccb1e5c332465d8f2e1972365c7970d951c7e3a1871e8df31d0c37c46698ee619a21b8c77306e107563b981d480df1dcc03747238ee61dc2385c7730ead1bde3b986f68d371e6c34d46618f3619820a5c79b029516863bf85a08e0f1e042d047058efa1682359c77b0b4114ce3b085328d371d7429946998eca14ca334c7630a6519963af8532887b1c9421e46618e4610f21d8c70b07610dc638383708cbb1c141b841d58d6607520a5c69b0295047634c811c80df19a403740598cca0162324c65d00b1190633080588033192400c46378c820062003c637000d29fe00e8a7e95070ba454147898a1e1e2256cc26714a1193e00d864e91f713fc47d4647840a191a4c9c0371325058e00f8162816700740594165803e05921d8c2e707610bfe17182fe8aeb0e1c2ba4487870a121a241c385090512161c2848485fb0b8c17e402f803600ba016c01b00590c5e0108316862b008418a431380420c4a1d1c381074502de00e80b6816b007405a43a787120e9a2bcc38f0af1123e1c6848e8af70e3c2bd448d871a1232093c38d024d2b5e2b4869495ab2124283883a95a7055c4234a858b7e0c642774981875602bc1f4466386322a12221c44300b10a9e33182a6869f0d3c4c0872c8c5b18b40034ad188e2185a567c78d120a130a366c6e50d991b263cd86c8959b031411d49258f362492565c95b0f092b262e180c704752b1e06083f4958b00dc0704ac383320962560c5030b912afe18c885e957b17d429c8258957714342e74ab9890211fc4c14ab785e612f21e2c3c507911d9e24a832307cd1b562df894e87f7055c26943f587ea169c1fd46638daa0162221c7670cc51106220844304b52ad6422884d08f2210a4dfc3ab137e17321e2c59b078a1302559c3ab079527ae11d8239017e27aa558c0bb01b12abe1578238955b140c287888295570a1c2b0860e929315844a442af85620abc03149f3840227ca554c2bb057a018a553c7190f092a961d583ea95470e6c2c94aa1896213ba54fc035030118a63c98629000d2a7628485c8953705ac01b81808ca71e0c32949bf937e0f224f0c0af07d2125c38dc9e10e352a661fc83fb0772123a381c703069d2a5e1388a20952b09bc10a4a938a861812548c3b308020f6a4fdc23d047607844fd4a8f846e05c410949e38b5a13e23c4c39b0ba2278c3c44a8d8e7a1272545c27b04192a261d582f3079a1d3425e4a87884a1484542c03706812a0e25684af11e5245e1208289040a0b3448b8a7a9503165c1e54a7f8156242253ec15d047929661798a5894f702bc1144a798622139235ac1f70d6a01624e4c0a1115d19f63c5867c9203179c45185e9078222bc48089ed0b560c1c4e4468381420f6a325c64b0d0529de12386e28cbf197c02c4a51848e29ba4eac3110e2f129c270470f850618fe05382108783179c38788630782221c2f6884d0b4618fc466852113aa28f42ec808b100217ec30f840d04c6083c46088b902aa11541d5881d00fe0f2c0f88a510e2e291648182d28c7f179c45189ed0782221c522863f118d29162ac815914890036141800c92db08f4487c07f042518fe487896d0c7d29be0f886e294c31e142e64a0d829a24a2487c5e70e1e2984431463f8a1218fa3a4c16b14191bee48785cc8c8705ac11c463f8bce17443c387890c7e190c3a486dd0ede1bec2a68a6e94eb027c40046fb8bce1c3c43183c1110e17b442688fb1196146c37d8a6f93ea207237dc5a90b46))) (q (q (ReplayFast.packedGroup 6 0x11c455a893507ea2104063823902ba14740b3884700c630e425382f300ca278c27185450ea627bc5d74c0d8ad20e6c14b829909f61ebc41c883d185e18342ee85df167e260c61c8c0c967f07d459f849a9863186430f8621106e088c2ec84fb109a21143d78839107a1464290851d109220ec4238569094e0e6c6168c3703ea07b461c8c3b0f461e843a0870b0e46138c2c5815d0a8a30c44f182eb05e61254420844b187b0ecc1ec4c3b8ad22b8430985dd13c530e61cd84a70a960bbc1a689f1097930de41d839b0ad216443bb8c3592060b52619c5df130523b617783288eb7186430f8621106e088c2ec85190c32188441b861f044617642908619109a21242b48621106e0a5430f82230bb213ec422883b063a0e6c616875b11da24d42388613185f262424d475b8ad21d6c3aa86c30f3e2b84309859908e208a405483f491db210441d839b185e15a414a84fb0f5e20e441e88e509c6057428e884705e630c457086130b32165c2ee847107ea02a411486bb0d7e245447f86f70db223b419884530a5a278a618c79d0f461e844f786f90e4613041988591029a008c0f38178985f129c6064c2d909a15a44228843156a263c18887a30f421c7c38583e71857166c2704c298a321762613c4b50b5d309622f83da944f148418e49418bbe183226ec3a11281088e42685b70b6616d436b85d30baa207c4248843156a0a54422898f0f4a1b0c3d1871f18461f2c3d087230e1615a44718223044e13741f3859b07561384420850509fa20ec4238305150d13760ae831109ba20ec01b834303020e440f38590844715a42cc859d0b3e088c57984e3062213f441d8847006e05641a18a2700f6060a611c0af14f6167c1f44c2193122f4a60fc3e90b2e28da60ec1f1183727d44024c1992e6263a60bc54d0b19305647f83ca982713843ac87550e3e1e7c1f38c118b2e2f4a4e7c39b011e11544e74c0f8e9a0f22606c51d108d302e28c884898130eac1df88ec980f148441d4aff88aa0e6c57f4c058ee62942601c8e514fd30061d985ae95ff127457f859297ff1bdc39f4bfd8e66207a5fdc3db06ee0c2a5fcc83f12712fde25884f497eb02a4238875e97e714842ec4bf185a6164c5f7c7230dbd24d62da84031269076e0ed819a97db03bc12d4bcd94f62f344c04beb862211e4270849b0e821d62544c2f3094e0c4454489df0e1a1c4c3a886f709c22fa62be832884df0554137820e97cf280411e828702ba0b54271870b0dbd044e081810902262f9602286590cbd2f8e1898be18dda1bfa4e7c9cf14912f7e2cc860e97bb081c3164bdb8b3e0f9a5ecc27b0fd12f5e30689730b152f5633e873c97a711e43064bd1897a166c1e44bcf972e0842295c25304aa14ac074868b0e052f3638f86c09317262c24a4bcb94421f925e4c5b70bb12f1e06283bb14392f1613f8a20978703940814bc1853a081457d894314f52efe342874b098612f40a6859b041a2ef604583cc96ab039c5aa4bbb959617325dcc09f0ff92ede42389d310752ed608c8496976719dc39b4bb1841212ac3594baf895212f25d6c56f09c10a6e10280ab05352eae2cd84e49753057411c4ba78122241a5d2c6ff0956241a5d1c7a90fda260a5a5c04d16f22d2c4c14ba1853a183a2b8c5710c1d2e7e3e1887513052e762b2860e973709ec13c87e49733044412a4b97813e1fe25cac381070a12525c9c2e705c60f225c8c381070e162a5c7c89510de1ef44c14b8d921a0b3a5c5c3b90b5d2e2601580d4832b16fc0ca4b878ac613825c2c26114a115d647d8b310ae90a6e14d822896932cc45a4854b00992e0e2de82b304712e062de82b304752dfe238861096fb222c1ae4b7b815208ea5bcc2a50546197a5bbc117143d27b63ea89ec95cf164c57383a10cbd116e1b2845a96eb113424b4b73803a006c0694b7184fa0a0c3f54b6f88ee125a5b6c61d0c4623024d3c9a710c52dae1c083870b212da61b1836107a12d9e14082830fc91cd6381862b0c761b9c104873505fd2d961c0838509351ca61cb845309290d961e583650799116e31a872908b51c9e5ab864908861c9c39884830756277c1e5836508b52d8e1f284e08cc30eb4073845116ae19825b0cb5709052d7e17382e307992d762ad860496b7144c0674b598232033a5abc3ad08660f2a5aac3ad089a11d433045138bc204642894b53870e0e143064b5185ce0ba44924b4f8bc211f42894ae78b2616341cb8ae6969b178414f8b4b8ada183a5a4cb3109860bdc0264b478ac213c2382c7050f3d2c26057847916111a8e2f08289040a0b4436c89150d92256c32382270d2609545a086110c1e02ac0e88145087203a40b286a30d112d162a586fe96870a3c3084b41851e2bda574c45507362ba259fcaff0b212cee20f8b3a967b0a1c50042db847208f416d8a6a9673145c59c4b3b8a2e176259cc40d0bb12cde2b4860c966b126c599c5850c252cc62a284a9097d2cbe1d6844d0795144e150861086070c0c28984ca965b129425f4b2b81c611c42244b2992e61632593c28705a92c962f485530c092c8e0c281b696430a3c3264b19917a2c6445a4b1f8fca205458c8812963b11441e54b1b87e208f2204c85b0812216258cc3ab15f92c5e2d885b710692c5600e801b01a12c4e14b82990c812c462f0828f146d2c3e29a8578961b) (ReplayFast.packedGroup 6 0xb7c1eac9e710090c9625885d70c3213bc57a8535064a132c1ea85ae85bf142c16f43c3907e09045fe43af86360fc420887cb0482207c195c16b04790c9625883550aa623f216fc621106e07c430f8845073618642a685930ede1dd43a082df10822bfc17987e905062efa16fc84508062ad424d40438c92195c021423f857e08ea111c4fb0b4a16cc42484fd108e051e0ac8946818f18644268621106e187c42280c7028e0cac1118325053211f411f849b0b121d6c36c82d4847f1ce43a2895b1206184c2c182d48447051c06385d70c3e188441b861904462134422839705be2ad4206840310762104285850508a6211c424849d09621e5c3a2823f100a240c0f882d485bf187c42283970936051c06385d70c3e188441b86190446213439c891512b60b7c4208403083220ec18d850b0a0a211c42484b1078613d216fc73b11fe1ce44ad8147018e175c30f8621106e1864111884d108a0ebc42183ab0de60d9441d808b084a1f2c57e82df0fd10ebe206883b0a16141437988471092165c258823f0c210cae0a380c70bae187c31088370c32088c4268845086211d4195849b0e721cec1d788ff10861034201883b1082142c282844d075a211c42483c909622fe417584ca875f0ebc23a85df0e32256c1f48a3701520a1c14a823b103d0cae23a839b0eb620ec39c841916ea2102192c147018e187c31088370c32088c4268845064a20ec212840d08321f2c4218ab510820cac2b4858f0bba2f4c3d287a312061c7c3a086ad1302126c054881f0b122c9c11d458f8f5e20e441e858f0d5a2604054881f0bf2126c39c895b167a263a2fcc7af107220f43ad84dd0db22ffa195c83b08322104206884307561ebc41c883d06561bfc37683150bf2163e390871912061ce45ff84dd09350cae2ee856517a62bcc3d287a3062a240c3a086ed17fe126c1d08640864b051c06385d70c3e188441b861904462134422839b0a161414423884909620c942ee856506561e5c40281f10b1e1dac4ad8bd3108608fc3ca47978ab6301a3cac2d517de163a195c5430a8e2be40ab8804864b212442384b1108a0e6c190884d0f5e20e441e86ff009a1bb43cb8ab508f2104420183170f96210411f832b13c615b40f68bff064a1b7a195c39b03ea00ac16a86dd0dc219f437a874101aa1e54195423f850e0a5440f816b047e0fc427a4797908e12c43d7883d0f2e197c0fa849b0e721d1448a895b12060f0c16a84f5050e0a5418d881f07e208fa3cbc847052e15b40f686130f420c96391858f0a86056457c4147818e175c30f8621106e1864111884d108a051c19246f388a60bb4394866792ee0f22192c7af107220f4192839b07420e5c41d8425081a10643e5884310820eac3ad86d90e722ffc24b844d0f2e199c49d879f0de60a6459982d48de71bcc4c183150bba15945794667907610344218419108210943e587af107a17e43568315015a199a3cbc7af107220f42b487970f461e8438f870b13021ab440f80a9015a260c2568a7d09c51e5e2b4898f17a60a642ee89828eb70e6c41d840d1086106442084250f960e5c1d087af107220f438c895b0bf21ab405686f3062a15a44c78bd3052e1cfe2ee8c328de71bc4376863d162615b4309432589361ce439e89150e32256c37a83250ac215a442483c309e213cc258830f108e17e441d831b0652100c17988408bf3103420c884310820fee1d583e6878705740b5881f052a1a3c113432589361d144818bff0e7e1c8c39e86f50c961ce44ad87510eb6184c2c88287052a0a640f381f1103e20141fd8023064a20ec21287cb01a602a450043258b161ebc41c883d06620bac1b383250786210442384030a8a210c4c185df17a50fee0c0818302ba05ac0ab88490d2a211a192c2eb05e60f0c4234147818e175c30f8621106e18641118ab50822103420187cb107621040a382eb05e6211c19288490962132c5fc85f917150c96179884705da0bac41e88390f5e187c4228619109a188441b890b15ca0e6c1e1876b0eee1e5c3a88903064a2ffc27084ad13c50f0e2c8858b03e2150c1fd8804828f20f441c87af0c3e211430c884d018e2ad4206883b08062104310883708221f2c11185d712162b941cd847508fa2d140a386f7120a1c8c19885910046079c0f881ed0306201432f814d02ae2d24423414787361ebc41c883d0dbe1cfc3d08bff093a190432f84530d42013461d85dd095a0a1c14a881f0de60cc4011814709c61d443b585910b16079c0f8854515a6060a0a3c67f02ba058c11f8147015216841e180ce8de712b437986f50ea21dbc27185910b1605740f381f10a8a05ec569cad31009302e3a886f2968b20f441c87af15ca0e6c23e847910922d1436f873f093a114c5ff877d13c60ca437a876f0b22162c0f885430a8a20144238c0782ae2be25ffc29703da0b525a2c6f70e460ca42c881ed0ef92b961cd847d08f215a42b685650efa278c22982ed093a2ffc194490b873607d401587970b2215a4305884905aa242c36f82f315ca211a3cbc7770ede1dd432586f50e821e5c06a40c78c3e188441b8619044617640638c06967f15145a2475b87422cfa063c6190c3e188441b82230bb2302c1908619109a188441b8c31052e0a1c3ad881f0c3e088c2ec84fb108a20fc3d78839107a13542b4831d181a)) (q (ReplayFast.packedGroup 6 0x2c5c460841f17e506c61d58241058a0b2c1908c9b162e31ec127820f0422055440e809f00fe20045008afd04ce06c2127c8a104be09cc1418281018e200462a881d011e11544658ca3050e0a34145823b0152093c34889c10cfa1a1439d80cd07a212740078c90849f1f0c45081030212039c1278251007a010401f8b9f0c9e2a0c2b185470cd219fc0664ca387560b4c58586da99370b2c64d8c6d1943097c13980c71622327e147898c98db16dc107821102b231b464e832518aa2ee264ec09f0ff531b623c8c6c993711e41208c6d192d32662f6827304b5325e51e87e6992b28843f341478b4a051a382c5e1162208143824c6d88aa31b2649c25f14413246035864e991f090462f8905105531b624b87390e761c6447f86ad01962aca165c52118da2f2420f85b7120a0b2c0aa815914fa079c19c8621190a32246458c7d191a0c943c181f11029323642c81f110250c961d5832498fb31f40f88ada98fb186440e432588f231f42b4815d0649322e42b81f11021322642f81f11031321642e81f1102d2abe0c08035155d31f62b48c6518d21d54054879f04760a1c4c743398a4216dc2ec816b03020ce429e84f298db31b4165815518c231f464384191909321e3108856990b14842ec85a719071a0c640c0a112b931fe14e8af698fb0b2c0aa8c6d0a4231f463085d90b6a278263ec2cb02aa31b42068c6113c31e0c31088590756188456d882108f228f44f087ea98c309046304c7b90c6090441a4c798a8231de0ee819a98eb14e40cd43af88f20eba636cc6d05952de65bc865f08fa1842637c4a709fa12fa636c6210f9a07c40aa87c69217242c24b421d88f21c644ad86ad043a28da165c2cb0c421f340f889bd0f8d2cf62f08bf8859731b453e852103ce05ec0ae8c6f0c42176420f8905041e084c4de82730506031c2f0807f0596215c42c878316e211e4638845510422cf45fc42cb859607c44088813102a1f9423c8c7388aa2fe2638c0af053a319c4a18a3698df1864310886303e226f440e4c6d8b6231b458b82410cea218a636cc6d0482083c2db81f10502200a636c5b50b6e079c290817b02ba18844108859041e02bc6368491086931b62da88590b66217c2d2885b18d22174635c5ff0999278622a89e098d311e42b48c650eb21d5438f879f182330441f44c67840a0a741174c65894e13f42714c6383e21f1a630c1f11005317e2db85b5105609043ec4c5d8a4200dc0c1458589ba161434d4c5b84e609f4425828f10c131662de85c3119a315e23c88b68c2b05ec03a817e8a7b08e40f28615047a021c62b853d0af5315e25a82390c2a15ea58dc16b1636274262ac16b047208f409485190bb2031416d86191852060462b89d118aa251a62bc339063531560b5823d18a701fc628c273042130a60b58239047a04a40ec807f042209cc15f46678cce1252609c5b318512bce1888479182616542cd8af29273227c49c44f78b7e146c18c84f6989f099412a4c4d879a312e2cd84bc9893113c23a8496974b12a45d24c4781762662622c0c10b8610144ba4629889e11d424a42fd8c521b9c17e4c4391e212fa090c0e102420372620c16b0b8208e25dbc16b176d30fe12f88ef0ee530e612f80c71096083c0ac8509108d2ede063884b0a1e14245db4c3780d201ac2c94c3380d6126a4e3c9c711f530c620185d8985b079c0c04c1f8766100c1ed4a278a32289a60ec79905a1305635c8a7a967316cc59c4c0d84f62882603c64b0f492ff62cf83ea97f318444c48496887f0ecc20185b5126a25d428b812b07b610fc2474beb815e0c445524b299652183a5dfc79d13de12f2068c0d1171702443164b4595c215a45944b338ad2256c5e94b278b6a2412574c95b15c12b962d985110bb120e62b488388e371c6c24a4ad788f611cc4c14ad38e161c4a54cc0a9047929f629084190bb128ee2b68565130527561cd85050699246e48d82d293a3146427b49478c2a079415f493f818a2482485cc150e7524162068bf290732b844aa84e68ecf1d043b383c88e371c6c1f3471789fa15a438b479789fa2b5a3bac56913a91d6e2db8bf28de705344b745f98486172a2c7c33d05d612f22c1c39b0935145e03f83f888631b0c3a243f195c2165427043c38b0a13742ee860e85bf1b0435e871f0f3e307a111c97d0935031e30c884d0c4220dc30f80c705be16dc2d985b50dae174c2ea8223103e212455a83f104820a542b4861310761f2c3d0803713ce1c8c1a18805072207c42c842df818e18644268621106e187c42282df10920f0c27d843110760c741cd83f10a2e207c12082950f96147442383d50ad207c42a685910ed61db44ad89ef0c26296423889351081145e30f8621106e186406382df10920f0c218883b07e20c742eb883f018a0fd454c812d159110c629083c385be21242ec83c31076141430c884d0ad2031c31088370c3e211451e87e907e2100c4208c1d15d10fc62828845073621342b48843185a0c445f582cb0b3627421e1c6190c3e2114212840d08321f2c4218ab510820eac51e87e9075f115457e8977092d0c9611c823d050e02a449f861285bf031c30c8621106e0b7c41d85170bb210943e582410786207c19c816b030208e411e81d902520afa16fc621106e18640638c290bae0c841d783c30f9620fc51d8325108e) (ReplayFast.packedGroup 6 0x242a5b6c0fb18092d561718cae95d70e14575453d8b8214f251dc387147513761c084dc95af0e1456b4ab9870a2ae2330c5e50cc1278e1c289e295eb0e1457a4b3b8bc231c217ec2e305f92a262828a88966722845cf4b178fe22e8a584c24116111dd627e877495ab17945aa414b8412052a07bc5f701ed29662808a5895a716f459941478192051a4e8c5b313a10c0e258830294d316cc59d477d80421df24d3c5b718b118c62e18630927f170c49f495996da269a2bbc4b50aed212e407835c8e2720fc1ae4625913e0d722d8cad50b4b031c425427b875a18ec378870306262e1a0d8c27b0b622b4c431871312b222bc2da88b90b4a03242d988cb162e18940d8888718da09f453446258b622b4c4318959115e16d445c85a5162e0eac60688010c4a23044ae893392662bf2585c27d10c509ee2d88ad310c616944ac88af0116023c108827b10012b4e58b85a5048216c44ac88af0b6a22e405783ab147a200404780cf0c3e19ec58588c08e2716c42db8b170b6a22e42d2814d041e084c04580af019209f41398863028e21341028289182a033a2e9c07f01bd16962e985a48bab129c1d5831105e6139456983cc8b4b17542d887e312b21b5c3898c1f041e2f8c2d28c6a983f1c4c2d887e30baa256436b815917c700dc4f447138b621f8c2ea85b51172256445785b31196221c389814d17c60c441d584a70a020bcc26087470e9e1c6437c871507d60cb41e680a90046022c06e47138b6216d445c8959115e221c2d988cb06220eac109808b1832231c28082f3079a1c3438987510dee2b74196815d004605fa60cc5a506112fde0ae8adc92bb02bc067495992ae16c44ac85b511722c5c140827d04e62074431884d0baa07c448b87e3014a169c4ae83da97c705644634a07940e033a57cc8a306b92b264408783116516162c38584955f22b41d988b68eaf129c28084be81ef03dc1ad875718ee0972155c25d0556066a546c7190ea230ac1f549dd82d617045644201855208e20fdc5c113ba08040fd8a8c93bb05ac28d8aaf13b92bd623c847517c52abe2d2816b0a362aba579c54d03d61632564c51517ed1d563aa879f15ed2476252859b123a133a47ec4b109de2bd41aa853511f92a361578ac900c5262e23c85828f0714142b48af28e9b12940ae84f4828f086c30c8c6113ea201c10d8c190f060e6c30c8c7b1042051c653850b0a9a1d34300827316e2031c2f0829d1316320c0508c1f191e11e46178a369317115464d8a8c8e9b08441078a2112ae022c0a68cb71906293c3a68a52828f086c60c839b0c3e186463d851d02b2051c006820f0426176465b85ff04e6028403f808315f2031c6418429063a328c2f0845507fa15a4238898a98c331ec60c8241192a187c6438c97193e329c28589f518c2200c2a682671971327e107825f0bfe0a041398af918c2031c6518c9f16813256120815902aa329c63088030a16153464a8cb90c3e321a65cc24118f62fc41478c97018e2bfc1398957190530c62da8c30996f1f9c12087ea95bb140456e4cb586160f7a659c3b707bd32c60628a0099530eec062823d047602240b38125057d2dfe5bf83fc8c2b18546544b1b8b6e2c6c2ec439d873a127253cc501094e29e210fc21f09c9325612f8267192932be17782f511e531b6253850105e62fac63684c0995b21543ea8241104d32ae23c8a370b2e0f9a065c31105e6140425380ca995300e40bf40cb819613923acc23d025208e2065c7530eb223fc38f89df01962a92653c85d048220ba652cbb90421328e42f82411061326e3a5868505e6023c626470787d61c7c38345338ac6063c2994c8f90b209044154c87905a090442d4c839052090442b4c6d8e3e1d3a5f8c39b17e131a6045821097f72fec1ee4c5f814e084a582c76d0b2a2c1260cc8510482208a5d5c17b0c2a080a599c167057608e2581c08b0c6527865d583ea929305ac2788239047a04a44a3490b86322a144a483f28ae705140b14297852e15cc30742cb818628c210dcb2703621f6416586190fc6187c3ed84790436084404f87c501161f6c3ec80a10fae0eac21ac4551215086e13e8ca10f9906c60d88adb0a42086c5e4841f0b6e29f40d88b270c42216442b885b18da11e42db8b7104e6115462a80c7092e217c2f08b330e71086e0d8821b15b50946510846e843706c4593821b14fa2784643421b83620944165862113ea148459385b310b2217c40380af0ad210d40a3885d09fa31a42a6821b1832163219cc29d15f50946310882083632c9c16582410362094419c85a70b6e20a420c8c82867329f45f98829083e229c19c88ab0c3222bc650820f02aa20442b4814d02b222a425384fd0a9a2c0a614c9f1097d243e0ac890e86730b1419c86191851094662f8a7d114906c659382cb0362317c64782510c32326c45c42518422083c0a6815902aa22cc409807f1442153450087f718aa0a1c13382511169326e12f8273018e31542f0828f15da22d20d8c61903612a0e03f823a8cff09c4108424f829a056463788ba8363090416581b1049e19fc12f8a8317e6107c139882d018e31542f0828f192322f4576caed05a52a0e1208a828cff19fc541c5b70c3e20b233fcbf3083e20b41078211029a05640aa8b9711762054133807f0a9a315450088bd050e094648d8c6e849f)))) (q (q (ReplayFast.packedGroup 6 0x17630f88928073223c30f889307160e345938879010a135449f83bb0c422c9c2da838b00c201741c683f30bae00e40b68181147205fa042c39b0faa0e2c1c6888f126a222c31088550b6a31b41c7889b15421c4c4e88519112e209c656815d09de0bcc28582950b5a0ff4054822d17461afc360891500561bdc3a086d90652160c5ff847d0ef90126024889f010a20fc0cd889b0e2618841abc5ed18da181c030805f058209bc13984c88337012444f8c6d0ad2021441f878d0e461e3c3a0840d1126066c4478b2710f2188421d88548337012444f8c6d081a224c1ab88270f0a256c4c7829503351036024861f113d0d5e024889f0b6e0d5c660888f0c3e31b4449878314ae21e21abc049113e31b4042883f0c4221542db85690f1a1c8c3c787410f22240c3c2895b0e32219c3da861f11260d5c2ec843b10f2103453e821b111e222c5ff847917a6263c356849b0bba177c08b84dc887717b4282839b0b22162c24e81f10a86112c407835984ea18121abcc6d10ce1ed427d851d0a42225c43c839b0b0616442c5835183ea07b42a2854b13c50216024889f010a066e3108854810b012444f8c6d0bc21e144ad891507160e341c7828f16823364308889b0e26274428c882702ba13bc102822f0b5a02a41fe861f111e11e44494049810a01240cd42db83e209843224251801e193a0cdc35906a227d40cd883f0bda09cc302820f02b2157a0cdc85513ea203c0f887911206098416d4049810a21543c889030f0a256c1ab83510092066c41f89f5101e07c41308645104e10ec451861b0c02094221dc83f10aa018402f860716820afc620889a8337335c0cf82730bda01841ac82110336070e040825c8093215423587f30bfa01242f68273087501263f9806100ba0d641a8883f04c60b6c0f381f1101e0a0402481c28bfb11ac3f988550bfa20fc13182db03e227d440742db8c8a0b4c16d88268bfb17f4301846b0fe6215421dc9c3101e13240f882670875190e28d8c768bdf0bac19f44af8aca19a2170c1f505ad0b6e143828f198a228a042c085199d0b0e1d0849c8557091453d4085810a181c16d888f00c2017c1ac827d05c20b0c2f6826f0422020415542e187160e3449f42db810a0a1c3c2895b05c2209c154883f15ee226c2e0816b05b50b8602f80850c0e018410b82c30bda0b82042c0850b46187445184af111e0b8613e878f0e821e1c47f821105c2022c6638604895f09f4042878713de16fc44d8503134627d41078897101e053452642e186b20d444d189f50abd04de0548236810b190c4138cdf19a220fc2f788a3095e021413685ed04b21e3c3a0869d111e04dc5c3851b10f2188c4c58892826f09b403083591136066c2b4878f0e821e144ad88670f6a0b84311813711261fcc4c7847917a6312415282a30936177426e469d87160e344904085810a3372257ccd1107e09b42f684af04b7021412d44af8c86209c66885ef1146337c2e3838b071e304444d869d095e2e1c27c851b0b5a188c43c888f0faa1e3c3a087850e320d44449842d073611e424a8981089623dc4454c118f0a190c668883f0bde228c670895b0e3215a466d888f0c46224c23c8c1099c31f5441380af19b6223a668ccdf0c86209c3c2895b122a0e2c1c6838f040a334447a87d5048a29ec114888f01520ff425785ab1136185c57b88a299bf190c3c2891511ea057441383590faa091466f883f0bda09b412c89f503b5336e66d8cdc99bf0814668822699bb17b4136825a99b70e2c1c680851241190e66288a30c86226c2b487850ea208e40ae8c65134a225a34ec38b071e12c428a84ee82a70edc5fd4007800e1a740a94cd98b6606c4570889a99af09bc4074cd58a1217e24b6c15912d9334e18883e68e2705ac28c8b868bdf0d641ab83510e260e341c785ef055a185a257c38b071a0e3c2574cd1853a333e30e88a2999b112c54946778cee2bc2665c5430369332623c86ac998f112c559888b08c6252c4494cc5871a0e3c2f385bd0c2d330e2cb8b3699830e2c1c68411158d26364c68af692f702944bc8213076e25ea65fc3ab08f210d2545c0a315152a862888aa0997b02a41f64cbb8176037265cc0bd07e929062e18a40995f055454a49c382aa270a653c2890c99132603083590336096219dc3df07b6132419d830a9947057c3164c9f82aa083264dc08b192b05341064c59840a3162647c4d502d927de01b89f6938f13fc4e34aa187160e3c2d98aa09907091c1674a7189fe29c263bc16b170d12be2df84ae98e316b41fe49b78a160e6c4db4ac991862b2445d4c6d8c32228a635c39b0b15318608b80ce96032c0463748e781460832087c3ab11cd043623f861080e31044212831a8097043408780710095316614e822698ab0a142ad85eb0c0930be20c88da9857255c4144b018ad22c0260fc4ff0b91305628685f785e63132079c5f701e6096a602c2ab04b52f9e2218673016d2f8e051867e8d731ae41144ba381a61ae41164b9f8766145c5fd4b4782ba2d1a3b0c0f30ec12d4601880d887632d441d843c387020f0a351c2410d4523f62d988fc96db067c5b64af585ca2bd258dc519163517c62e08c548bdf17cc2f785f10e252e1e1c5838f09e50ec61c283b096a716dc5f3473585c61cd25a5cb53169516161c085848e4f0e14393490b8b7e) (q (ReplayFast.packedGroup 6 0x5340ac88bb135617243c287870ea227bc56e89ff02ba0bac11b8a1704e626a452f42338c5a1a7c0b1412f92b6180a04bc0bb012e218444f885f0cda216423c85fd0136106c42b83ab08f2085c064812f0fd6115424b87390e7a2a8438c89510d5a173408b8249016618e4363412f806e036409a8be3025e1c141198287155117f642c886110a2109c2838311173202942e482130f0a056438c875110ba0f9c56e859702ba17f4308466d913e217c2e18405081e08ec42b831d10a20a1c5e385070fd6172422a87850f0e256c47f8a6707960f2404582f31232217204bc0bb012d16c63a0878e812f227c04b85b11366265423c8a170ffe257c39c895b162227c42d245b191920c744428127116e109c23c8311077e0294108821302aa206c4d580e3142e28e41398c5b0b4a2bec2f087a50f461b3438f8bdb189d049e04d8126812f227c2d88097083600dc33688ab116a11e43ab85c909f627c44248233162230443fe466d8b6219b423c89f1156a29342e484ff125622ca526c78512b62d02336c03708361d5c2e484fb09fe27c4119866d15be293449588a8949b2934608c98912bd2b7e49587fa949b0eac47e8b11086a3044423466d8cda210c52687388467028c09a80d9025e224c382823315bd30460ac8a5c970f05644bfc273041d1d5e3c2878f12b61d044f88a170cda23f4588895f108119b6452895f0fed025e2d8889f0192109c1df80a50422084c12f814d02aa05644bf8a1718222e1c1c2847508f221ac43e881311661fdc1db89ab01c617243c887870d2e27bc4ff875705d60bbc17a854907be1c0c225866d012e040a608c8b50b921e144ad8b1104e621225c3c89f0b62109c052821302b225fc2e485b1084e029410981590f0a1c643a8895b18222e1c143828f046e210c41d884702ba29e2608c5b1084e303e0528c5092ff25fc441850d118525fe28384ff12fd16c644f85c3080a103c11d831d178e16c4603c471127d16c614385b1115621ec28385c90f0a256c30885e112c327c442045b18b621ff422a8bf90bc227c442445b18b621e8c3cf874112a2172428389608b6318442f089f10fd216c45f0c455179327ec2e44bc78146049a301c7190ea20f9c2cb859b0c22180c2724b998a0e28ca5c3c6110bc220ec4218311195504d6018813501b129364ad8a4c96ff1ab45a1caa70b991c16382823695bf0afc0ecc1d903012aa627d85c90f0a256c2b4861295431ce439e871912b625441f3861309b21722533c3a90b2e2dfa526c5e11685292625382f3181e1302519ca330f3d28e63ff841d0fe928c617282e710d611e41f349fb8f1e1d0424b49f79992204a4f9c7fd06221fba4f8c273119d27ae588884693b31e142e449c392a22a72377c6ef0d49263e23c83fa924f0e0c56f492192b61c641728cab10d5243e00e8021154a1ee2484c78f0e821e144ad871908f228dc65589bf092a17742ef831506c22f8247ec7f716221fa21e9c45f08d20f4c447835c91ef1e14451c95b16210f1617989ef11fe0f14524489f82d61704488476787561e743d188ff0e3e1d9a44dc51111f9225e32687991621224e09a838c824f0eec0628089024e24fa295cb990a55223e2f48c2691170cb4353802c817f02fc51848798be62fb2098c13b0262018a433c0bd01b9215609a809901b120fe206838e904f016c0a0475d8eba1a72019c03300c513c627c86af09e1203e2878c6a8fe711842368b0c8fab02a448447b58aa61342199c3db06660f7a3b0c4b10b5d1cce234835c8e27143c28488808e0b059c031469d860e0d72334c31d07e5199e46084671001190e054860382ba17f614382368baf186453345898c3222ba2afc4691445088e11182d089930c642bb41fb8e6e121a0cdc3b3033500e601c81fa887700e44f9435d80720d7207ac03901e90abe01c82ae881b00e4554438f807227aa1c6c03913f50e2e01c8926871300e439940638072018a1b1c3b912710d5e2038bc685bb117c234862480ef01dc03d8180847f0b7411d419b8802236a030c3b90ec1017e07489d9016d01764088b5d1151012624b8363093500e60248039113e17342e48ac10a1e226c43c8643104e091412187d511ea215201cc05d007231b431088550c0e0e2c030805f071e11e411f889b15421c4c2d9851909de225c41382c1094a16a41ab87d503360dfc43c888b07360bcc1d586670e0a115441f87f304ef09dc5f64357847e226c3898827007202bc1ab437f8a3216cc4bc43578c422154636823f11361c4c413829507160e3c4e8815d00720b7c1ab8c67107d0b7e23c82de847f00e4310885518da0e2c1c4878310f214840cd87d5043608fc445841906862f240118827015e0a540698c07131d08fe310885518da00e43c1887903361f5410d856908f2219c3da837f07560e34206898f047e1e943d187a10a86240c38f87410e160b545ff83e90936125c0368589015a113432084dd0d42177425686690ae6138a206cc6d0c42215401c878310f2066c3ea838d104e16dc14383250476243c44b423f98da188442a80390f0621e40cd87d5071a209c2db83ab043611e4303806100be263c3d287a312061c7c3a082d107d2125c12f80a9089618142f6823e871b11e414a8981127a263a0cdc521084a27da01cc38b071a223c01c84111971021652c89f10b15) (ReplayFast.packedGroup 6 0x136e467839d00de31ac208842510b2214423c827316e220dc22a8a730ece2bea1b9c0370a422a1c1a18373074f0e9c02d816d00ed0e76467825f18d60a54037839d09b6304c636843504e60a0423c80c7102622d40f8898c8bb307c42afc54d1689136e14a845504be10442128435050211e44098c2710f90e76467806f073a0a0c3fb8b6703e232821cec06f119e0e7460985b5164e17644b184fb05061fbc3fe87fb0d8e2d9a1cec411084a01c4141827316ce1fbc3fb88fd0f461e8438f87230abe226c3fd83998a1615341cd877a85f31fbc59387f680df01bc42b8c6b115a090c14a88cf050609cc3fa8841045f284c326406f873a31ac04b806f10c2233c5b8827308aa20dc2f0829d1212233c1398837040a0a74140880716e2115442c82f90f0a172427d850f10a200dc1cc815d09b608bc05480dd01161dfa26dc50f10a213ec2f086bd0f3e183c2b084db0a12217226dc1590306075c647885f09622a121ccc03709f6264c42e89e909fe2afa17cc859040a0a742f0825f0f62213c42980c9122a1b244ad8ad50d262d3c30781870316063c1cc873b0e7a23fc4a885c909b6319c05a866f0c5a013404982f913b5136e2b0815d09b6217c2df84f7129e2144286885c87332d3c42c829d0bc211543d8884f10a603243af8c67016a19bc339804d08860e6424e475f8c1e158430887b1109e05743af885109ee2b8442f475f88aa2bac24e406f873a31ac0378243147a233c3ff82730ebe1692625c20b10cd1d7e2f08455052a2fe423884790ebe22da037c2950192233c12f828304e60a0465d889d10e61f043ff85a51036081444b864d0db21b7c48a86c912b62b543238693169e061c0c5818f016a19bc339804d0c5a110c0208399000207bc037499588fa125a1e1c2d5093a072c1e143c585aa01b424e439d98d60e7442b88ad052a090c467828304e61fd442088970c9a229436e840f12a221ec28785d0873b31ac1ce8861119e2dc41398455106e265414083c5100d265614e85e110b2242623c8bf8878b103c428890904be2dc41398455106e0a74102892b10ba0bcc28685c90f0a1e1c36488ff13de0f1434983c9034e312a484c9a3121221743c3897d8a1a1722484c8ff14421fac22a89a310ba1434527808b192a0f121cec9e718d60a541ce8243103628f43ff8455119e09cc2d285e11212315c5fc4909947a1ffc1338455052a103c6138884873b31ac14a839d084e0c844848995103611e451e87ff181625f44af4909852a17343c889031212204c50b8c0b0fed24262e6878512b61c6448a829508f224244c786130d1e137c113439d98d60a54064840f197622743e0881b110a28f43ff845518161b6436d86e1122a256c47f874112be0e7423e892b118a0bcc1e4859f0b2e089c656822899770a544678cb984be1bea656cadd0c1e19cc0e8844299570e1c1c2861298ef27d440149b78a9a07c44db89b498db16d41dd80bd0bb2289c1fc4c6b812e20844148c6b13e2325c449881f08aa17845fc847108f220ac3afc09b077602f406e80370ebd31ae04b8c6b13ce200a635c0971042325c22a89f11126207c2f08bf908f220ac2078823192e099c613c1f118230b4c370874114c5302e13382d0980f0a044ab4bf597ea18425f1c49b03a21372317c5690c5d1e66326879915ed10d622a8bf90b2e10d25edca3b0e7e183a5e3c6130c22177c51d4adf8e7e1aca56ec3ab01692ad626e849c955301ac24e473388be1cca07ec0fd07912a86258815a94e70a744f88836886b178421a80c714cf022c62849bf803a007c116436b85ee26fc1b584c28e9b08142f08c590e9a1aca52fc953042a1294526c14d098124862b0815d09e524261f185cd0f0a1c644ad8921131e28dc1c183150bba177c48486eb08a6013251cc77d11d927ce40b82f31015224e14a828f103d209e51482f314351d5e17989fe8e0b07c450a46c78ad20e6c2a680848c73180c01b8153814a084c0ac8152812f18e401880970d8e169c04d80bb0112036c108811f02160502363c6390062025c04d80bb071a036a336c6f70f1918e604b86028c5f1d444ad84e30b2a2cda301c09b19750fa666183e88bfb17245658b36825f141c18885c9025e1e12196c32d1031168642e832510b1157e3fa89f3131d04be38c8cbd025d0cb6409878310150c2622f855e8493026c03940498092237c4c140738b86030406e80db00e60e320bac06d0935049e31783ca824711d45ba4097913e025c46088cb024e22e4124809b083a22bc1d58425110e084c0a68159118e1404524812308aa2002091c0bb0b6e10944438311083a22bc09a8123004608f40ae816702e205d403180ed011216b418488c70a020bcc53c8c0b0659048e2db812286cf153440e42498136025c466889f1196084c0a6815502b2207453988c6824f232c4608411080a103c46688af063a221c28385c90f1e1d045e38801180e257a086c4a70eea1c2c2d04097812e026c2db82130176280411e817101b2048c4f8810c8247224c06c410d8246209c15f40978176026c04b889f10b6049c20788b10836229c1d588bf06421eec44888bd042605340aa8159102a22ec27f85c90f0a1e1c4ad89ef11f627fc1b3854905f6084413988450bc20a3c0868734824f22fc45e831d10fe141c09388b1084e0c4405282110426))) (q (q (ReplayFast.packedGroup 6 0x1bea002c3cf0092189c00281470422022c02f807f14020a1c21a8471070a11d423c8541018e0784160c2630bc2115462981f1184e0b4c36c86db0dba1b844ad89c111fe19f43a08b4d02120f443ca803f007a0b8c2ec864f003a03320f0c9f5043617c4409831d127d017e635805f018e09841478147042207c416986d912b62d042f88bb880bf314410781590436327404f89b70fdd001631383cf000a017c0ecc287051e25ac063405f80be070e0478455181606d6554852c80bf06d406385e104c20b4436c86db0dba1b84364895b11fe19f43a08cab169e2bec09181c3042e084404580cf00be095412b859f031e2c241e58677016d070e13086a3192d06d6628808b0386085c2f681f105aa1b6c36e86df0d5619f439180d500461d345328067089630cc30285430e2206d427d818504ba049416081e103b11d3604586dd0cfa033c05586e10e821e5409186d912b632ac5d185ed0a5a112c302854316121d320e1cc51011617b40f882d50db61b74355867d01aa1d4c5328067089618142a181b5030a070a3a9c08b0dba19f406780a90dc21d043ca8b730db2256c65585ed0a5a112c30285431612325c3a985b7047a05ac5dc452d8dc21d0461e40058c4e14b4143828f018e001464c452d879e189c296845518d52c2604f87ec8a5b2c246348aa90a5a315c1e24aa98dba1b8433e874115520352532c1f50742299416a4b099612031c6318b2118d727d45e54c638dc21d046348c3c98af2f5406a4c5388fa26545fc873b11fe2a02584cc690bda1504108826f10062c244098081010616d464c825d18f2254a2a0c5ed0b6e08444fa807f0102020c11e825d12a615040ed4c3d893a048c36c86db0dba256c47f867d18792e8e00e801b003e2e8a61ecb7307a22a045b482e30bb130ce2f682590c0a06146654c2592d61692005c5cd0f1e1d045b2800a84a3298c1284b1393ea206a527c15911891a063e08b730d021732005c299052a091c2e6879112062ffc3c787410c96125c24e878908f20e845898671016e034c067800b0c9d1c1e16a81f50e0d01862308060879f01243ed83cf184a1f8459a808b147a086c3e287d108aa298c39d88ff07a2293c17587dd02b214744a284d2966b2cd43ed8a3d043608443e287d104be0a0422a8c270f8d30961e780490fb6090c3e48c0f0116027c3e28455197e30943ec82870b862a0a612c9f50f8e309412f82730f9617842c0c1f105a61b6436e86e112b625443a0860f0b92160424e4c258116083c0ac809f0fba1f141338cbf0fb218c40b587df09fe17243c8878712061a5c4f782d3021206b447d4c0f98a208443e582830bc20a3c3e2845517f211e43ec85c319512afe04f87c4879f01243ed8627166a2afc22a83ce966b0a1c14a828f0f922ba60638ad598a6280255fc62700921f6c3d387cf0fa62afc045809f0f8a10d423a847d08f21f6459387d114c61ce43a2873b12b6240c47f82d517fe0f440fa82ed17b52afe31380490fb624643ee8c51018e084414182810f8a1f1c44b89b70fb22c9c3e84a5798c60b3a0e7c1cf09c52866258894892f7159437f49798ab218122ecc60f0bb21842484cc3301a523f6011817c837f155c0cc81be91370bdc1e8479588a60e5c24e474d94762f6c3a68bc68ea715a461d86130e9b07b424987948e0f2ffc16a8bdb08fa2cd22ecc47d1475136e25984cc882311b41f8c55d0c090f0e1d5892486e70f0c307421f8bbe11d43084049812e012441a88631182087c0d88373115e10744bc80a5181e28f427d884d12f620041448263118e233c1408601103a31f41f0854d05a60bac36d821313de0dfe0a684c286e706c4467825f05060a041398801103a21340f8845505120b4c370874114c6295c443421f8092025c41a8863119a090c467828304e620044268289045d01c61828a188093012404b807111fa0dfc45f410d8ad21d444ad83f080e3012442d8097105a0a54038890909b6304c45e837310fe14144f888cf1256211414088bb0bc2176440a40718092216c04b882d121210442128071116227c442288cf04be0a0440a892b117621fc45383ab0bc2081455f82f3052a043410f88bd0b6607c4285854d1652158427784a5124a1d1c25e421f8622140425386b30e0e1d4c10f410d840a178445383ab10fe226c45d8abf040a178414a81f1021a0b3c45e86d90db616cc48a874c957f146408688bc9137226c45e8a7383e22bba3dac4b30f69242602488bf11fb012442d809711fa27c442248fd905a090c2e6879112060a5450b864d0ff1239e1da8c248a4f1434293477f8a2a133a1d3c3110a2a2322024c049012e189c1bfc41d06fe136c1d381528ef7178432688970db22ba445a4767842605645fd475f96221e8c3a08582874f107401b8521150e0d0c18083a68e57136c2da8b27126a25d44b1812b091e0e761a9845f061630f2037c7ff02aa239a024cc6b073a215c14a806f119e097c0248c13115609cc14080c719162632024c25f052a222443487b70822229423c828304e60a043fa80c7102217841028b1119421e943d181ef03d21b343a0869304aa063c072804889b7289c395439d80de31ac1ce884f0f62233c12f84db1826217c139828116e220dc40385e1053a081457087a50f461b343a0869304aa061c0c780e501ce1374363c4550939) (ReplayFast.packedGroup 6 0x17243fe878711fe27bc1d589df0792022c049845908a2084c5d28a4c886b001430f889f119102ce1b9805f058202cc49584348a5b2b845658ac0886b001421a82490a5a178413f85808ba709cc4bf8605029a150c47d458193e220ea296c005142e27d413f88650f66220443e87ef101613fc1d585c90f0a1e443c3895b120623fc30782970c2215bc1258ab905db116417b83c88497099c2c040b386e6017c002824b049224ac28385c90f0a1d4438c8217121e14b409783110166165430484e08167120423f83110756141c2e487850e320fac4ad8cab0f1e1be43c389ef0c1e0a5c2b783111252141c0a6875710de0bb4059458183de0b4a296c5070b921e1c4f78791120627c44598a1713ea1dcc17989ff14b2204c0d582d284970b041b98217000a092c50b86c50ffe092445b892b0a59092620582488a5b23141798501094e227443983ab0622026c109814d098229243a3845908a21d445d6804c85db19bc339804d08860bb43534435910a09fe21080370c0501be3ff881b04fe01ba1b9c607058a0b043f089f50f8e0dcc3ef85c102d608e421a87dd02b214544a781e5175510d62e0816b047a02a421a87d10a360e2418783190fb22a745538aa4886b153428482f30b921e1c47f89ef189a2c0c4da437385821f844fa87c700be140c16687dd02b2281c5198af6859b07c42a68b45160217840a68a068583187c00241e192a6020c62841c38a0217520dacc1912c5031e0b4838b0ba5017e14a805f112627c43e4405f851e0a1c00280c7036a233c143820b017608dc0b8816700bd06d64b587ca818f0a3c49480c68353153458040c792fe1f2a02fc38b01b1001602f81b50c0e0b1413988450bc201243ed82830ff2001406381c30502205412f886d112206a436c86db0dba2454364895b1382254430881e1105a0b342e688be83c3023c2f082050536313c53d869301ce120c0c781a50e5a042422c804c83870a3c1398844818f097c3ed82c5190e091c45f81c303e21d3413980c70be2178464841c3850220520dac607058a1e6c00241a998161fe2091c91512b631645a3860e81d329ac500405f8ea6181c1628049035203a40da805f0582048c64a87528247181c1628753035203a40da804900be1a0404581c30b9a1e143c3895b11fe32ac5af81228387070c074893c8387022c0da80e9058a181c02487530352017c3408455038607842e641c3836a06a4162860700921d4c074805f03862c4a091c78f0e82048c3c889030f0a256c0f084530e0d07863c388ff15020dca02fc14d048e281c4bf889d0bc227d4109820f1036022c12f828300be11540f042c184be09cc14082830df6206c0e1805e836b03a40d48753029a181c16280490fc206d465c8215058a181c02481a901d21f843a981b519722afc1628607009217343c388ff0f4e1d4c0a6845506e608540458a80836b1f840a68607058a090c503897f0f92178460789f5013e1f1c3b987c508aa1602074c753029a083c0d48989018e0b041628607009210d40da80e8886b28f43e2864d112e115437087d90e822c9c53187d0858326240d48753029a0b143038049141e0b140a3820f0a5a10d423a80c7070a084c04585e108aa26f41604a0f9312031c0d482c50c0e012459a809f04361f143e8826308aa309c4dbc9f50f8d26264c4875283531d4c30382c5009226dc147814d140e25fc3e585a50b9a27d43c88213041e201448186970116097c14182d700be06a45074a0792fe1f2c12385a4936f0a3c0638989829a25fa4bcc09f152924f604f87fe8ea7181c1628004803b00745f3468b927a1a3a33dc3bb018a0fda2a0c5c315990f3e4e0867a86e72fe423a87850f221e1c3c7895b120623fc3a08b93132a0dca002c3cf000a1504345874d12f2321c4fa85f1102a22f40f8826705a61b6436d895b0d562bdc06382730ea525e600581f104ce0b4436c895b0d922454166882d131209cc4bc498984ce0b4436d86ab0db2256c36489150ea625e642285e1040a316414d8693122e2d045a682550c22062c07381650e4b120c39286a48ea717b4628820f02b2020445d825d0a9a06140d942cd93ea17c440a88bd04ce07c457782cd018e1b6c13989ef041e0564127854d11751d361438295051e2ba4416468b800a28f43fc446d88da25e2343ca0705a9150600283cf117e091c2e687911206150414182730ff22c844224541800a22fc1e782470b9a1e444818541164221144fa881504ce0b4433bc28712d5176615a84828a8300145e7445b88b62a02005c9f5102900161e78049000a0a04139800b018e1784147852d011e11545fc838508ea06d40a382c18582086c2f8880b1032298c4c48ae0836b1154047828f036a1932296c273018e0a3c2f0828304be2d9c0748cb70be21ff40f88aec81d30a0c3d487ed0fe22d9c13980c7051e178412f82d10db21b8448a86c912b61d045a7860f024614b43f3820518b21a4c12a81d1028a063c07486870d121a2c483844315e20244554452d84e6031c12f8b67050617c453987fc8017001413982810506097c1e7805f011e11540058247113a316c2d2881b0bc207865fc84750581002e12f828304e6017c22a808f0502002c0e18287051e316c44985cd197e1e44421864b0b862dec067400b8d02206c00586fa80bf1ffc3f48247051e)) (q (ReplayFast.packedGroup 6 0xb421eac3d50f9503f610285e101fa31620c9c99700de017c16080b3106616943e08873113a08142f08263148a1b6436d89150d92256c4e08c5904a609545a68b410c1e051429880e702ca1a7c4e2862d009a064c01f845901260422522c997058201bc41980b311a60a0446a49b792b6245408a81110d1e08a2441c5ed021203fc22580e30c0a09742a18b22884b24542b4888315c101be4db842500de1b744a882c10166173421a4a0f8a2a2a82037c9b7145601ba504c16b0b8216a44f284f080df263421289b700be0b0405982cf03e201bc5dd8a49059d26364f889b6886b285c3ff4425936e265c21286d90dba256c4a8898d0b4a2d0421a4425936e265c515805f01660b1416781e703e2291452584fb0a06143c5078a0902ae060c21280371559292e05985cb0f0a256c524c1f113ea20145a0889f103129164db8a2b0166017c16781f105822c4a4dbc05f058202cc3f08a450b9a1f2c3c8890305a209844db4a45932e2a5c3e2427b875609ea50cc27314bd10962e084248a67151c299483f8b7a20fa208c51b082114066558bda8173140405c49498b822522503c4fd16011dee147877a884b145450c40858a0a02120dec4250379225e5b38c6a8e57100c39542e985d22e923b0c5c10ec114ce2f185328cc70a3c44b4411881e198a142c263122d09d61428410837f09d40df477f89621dfa493c021124d11862308c54827704ec5a8467b8b8619ea4ddc5bd137509e613c8c9e932f265c12f8267119e26da4cbc99700be27c45034a0f89f6236454d87129413079c6448a9b1015281e27d82c101661f8428185090fbe1f742e684b10f22056c4818a56932f017c4f8899693bf279c40d499d8b8223224cbca0901660b043f085cb0f22240c16781f1136d264e3e489f1103d263605985cc93132edc424494388962d7221ec1f10a061b8a1b7c4430e62250c5b0860d087a28ec22c8b6902020dbc2c9410788861cc44a18b610c1a10f451d8459020e0f4221ec3ad08a210f2083c369020d250e2cb89428e0f18445ac870692f32f74114495581661d940028491011e24945ff80af0156110c3988b610c222f1c22c8a8092870d9439f4925811e033a441c613021a16642ef822907ca120a0fcc1f900c51d960fa82d48eaf2b842538bbe8ea71ffc138881b127a327a390c15512f1116e2ee85df08b51c1e30786110ada1c9a22dc59708b51b5e2e189e4834f069c5a046158a3a056430a46c584ce2672343c08f0d0d15fe29b84b68a43293410943ef922a256c116860f02ba15844e8438b978a200a171c2f30a16313425e809117490b3625e8baf095623a4026869f02c9001e1798a53066212f401484ab000d080e57089550ee9071e24086408353190448a86a114f608b41038164834f250c32340fd84a605140b240ed85c60ba425e40b3858202cc12380ed110a090441989f51036001430381f101fa23242e0816b0a360e241ab8239047a244c18788b7050e02a41088283154a1ffc383872081fb091c4fa881b03e2032407e81f1118a153427e8b01059a05341478a0681db02cc16080ec82d31d3c3188715149622da076c24713ea206c0f880ed0422084c12f8c5b029a0564462891b136903b61238241106627d440d81f10192022c07689130b86170445b88c91512231407ec159140e083c14180db0ffd03b61238241106627d440d81f1019205ac04f88c90ffe036c1b98a07029a05640d488c481b70a3c131898c818f030c076808881730bcc25386cb13de069c12940b3800a017c05982030ea6148400283bf01721d5c0638992817303f412187c110e600141df88c5147a233c3ff825f04e60a042d2881b0bc208142bf83a50842146c01b80c702fe06040a689e90416312c0f3830f0172037407086c5038e02a40b483ab0db21b6c2a68719124a1aac0dc83ef0952010401e8ab8818f00dc21080c681730e2c07080db006202e4031457f81fa090c46782730b4a0814140881b04be28f43ff88c50f8221cc28581f10a9a0b4c0ebc5e116521b6436f86c912b61c8c62786110b26039c08a839f072a28ea0b4c38b05a605a461640fd800a1b5c1d28421006e03f44c980c782d20e2c06380e081fb1b5c1d283bf106620943d68005105e235c4f88c97103e1784131876503ae2a7407e87850f22256c481857f0c1d1d9601b851b08420c644f440fd8bc20eac54e87850f0e1b244ad88ff13de183c30880fd0aca11fc17b82fb0e691b5e1df8833064227c464b881f0dae20bc3abc1590a2a1d9236bc50f0b921e144ad85e10c1e098c3c389ef11fe1e4448186c905e603f42bfc57f05a503f625e8c4d0b3a166c07e82548a43001405982030ea6108c60942038166017c3ab82c1040620c412188c8834f29640d384c0874b208c1218884840727c41018243119e169412f828115ee206c3d2834383e22912101c83313e2207c2f0852c83af22dc121882a837b14845f980370dae27a20dac42302b214744b181b518ba265c36b80371326075c4d18343037a0e9410141b582b214740da486593ea204a3abc0b3000a1d4e3e482430c3e1f822c0c1f1182d0dce28288c881670dcc0598581113e001413f88828e9b29143c8470784ce2912362c8b714d221f22c0c92b086a0014124889f0b011756139820c8b031efc44c8871118622d4179850d142e) (ReplayFast.packedGroup 6 0x181c30f80968533017c30387d70fc216dc53e87d10c3e17c43ed872b0fbe1e0c3ec41dd8f061f42088c5b71339041e010801f09c903f610286930316061c36c86dd122a191c07e869f0d4a18b402c8093007e054417d80010c6d0186088801c80bf018402f82470b9a041c14c82e303ba1e44481808b05c60844195c25f11a22d9a171c28f147a1fa214cc10700c2017c12385cd0f22240c59089f5100a1d8c523410780c2041c33b8a6703bb017c12385cd0f0e23fc3c8864b162a2d7c02f82470b9a1e4448187650f0a256c655878711fe192c002849108b61c1a083c10700c2017c12385cd0f0e23fc3c8864b12061e144ad808f124a2dcc5af80a90cee32ac16a895503e231dc0c9c5c10655041e139806100be091c2e6878711fe1e144ad80050922041c33b8cab03250666549858c832708440458bb91612116c296410780c2017c12385cd0f0e23fc3c8864b12061e144ad808f16e62d7c083829519562552083c06100be091c2e6878711fe023c3c8890313de0b1408382d503e227d40cc8c8908962a04296410783260f8c02f8061048e17343c8864b124a02a43c388ff011e2d7c06a8b7312062ffc3c687230d2e1e144ad80050922254414382991932038c0cb882511ba20c42b481070b2201ac1b741078532017c12385cd0f0e23fc0478b5f0f22192c5b9890317fe1a5c3c2895b000a12444a881f50592041a0c9c05f00c2091c2e68791011e1e1c4f788ff12060b140c982d503e227d40cc881308962aca0ccc2730bda27d440c820f0ba60564642419380be018412385cd0f22192c49280a9011e03545b9890317fe09cc2f68697050e0a6464c825901c606640fa82c903e203fc0818009089611643028045157a195c0c988250c9106662f68273050e096402f8061048e17343c8864b124a02a4047878d0e461e1c47f8903000a0b5c13381dd0c0a112c232845d15660d740cc881283bb17b413982590a862af40c988dd129a20c20c9c9f503b608da030c2c100c2049e51e87fe80c3018426a800707c6064c1608833000a124414a805f0482049c2d282050bc2193413186d9122a1b244ad829b04aa2d3430880e70e4a03f2093c05f00c2001c0c982c110660a5412081a905aa1b644ad81dd024e23120eec5bf096214540ac895306c61332093c2730bda017c047800700c216fc0c982c11066001414a82410d0e0b5405486db11fe0774302844b093e128409341dd80be064c160883304820a5416a86db13de1a1c054800700c216fc002854303ba206c2ab855d0c4a12241dc819512a62214252850b156d077602f8193058220cc120808f052a0b5436e867d01aa1b6c4f788ff0d56270434380ab04e6001c1f180050922227443987c104ce220c01e8041007e2f1c5ab8b6105c6069e39780b58ca600ba030c1930582069c3ff88331192017c12080610b4a2d043d28903178a234a030c193058220cc00281a70ffe119c14188c9000e124414a805f048217b4302875303e2018461a87a480c3150c3ff82830ad222744398ae10c2602d423888c500c224e205ac4fd0ad21634503876d029a23fc05a8214834f064c16088c910660a5402f8241034e1e642d241a783260b0400383e3106617b413981a6835307c458941a780be023c4648569052a090444e88730f82069c0fa81ed03e2206c0d487a50f3a1e8432586c311fe1c2c49280d50156197c31e86f103ba193c189800f0e2e0f444a188c483bb232443987c106e600a465188ea835315a40028491052a017c57086130b32177c0d480ab0bb106a612086b91249069e02f808f0ad20014248829504821a1c16a80ab0db21b6c4ad88ff15c2184c2cb85dd0bbe2d841b2834e800f064c1608833000a0a5402f8241113a21cc3e088b7015e069c26a81a90ffe119c0ee85a5040a191c5e686bb0d7e1b0448a86bd08fe12044f786f70e3e1b643cf8aa50eca234c5a6819f141e140449388c50a960e54285800683bb1ffc14185ed0c0a24f410a815501de2fb412e81dd18e906a602f80af07560a54120808f0d0e249458381f503da19e424081a8834f064c160883300be22dc057824111920dac0d385a486d7064c1608833000a017c12080af052a23242b482cf0cf224943ff846705061d1c2f686050a860dac10a814d02b231bc462436b83260b04419805f048202bc14a88c90ad20b3c33c892512790b3e48a895b17be29ea0c9c2c1147a1ffc0a189f5103607c430382c5016600140c982d5116e1b642e1895b059e05ac4898c5119510b3e46485690c2611c449f867b080e0c720c9c05f0582050c4fa881b03e2023c133868705aa1b643a8895b032623242e08748832715a457b86130b4a0f944bf8717149d050e143828f184902d6045845a80df1154608405f8166064c02f86dd12a21734160843480bf064c02f80b302860dac4c880b300be263416082cf0fc21f1c03785030a121f7c50787dc80df26343e5806f0f92081416087e10166017c0028491059e1f1c2e587850f0e24544ad8c590c8e2d345a085130fbe283c3ee876501690dae12f82d0859f07c4167825f04c2233c3e541438f8a28ac16840b593de256c28487cf0fa61e9c02c863d08861a9439b8673084a2b740b28143029202d41b58ade886b10d43f041938166265c0c983d5142627121eac26304ce0f524e2c05f0166))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c34889c10cfa1a1436d873b01aa0f441708250874f11540814389850e1502196c32d11390dbe08b811b16fd05265c58bdd02921aca12ec88d04b90d5e2818988865b2244180cb6514221cf214bcb4307f509fe0408c9e84bb21ac3dc898284972fb440041db8a7e076a104c20912d209c440082498c321ffa115c24704820dbc41942098be629d41044149829208aa104c5f30cfe20020eec81d0c32206a089c8790ffd03ae324865708861a24089804508a203ac07f418b8412062c34941c78bd217ac1ae41458bea09720a1c92b01b7017c3eb80db142e1fd206dc05f0fae050c06d8a2b028a279c408414591520514003850903e22e342e541458f6e22240038243105227d41248811114a233c13988410bc2227c455814504fe1e143c8887b12b6240c0ee8611052e092c35081c683bb256c3a8829703ba29e41048162828b001c121882912fa09fc43d4143851e017c4b087d681b7181c1628049000a1f5a04bc14501b620cc14a80970482080a003c1450602181c162800708c6189a088c227045205840af8a7e800f0c040a28007012e036c4198241052a050c45f8203116e10041df811082870c04003841305810446557868281b7051418080db0e1e1ffa06dc0db028a181c162862681b7001c180841308c605140a181a912ae097c13982d30b4a1b642f080db12b6183c46481110ac2075c0b5835709e10cae2f682730c090c060a2832a85830edc3414145800e2c9c0a24203815e080a0a2c2c1028a255a160c3010582001c04b80c9043620a44528295015e187c233820388f2080a180c5f1000e16dc53e80970192086c0a282c5058222ac2b48211134627d44548c8b00fe129c27e8b5285f30f640ecc30106b9075e2d68682828b001c59382c1000e025c064821b04be0c8413982830b4a05140eb88a505f21064609877a828b025c30f82730b4a0a040a2825f116220b440a81f1122d051600380970192086c30f825f0eb61064233805f04e622940eb85a4817313f43ab4007800e255c1964007812e05140038607058a09cc62d82810506169440d87ff0bc202e419681d918161b6448a895b084a20cc62c860f02ba158436a879911910d462f080e508fa1a3c62740fd803a02dc0c3866f04a6082431640b9828a0a0c3ff82811036316c44280fd117e231405c8c0b05bf1b7c142c723073102e605c8273000e051404b860703b30b141208425106502e60a282830ffe0a0440d82730b4a316c12f88ad016602e207ec145000e0f8c02f81d88173025c32686dd0cfa1b6c47f86d912b61b240a288c50bc2001c1f18885113a1f0443988ad05e6023c49280d5079a00ac2cf825304aa02e428980fd030e01820ecc8ad155e118c21a41d7851e1222003c145000e025c0a2825f05be07642d285e1051e075c18d88b7110a0b4436c895b074e20cc4ee828485bf075c0a280b312e222b2142cae11191080e16f8a7b0d16308a0ebc32d03b216944ab8145051e22142f088c5116e080c464850b0f8221cc04b825f05020a0c40d87ff03e2153414282d303ae20cc36d859d022205ac4f784bf122618ca196c1450657017c45641d9828a09cc003c00712ae22b20a2c3510c0e187c395835112e20d4430f81d9012e0a642d2814510fa21fc58887a5120627d44058261044707c416941458c3e0c6c1628389028e0cb426a832b0446198c0a288b284470b140a38c970d462f0412f863f0fed05161cd85e10cc6098c326888d10d61ee441582230db21b840a2847512b61d0418b860f11c21bb44bd432b8a320b140a388b1105a0d6436c864d0ff20cac510432d980e0cb21c4c31b0c0e27d4196851907110cb62f08ac9065a142c130854d03e2157c5f888bc86a30d440ac897f0b4a0b041f7877111550fbe51e87f5058a036c4fa8c8a86a3076404b8607058a187c22d849f094216942f082c111521edc4448869114e0e6c1a888ab0946051c41483ef061e28f43fa8145840a142c1cd85e10c9a098c36c86dd04462454364895b0dea11d462c86930c1e0ca40a2856516a90fbe1f78a3d0fe90fbe28c85e10b6a193413186d904460fbc0918471015231c2251c51916360e24275894886a3142c1cd856915c21e8c3d087410e46160c4ea83510b211286162826f18a20b0445488a71022027c2858c8b0a9a1fd41338bf088b7025c064845b0852304c00388a511561e0c453425d8a72097224fc05f10f50b8e2d585e90bd60b8a244cc1d1621119e16088a688b70b0443d432d865a20521d3c363074e0d8c1ac8311119110d61ff8682884b170c0508ca88847150445b4373895a13821b1c0af122a1c641b1436f858a051a00dc02100360cba1b5c95b122a17845fa864686cb02843b3436397fa29ea1acc0af122a0b3c490822c869f17b41ac42e38d3a0f620eec6c90ea2256c1298a79052e15ca04bc05f0c0e0b140ee8097115a24b4024409783ba181c16280970092107405283b712320f6c0da84a301c106d601b8bfa812f017c0ee80970c0e0b1441482950092108c46781b5182622a445584fd04e60a042d28811191617842af41dd80be181c3eb87e105c6304c3ef8a3d05321f143e5861f0fb61cac3bd87d904360772171c415080610643ed87d90fa211e414c875f0f950a660508c50812f017c30382c505320b8c4568639082e025a171c299058a) (q (ReplayFast.packedGroup 6 0x3ac079805f004e0a1c2eb80ff01d221341408289103a20d45238a010dba02a433e892481d303cc013828700be03fc426828901d220d207fc0eb01e6010c02f8027050e326456a80e3106a02bc1e740f3804e017c466824713ea1c1440e40eb804e017c3bc404380be009c08085ff07820a1c02180eb04c6099c426881d04b206ec4bf40eb80be009c1be404380be009c45c82870086175c30f80eb0a821154047805f004e228414382c518f620d414482910526064464c80e304a103ae02f8027020217fc1be404380be009c45c828700861504047802700be233412388a10f860a1c41a828905220a4c51f85cd109a1e4464c864b0d2e038c06a80ff020601a41b680090e0a03aa021c02700be04042ff88b907820a1c2a08801119a091c2a188a10f860a1c41a828905220a4c2e6884d0f2203cc3588259157a061457c835f08da1574463881d03e20b840d981b702a2010a080c02700be22e414381011962017c01382870226097c41a8289109a0524400826703b709bc40e414987822fb2080c05f050e009c1e081130292124412f860511721504013805f119a112c163825f078222843e18287077e20d4144829105261734426879119321104325869701c62fb4400846f011e099c080835f01aa019c0048be48293097c30288c102921174232826304ce2be44268ac31039044e013805f11720a1c0898cb100be044c2eb80270c3e0f044508287058a31ec41a828905220a4c0c88c990656038c22582771002023c1284113804e044c02f838911710526400866705061812089c02700be233412383c1050e20d414485cd109a1e4464c827306561a5c071844b0496040e047810281a7186c246402780be009c11585bd058e091c143823b147a29ac13982810b4a0774145828d0c3202462de823b0152017c1e087ff113a21cc3e0808f18822b4c46480d308aa108c04887390e8a1cec38c864b0d2e23fc55280cd02120f44188800f007a193a048c45512be237c24e847109ba185c292857880c3023c22a8a6c804f009c03086190122044c1268c3e82270a1c08983ab029217343c388ff15fa25ac3f4414984be1ffc13182670b4a09fc40d41138c361fe4133800a81a7186c45f409199260182013c02700c202443fb826710c902461438541012102de1d48afc8123009c030809104c60a243f34091804e017c14380610c360f0412f80d3016e21143f4883d0f5e207c61c808f05220a4c2e887870f1e1e3447f87410e462cbc4af8149012102de143806100be186c01380d31932038c05b87b9111a22c441587f705220a4c2e6808f08aa1e443c3878f0c961a5c47f874101aa040459781db12bd02de143806100be186c01380d3022617443c887870f1e192c47f8741056a20b43f3808f124a257c5bb8b2f016e2ecc24342b580c2017c143861b004e0b240698c990226097c1e085d10f22192c3c388ff0f1e1d0415a878d0e462dac5b9829105260d5c0a4865f0c7a1b3c39b8269011e257c597848686af205413fc27f19310ad62e8878d0e460b245b587910c962dcc3c787410f0e27bc02f83c104be099c3f387f905220a4c0a4863d0ed2020410a814d02b21fec2a685750b01076e24380670569044e2dd828700be0f0464c825f04b213ec281850f0a12076c13f880b1032044c40b41db833e099c3fe87ef0ff6044e18c89d30962076c27740d384be169464c86190ffe099c13f881a804f018412f80d304c20a2414388650a82009c40140d3850e018412f80d30b7621e442140d380c2097c06988431872044a0a4c3a10e22333424e41138b4a17343c389ef00be0f0404f8215029a05540ac8805108e0eec2a68b2d0b5d034e143806104be21e2048c2b5090d018603083e3022602442e6878711fe186c50a81f113ea2c7a048c11305060a1c04885cd0f22192c1ab8c69019d0246089861b0b9a1e4448183d901f60e2c17083e30b9a1e1438c890f0f1a1c8c3c787410f22192c48a878706de171c1d5805f052202bc1968981154a197c31e82e50e6e0fbc3ca80cf01a62b5c04881490c9e14a4297880e87df02bc47f83ab0e4e1214048843702910f662e6878711fe1e4432583ab07c628540f88b1f07b220b457e87e687b30a240578925019e1fa40458cae8717291c1c543cd815e2dfa089c61903520b5c36e867d079a0a1c08983578b7a2dea089c28706ae186430d8833117e0a242d28c9904e6038c08983cf811e24941e783a686af02bc1ab42e183ea2852030c2c500c2186445b8a1513ea3232030c2e1050e0a24145806107b10eb61d683ca80c30a1c2a0805f0782186c416882507de1f9c382880300c2109646e8a0f11ad018604786e30ba2287c0fa879100c21a5c1d343ef8c3620b41f7844b0fe61e24411842514a20e2a212c4fb099223721f7c2830c0a10941f78b0d09160ee4078844887df2c942ab83ee884b11b42ae83ef91ae294440143d986ae18640d482d70dba19f40cb80a9079b28f449287fe86af186441942e18cee210c2d2861b0322207c1ab89f514a220120c8c5a5108a1ebc41e805f05220a4c2e687850f221e1c3c789030c9623fc3a082e1148e0b5c402828102aa23e4001c0590d52110c39886410ca6035459783cd090e06442c18003005d0f362218731165e03545af84870936160c327800f079a165c2cd858484a3) (ReplayFast.packedGroup 6 0x33a048c27d012103ce0798c3084b331a41e54145828a301211fc455048a023c2e687850f221e1c3c7895b0c9623fc3a080d5019e276c5978a81092e1b1c193806b0156003c1b082ff0dce1b94324862b090e0a8c2b8409192ae22ac310861d0c46232446588bd065a0014418889910e21efc12285cd0f0a1e443c3878f12b6192c47f874101220e6c1d08397194a115404789db15022cbc06a80cf001e02ac51d860f0546193a048c6c7194900ee12285cc800b001413e895705be1f7c002827d04221874465803b11562ee431188b5117a2c6422a807d8d0a096201dc00512ca170c002803b05e2212201dc0050cea2ee404582e105be0cdc2e1800504162b340628631050e0ac415982af1196178421d817111de268c40c88c304ca08fc01d8623117900ee46488cb077622ac2e1849108aa2fe423880910cf624fc19a807d007604244e18690866f267c00242f185522b3216fc8f50009064604d8ab082af02ec4dd400582ae217c00280031156028417088c9048e232c0c887fd18a21734424879112062c820c8c85f000a000c38788aa800b232c00288bd10be1f7c16f80db082e18e2002c85f05c223240c88607092201243ef8247000a22ac0508491000a22ac38787fd13ea20646288849051e07520c8c8cb02af217c0ab88ab0e1e1ff42de82e1119227d42f388190142084448c83b70c0223642d783db07be2b6425b87df06aa0d6c20d819082af16f442f80030fbe0cdc12f8281191224a400187df05c223240ac80bb118608ec143815705a50b8617082f11156188419bc85f00060cb646787de85e30b844ab42e585420d42170c5c704fa0b5e16b885e85bf24ac3ef42d7800e186446542d5817604d441f42d184861732164c7850ba10b1e00a82fe82ff00dc28d817e857312c451642b5806e03044cc42ab8bc2063c25740bd877602f41fc40e58bc2095434980e50f010a7e2a881b906d2130a145c71912b60fa213fc51d05161864572861f04fd0a2e14585ad09660c24617428b860a00942a980a106120f8213fc85110c6216c42f831d0f0610fc42c4277853a0daa134c5e11741072649981c884b31cf44a542518492051c3e6424b84e21faa124c61f0c320122104c5f50b5d081e2df8c0083eb0a640f6c05f0fad03a62de80e8822b0a8412a81150c21077e2b1837283bb099c16b41db8ab20d720eac007039b284c60541c9811e25720e2c29f04a6073430741bf8c1a184c0e4873e8377001c40d8621100d06de20e8a7d17f5069e50d85cc83230edc3ae830a82fb04f40988048805300a4178833082db0e541cf850082af270c36e414985ca0b9c1f5411385121bea081c55509b503ce513893480df06c403740cb82ae1ed2037ca7d0806009e1d9836480130b7c523400380be000c004806f01962002001c00904be017c00182470456009c13185a514d626ea013c0270b4a098444b4027856e0822001c00300de00243b9819f004e098c008402780121dcc0cf8c1a803b08141554003805e000a008c9f50fc9000e0798027029203cc12681130c36069c657808b004e06440f381ed03ea004400188250fce109422a85d1143e29b43c787410039000e0fa81ed0b8e017c340832d0b9a1e143c887870f1e192c47f87410006033a008c0c901e6171c12681130c36069c657808b00be0f04004825f077e1fe441685cd02aa1e440df864b124a035405480af004622c42dd81b706ba122c1dc801102060ff42178319066e05b40be41b78aba071419541a7804e064402f87ab102a1f94406880308aa284c04785cd14ca0b543c287910f0e1e3c0f6864b11fe1d04492800392ba02ac001419183e205220c2c46d164a0d72089c72101f6093407980270226052650982d48227002401381f103da07d43d58809101a09a440186d10da6173422187850f2202ac48a864b0452033c1038ba6803b2ed400e4103857209640ef861681fb25dc1e840f38c32002403787ff04ce2c4a037cc93001100be15b896a80230ee424583f68013009c02f80c90022002412388cd043627d440e81f1005d010e2a68aff0bad00be51e8801110e187c03788c08013010c02f801101e623043bc802705a21b843a087950dba19f436d88ff13821b6402f801110ea22840478455074e04244af80d516b2299453183d1150210e4004802f0c9e194432c86e9009a011417f84a90a9206242b3869a81e71244008805f0bae2332048c42f0cd1004630c8011048e010a008c0f3011e009c02f83bf01921f0444e88730226085c30d88bf08aa27d40ee81a9184e0b4c44286d90db61b7437086c9138223fc33e8741020604241e88a8112be12740718115087200f400882eb08e20e4404882b7081a169401a80fd07c610ac1a286af067903f607e8487034e0332048c02705a61b7c02f83c10b7a03ec64c82390c2e16940ae85610122061c0ea4113811e009c02f822b10660b4436d86dd0dc2270447f867d0e82186c45f892501aa257c22a895d15520e9c08c810914c60f4421c84870022069a080c2eb09f60cfa079c0f3048e186409340ff88a6226a079c027147a1bec12440eb8aa60d72074c2b70471010e37d80278086017c01380eb0197098c13381db1099010e02183e300be009c14383bf019203cc0d880e9045617c410d82391196221c0ae80cb118e187c214896281d3))) (q (q (ReplayFast.packedGroup 6 0xe1c14b827d04e6214c41e828f1466184a181c8250c721f4a14bc20f04ba01c443b81b50a1a05341c2838707020554406854d17ae2c142c541b586960d241a3805700aa01445c7807110ee05640028543036a097644e800703b3188442941b5870a0e1c1c0850f17ae17844bf883c80e306d41b98070836b0be442984f3073e0dbc450882504862eec1fb407180e2097417c885309e606d444484f711ce0edc1ee844903b1097603881b5014222220dac2f910a613cc1a58349068e015c02a80510166000c14b825d0fa501c617c8853070a0e0c1c080711112000c3e98303036a1084207888d07561c6c22a8a170fe10c0e17c885300e22224001809b0fa506d64508071111206d42f385af094a0cb4181889484bb012412e430380e2222417c885309e608441098281029a203400187d30a1213d42a68c28836b0be442980030fa613cc1a58349068e015c02a8051036a0a5c12e831907720fa41ae8303112a13d43b7895119aa01cc41244f58a120e1c2c089e710190a5e1c28383052d06d6121849f104901c645082f910a613cc27b84f5014a239c0da8071111906d618c83b307d213e2038c4f305f2214c27b80a500e20e141c183810a26126c39c871907ce0fb41d480a9036a0372289c2f910a613cc27b851188c624ba27ac8a10fa613b417c885309ea13ca27cc1d907b913de20d84130fa613d6123830089e70be442984f1913a001c277c61911410be617c84918c42227222ec45d06b90be617c84db0b921e3c24884b38e82112c5ca42f984fa0d2c1a4834700ae015402882f8892309f43c2849112b6150c259860489230d2c1a4834700ae0154028878d0e462e4417cc50913462e3a048cb91012107162f081c4822b178408a4233803e08ca0bec41305f1016e02d817c884f1244213442f892210ba215c49108550506248814088df1244237442d892210b2247c4910c4d04f6248848e801704f400541338266002a22ec45d001504fe09f800a87ff0ffc005440b8816002a203c40700151086210800a88cb119400541398272002a20bc4170015118e231800a89db186c0054415882a002a275c61f0015136e311800a8827104c00544b3870a0e1c2ed85e70c1a2282181c55906050be62d585e90bd60be221bc38b06320d5a214c50f146a2e4220fc41f00150f5e38c875107ce166c1eb43f7852a32aa1ebc383070e1382091c29d02450dde21483f683f307fc0fc41c187160c6428b419d833a0702100c36f04010dd62ca8c430b910dae2b0836a8093103c024424f880a054a09dc373086d04c605d809b13f204ec09882af151e03620adc37706ea0d1205ec32d0b5d002e00588bf017a216c00385d6817b002c31088be80930c6405e400b849e216c00588cf04e60a04422881502b6056445d8049105a0b6c183c90d19a901260ad81591176002c4678281102a097c127885b0176064c27f80490b7a08ec171c287033707c43a685c882b724a4005c00b02b622ec284824f10b61f6c1eb824f10b61f6c001870f114d056e127885b0fb6000c45385c702b2056c1718733033621fc2878307102a317c1ebcad90ff10c1e1408b5d0bce189a171c24f10b61f6c00188a702b217a43da8553000a140c183415b82b2093c42d87db0006229c2e3815b09f6147c21682e30bd21ed42a98307860e0f5c48c42e389f6000c453873305c60c1c2ac84c713360d72183c60506560a04141881516da1fe20adc5c70fb6000c45384b3048e133c501815b099a0c1c43f842d102a154c1ae850f03e2239c05387f909ab099c37144b38b5a12cc05087330d060f7c182842c899310041ec44b7848e08ba127c27d119e09f412789a31175093e127854d0015093e13e824f105a1f6c12285090b9e1e1c4f788ff12ae229c4b28b970116083c62682fb05ee1eec4368891029a2cc425f859b09562c74479424f84fa23bc1078211134a205445d807f0a9a064c54e88f1049d0be639982f8887f0edc21f42b5856a0c7462244b5959626c2258caab047112be052800c894716d42018c31144e25d21cac7190ea22782072c26501c90ae620083f280530e54014400585720012103c207000905fe0bf8004894313545874123824600121acc3590009127e44f8004891b2824002448b89aa15fa0c9c193000912266098004890b27740024467941e001222dc77f00090f4e1e980048893223c0024443929e0012220cc41000910fe3b08004882310440024039807200120cac195000910de4858004886b13dc00244298a7a0012212c5f10009108e542800487fb2ce400243f793a200121f7ca2f00090c0e181800487d315dc00243d9943a001218cc319000905ae0b58004879f144400243a789da00121cfc5b900090e2e2df8004871316cc002437d8a2a00121b9c51b00090dbe2e0800486db13542bc436b89f200121b4c4f300090d5e27a800486a313bc002433789aa12da19ac4b500090cb62588004863f135418f432789aa148a18ec4d506390bfe26a85c485e30c54377816485af14242c84017938e005c25e41bf8a1e1722048ca3b037e1632006c3b3080a0f6a002c09110be003445580030fbe27c4002400d81423144002c0051192024416b40058122217c00288311092090c144822f10921ff40068283065a024442f815502b2206446c8b8485c317844c242df8156) (ReplayFast.packedGroup 6 0x22e406a8497072206d418c802306e60cfa089c0130fc6000c31088628087004c3f18003106a010c3c38adb00762332021c0130fc6000c47f80431002023c1e8845512b1010e00987e300063034431401390ea1f0c49588c7026a22bc02188cd0026114444340e18622129c17987850f0e1e3c3a889ef0df213845f48a588027004c2d185a70086233449588c7026a22bc0708421081e22e408984ff05fe285c2e488010f0e115447f89ef1566022c109814d02aa0d9c2774113942e200404d801306de044c41a40e1806e004c467825f00862334495813501c20dcc1b789e9106a0e9c0bf81810416079c090843b147e218a070c04301c200dc009860305fd038613880131256231c1c584a70a56038450684be81c3004c2e18835008623344f787870bf203821a2c3910afa163a19ec09b0a5d004e02188cd1256231c5128012827f1e1c54e40e191ea218a009c459110e00dc1f78013027e0384400413f8146148a070c09b0086233422c888707de09c42e48791120600dc00980c901c2016c09f886318a2233c42683d50502207416d819b106a0a1c1c74013826a22bc22c888707de09c450b880108aa004c17580370086233449588c711ea233c431828104e6207442685c90f0a1e443c7875112061d0424e8391068a0cf41b9830f0d5e129c27282db02ba279441a43ef88b2221c01b8135115e108420788b9142e200422a8ab30116044c41a80bb01b2016c1c641138086233406488f518a2218c42683d50486044a009c01304e324ac46380430a122332009c459110e010c466852b0026200448f80a3006e010c466892b118e12f426184a7029a0dcc545820d03060fbc431825f04e2079c41a80c71099004e295892b118e04d445788750f8614e425e8013189914e6021891f119914be01b840f10cd14ae49588c7119e0a041b344598086233409a88af1256231c43a87c308a314ac3c388ff13de233c1408283103a20042a683818a1a0bcc25e85f70027130c5d7859b0956004c1e4863b08a211641c0452b80862334495897d118d14a60a78490836f23fc4f78bd0808724a44678b0b02aa207409a892b037a010a09ac92b014a0edc09a88cd036206da09ac92902aa207449588c7026a04c431c8863082e106c443828592fa08be142878c826b233c41a88f510c609cc141884d10020a24121822e818f090c5098644813302ec04c8135018e018a273c5690ea22a34086864309cd030e15880c3046d149649587d68a4704e4070451b850e12da28cc287051e25ac420451780fe020c1fc412f88f204ba28ac15105ea1302289c85709f323d43eb44f7869a25cc57b44f584fa1e6a1ccc39917de0b4a279c07f032513c6073849088df0d6c23744ef897e23ec252820689d32b2c30644d193f61742266c2470df512d639e8494883b0dbc48841db86de076a1f0c4b515c10dfe223813c8087231c443850b0a9a175c1cc8a3d0eda20044f78043115e233c052841d0c020f84175837f0425010e0f8850b0085081e1b785ae830b071c0c241458bda09f40a2405787160ecc02b41d783ae081a1a8c907060508fe2b0835080a3014411f44b380a22cfa072c05101c9124602888f28223014408842cd80a20b32243c0510e7d0ba602882e8854f0144153427b80a209ea232c0510d6911760288b54888701445bc442980a230ea1fbc0510a550fa60288c0287cf014457343d780a2260a1c3c0510e690e160288b488707014431a404d80a201321c0c0510e050d2e028863c8693014432f405980a201621a3c0510dfd0c0e02886408603014453f42f980a2193a16cc1230f090ae6242816b0c620c6a0edc16b0885071e0ac8901038e001c2f585e90b5226944308a230a3a1c020e3c213038e15640ed89010bda083c4de825f04fa0ae44208857000a322c577824701361f5a15cc20f04fa071c2ac89010bda176c2d1805f106e00142968287053a2a0c41041db8bd217ac34e85a902b2076c2684297850e14b20efc7c70006201a0ecc159137106d6243817b80a21cbc39686ed009a0c4c0ef40b386fa05644d1844102d60b640bd40498716012204bc32d02b20df426640718806122202bc31905710156232845c80a3014402a84ed1141015617c885300a2025c02f88890766118c1ff868280a301c4429849100e2214c13e834b06920d1c02b805500a20e044ab8a2111122c5c36385b1060501c6278809700e20d2c1a4834700ae01540288385070e0e0c1808243048e20943e985c3056a285c36b8889162e0574059895f07760f0439c85af0ea212942744097911a0a5c0da889d0c32228404b81d8836b01c42818297111a01c40da873916c90c0e5608070852f223414b84db10a50a5e14b8071070a0e0c181888907560f9c38c83b98f0a2b02181c0710a060c0c20b83b9048e1f4a181c07106060ee60da82c88607090c1238302852f13ac44e41b5870a0e0c1eb407187d21f4c0388877052e09cc41e827d10a60a04406825f036a22841dc81f10a1e2dac3b587770e32240c3228825070a0e0c0b581930dae02a41f6888c87d301c443b829704fa214c140880d04be0fa42878a5087d306d445083b98c32227214bc3b9052e22721dcc1b509dd0a5e0da88a10bce01c443b84ed0a1e10a42e485430f1e12cc302425d8cda17220dac1b500e221dc12e850d070a)) (q (ReplayFast.packedGroup 6 0x1de187831f154a0dbc54c404780ee011c2e180c108161b5c0b3816b01120e34031822d025a0c7456340898062002c06f40779482011a039c0470b8603040c9823d032e026c0b38073081e0c74039840b01820eec04c8089127e0494223837f137603e2023c09d0b7a2444494892b013a20fc01880650b7a05ac18f815d008e067c459813110b205cc06e8a55116e13f40f8854d023e2b02023c077125602742de881302ae244441f803103fe05040aa804682830c2c623830c808f0d541bc8047033903d641f803101e9047e19084a710d61ee43c287870f1e1e343a889ef0e821c8c63284e5097a164c2b1856b06260d141b086eb0de2106c210804d069622942268b6e821716f4488407780ee02742de891102e624a203bc09d00ee20fc01880dd03fe27f206ec0dd013a24ac0858619116d042e04e883f1166204c018887d0262216407180f580160642071c22f1581037604e85bd01ad01de04e883f125622cc04e85bd00ee035e0b5891080ef019401b832110d61ee418f84a709fa2a1c1a0833f116e106c210839100f601dc56088a5030605743c287870f1e05343a889ef0e82138c272856b06261bac3788385069611dc24d409d8262216445c80070192027406d88b3014a261c31c821304be106c0a6815510fa204c05d89ab0a1a27c40c980e30b92210c3c287910f0e178414786c9120627bc12b82d3034623ea04ec13110b22464052805f1149016e09888510496032402d8031107e221c49580db056a18e443e80d7082e172407a8785114620ea02dc13110a2092c49580c900b6036c443883f10f602ec2e3831d0c06026c06c82d50b92002c3f7878f084e11543a08793127d016e125892b110202ec098809d1356036406e811f082e17243c389ef12ae042c1098141029a016c4ff815705d626a407c424b8a0e24c2112c225082d08d61598235064a2332072c18b01c908b601b842101bd08962e48acb15f508761888507072a2762099c00b0266018a014c0b10052136c3f54029843a1f1405782450b9a1e1448a878f0df21e4448187190f521fb414a8363059e08b4471830f09be0744240847f06b213ec3b283491476249c0148978843b02c406488f50fd624a40ac80db0433105c288420188422b120f7c2450799069e0d3826b0495069e5ec8836816307bc058829d052a0a1c4b581a683df11e4057803b0f0a1c641f68245016207bc15182a50f1e1d043c8864b1212262c49341ef816211e456085030f0a0a2c112862e834f1f2c09b88ce816302c40d341ad92ae04de139827d106d02c60588243048a06b413e83ab026e11e40f787390f0a172410e879d0f461c7c356898f0432135c35985e10401087613e8479067208064af81e883df02c41218245035a09f409b84790e32256c4c783390c2607a426c8be0826f07bc2f08137034e0eac0588243048a06b413e89a503d2115438985c90f0e23fc1e58a67181107be09b81a70162090c122821d0f0a17240d689a50e2504de0588243048a069c0d68321077e11e41f18373026e1c644ad821d1462263c19c86130bbe177418783150ac209f44d286eb06d207a4026845506be0844107808b02e22acc186833f0d0a0e4425a41378e1a02c41218245034e06b41d5827d026e17840f4845504b107a646787c5152e1f2a09bc0b1048609140d381ad04fa1e142e487390e1a0c841d5847907c628dc3ce87a30e3e28c4356898f04320c5435989a50dd61ba40f4844d08a60134254813683d30f2c1e4849509760d8416341ad88f21f344678b7104e6115459e8836834f02c412282430a2602c4050821302b2255c121899f10ba09cc41b833913861e7a058c0b114c105fe0c7818707ad04de46787dc816311e44ad8a370b9a1e3c3a085df122a26fc1f187191462184c2ee88e301621a3c5f18226826b17842e4878512b628dc3fb861108ea183c2b08b4f0f1e1be43d487ed0a5a05ac5a685650a021df426e843511da1fba090c61d1002136c2e487850ea21c6408285c306de1fdc3cb847902ba04dc356410588822ea43cb40d187061e2a021c16b0401008e18080d10691004e00987e30242000c457802312e2231a011c12100261f8c00188af147a200414c884d13ea20744ab825f008604d41db8213029a008c466824709fe173c37189c7034e12dc3c881e903de15242a881ad05d60a3434b8b3307be039c22581048047004c3f18121000622bc01183b7008627d440e895704be06c453e888706ca142c0f8854d080610545518bf111721dac14383110ea22fdc11c413580261f8c09080031391010e01184250882233414380130fc6048400188af0532213451e80428243218c606880110c6008c00987e3133e269413e88af04220f04041807f0326256409088b90b8616bc24583370c0a0d54237412187562bf447f878715b62b04466406f82d618c2011c0130fc6008c457899f18f6218c41a895705320a0c42688010512081432686d9122a29ec45c806f096e2332089c159060a0cb42674043896e2002011c0130fc6000c43188350046303440080430c422332021c08f0006218c43a87c3048a00ec3c8864b09b62574028402380860bcc44382f705d6004c3f1800310c620d443a8113119a091401d87850f221e1c3c787510c9623fc3a084db181a1424400808f12ba115436382df165e) (ReplayFast.packedGroup 6 0x49e5da82930451047609382c503be055c4f88804815702ac4db847d0239049e408812702af00cc401807b02ae1b744a882d082af00cc401807b0486329c04aca3d0fc9005600183c5176a0c0c335867115ba0f241e580150129036e00180da82970b8462c802b04d10506350830280570744286852715d60cc4194802b09be1df2098c543098e131411f858a825f187440340d3882e054a062c58d0282162a01fc5cd00f500ce0b48033007e027630e881c807f0274054803f1016055c0a58785018a1c644fb409d80660274303803f02ae0efc03d85c7047608f4158812f102604c40b5842f063a034a097c07b007e202c097816a813b00fc405807b06de170c0978812807f00cc01f8157013a204c1d58169006605c45c0881d075e03720b8c03302df01fc4b2409d813a150205ec1c70179027601982b3103a0aa440285e100f60a1c296809d006505a626d803282af20444cf8032829700cc03d85c90a1a141c0598816813b05ac1b9809c828301b4232410b82ba1a540b540e9894e15a438b84bd0646162a061c4e109ca07440b140bf85d632ca019c10b101600cc408880700f602fc2f381c70bda207440b88050a1a0a3c4ab8b67096e1f1c31c822500e502fe0198811076e201c01988110216202c03d80bf103a030c1b785c30a0e204c07487c7048e17443c2895b1682049e14c880481d303a403d40c3900e00cc408810b017e2074405807b01861f1c24f807301d304bc10c40c3806620442d78807021602fc40e880b0186028448c807b100e091c085880b0a0e17443c889030066204424580e908d61f945908c51100903a603d82470c0a0cac0a08b66818701ec12385af094a03a405e80a107a6205c1ef850d15760bac3c88787120627bc2608a19029a20145908126817f01ec2e3814b017e03a424f80c2817f16f40ab87c7014a246405f80751221055e03d814b0b8e0324276842d0b7a02841ee88e70eba2fea0a5c80b0296028448c82cb00ea18c20a5c5bd0b5e129403d80e9017a028420283d3102e1f1c1ef850d048e2aec175878713de1482085c80700662044075810a82832c84402412d88c6104c16041278fca2d9c491411f8c1e184c2ca8b62821701ec3e3824712ae097c1398b67100a028410983b7029a0764085807b09fe173c3c3878f13de1d044ff88fb05d60f741ef841308961b8c2c3849c821701ec28d844081d7106c31c4033900e01ec0ef80eb00be207405f811f05761034019810b0462026c4948603123203640a6840f102e01e40b58173063e13fc19f85c905d6286a085c1df100e017c085881c823f201c02f881d0b7a259c0ef40eb83be0efc403807b0b8e01cc1f1805f103a2b4c41f8031119e24a410586030176109c09980d881d30dbc341846908be112442540e5866a082206fc12b027903765cd8bca8133117c4cd407b903618640dd881c807f04c43e3403d807e00f410280e4806b15bc0c786990d9a1a4a005c03509b601ec01a80990016037418f88b702ba269433a827d118a05c40b98957042222b4215808b13d2070c44240dd81ba233403d815d006a026406f85a50bc2049c4d2827d118a255c2a088ad050e11544668bf908e224fc18784fd1071037e01a82a90a81037630e803481a70fe41fa8445027901ee01a807b133e22b203dc0351706233403d85a3181a1ffc13e821100fe020411b89cb050e16942f084db134e31ca03dc03500f618c445b8159118a026411c823d046a136a03dc675006b002c3f08861000622b44b7807b006a218400388cd00161f8400188ad12ae05641058631076e2fec061c42d09d901ee00587e110c2000c4568007119a028410982cb00161f844308003115a255c00388cd013205641058075876e1c3c2de85e718a216bc19b835b0a7603e44eb8231018a034c30b403580161f844308007119a2b4c00188ad12ae16f403a80990eb2018c01a81790302056410583b70bce16bc19b83550c020cea03ac09900161f840f380dd110a030c43080070006233445685bd01be255c56987590472097c0fc8063050e206c03a807b01d223142a684fd0142084c0a681770c620c7c19f82eb1236130a074c51f02b22eaa06ec0dd018710ec061816f0ce9037600587e110c2000c45680dd01bf05bc4b740dd90c2001c46685bd03ce1d640fc896d10c2001c466800b0fc2000c4568957103616f411c82870132141412f88c50a9a037204cc00b0fc205ac1b7809910c2001c00188cd115a064c22089570eb22b4c074828704be03ac0f381f91036179c21f88c50a9a047c06f8884823f0dcc5d5820b010e112416e8333128e0da2075c861000e2334220840d02d603ac4428373153d03ae3f08861000622b44ab825f08820a1c00388cd13ea06a42f3881b087e23142a680df8a1603765f884ec8133030404c888481830dbc0b583730472027615882af08762a7a04cc321057223144cf800b0fc222b404c881b02d602740478126813b05a427a89b4813305ac1b7891304f1002e0988861000e23340ab8099026221842d28929000e23342de8073107e00c405d8911047605ac1438a4f017621543ff8007119a16f4488815d103609840a681f10f8221cc2a684fd0136036400582d30db21b6c370875102961aac4f7874118ca06e414f88df0ac600fc2484099833e277a044c55901d5)))) (q (q (ReplayFast.packedGroup 6 0xa040f6800f02d2155c23183f106ba02643e88413031e239a04cc1ed09720c840ce830b013106760f683b5097205b40c7c0a103d9061637984be83072d74007418193ea003a0bcc7e3000e2a7413987cb051e0a04007825f06861e420bbc97103d905d6140800e82db104c2318cb482d3118c302414b8b26072c2c5414989d217220a2c3b511b504fe230800e826b000c3ee412f8fb2000c45241238b8e16d40d8800710b1048610182a3054a02bc23c856913020a2c49d86790e721e7c3948909090e2f4a08ec8e107ad046612487cc822b12b4299411183b60dbc0b584b0821b0e840ba82d681e3081414e8692815b02b4048402b805618843ff40ef894e0bcc17b827a80571fec015861d1001038612280ee805700ac26d409587660252015c0e10fce00ac077c8f50f8900ae01487f7053a178410287ed0f52091401d83e10f0a1e443c3878f122a256c05589ef0df2089c170826902ba15842b284350fde00ac17982f505de0ec2070c509058a2dc430e84db12ae20043fa81210a120a1c15780650269033e37684b281871874009409d855225aa023c4a70a1a011c48f80ee808f129c28689af0622129c286814f0186011c38e87190dee1e145148243048e0272061c7510771011e188850d008e0974353404794f21434253814f008e090c2e7878713de153425e4047862213840e881070186033c35282e70292016408c8cd2804f129c013897d0f0e27bc07787850ea229e428686e3008e053c0d580ed019d011e4be878713de27fc175802712fa1e143a8850d01c2011c07180a108c632ca023c0e30eea13b445740278a1a009c2e4878713de153452c402781c614341908a6f0486091c0788027008e1f5c1ff87d881e31f24415824f1051009e02387d7004e1f62077c50d0a29037606e849c81bf11d44a040dd8866126a06ac34b03f5033e18884e103a208ca05ac1d3039d0276061888b0caa1a9204ac3ff04ed0036006897110b900362fd8601007e1fac42787b104be003c09b80a10a9a142404a8821040a0edc1ed83df05d617243c287870f1a1b244ad89ef0e46130c25e84a50b2a129c04e829d001a045434981c5189e104c0d080e710a205b42c9409d90c60e7c2d740958c661424007854d076e01ee27789ef027d003642787b10162216454883b3001a21441ef87cd0a16172417582450f0a1e443c3878f122a256c05589ef0df2052a036c1f30df9013e3f180b10fb1012e2b483130de21bb4025834d0b1a01b41cb834b054a10a2025c5470a9e2bd44a08346808b153c2c5403f8e1e303442b4033838e11ac592846d014e00cc02580f10d3900ce23589a90309002e0058832804b1784091400f812a03743f2800f0066200c03d88090f5605a440881770f8e00940478183031e0142012c033100620440c183ab01ba07243f2400f801e204c08e88070066200c03d818301620272007c0dd0066200c03d8025081e1f1c12284011022101c19088090fca1154047803f103a00ec3c287910f0e1e3c48a80ab0c9623fc3a080cf01aa2bf44ed8497093a02a400783a90b3e11c4035819505f20a8c088403f823a04ba012c11d100e027403d804504be00cc401804f004a20140778025100a17840bc807b0066200c1c585cd0f0a245409186470b5a02d2012c6070306011412f802506320e2c1dd80f707b2037c1f940258066200c03d8503004a0b24281810c804b01ec2818569030617b40bc83e30642011412f811d0066200c40487ab050e0a941518145102e009401f87850f1e1e343a887410e461384062830f0626150c0c086f10c0a11c41a5844b07421262012c07b0a0615a42e5859b094a011412f811d0f561e1c3c688ff0e4603142a186050896132c01282eb079220420c0c25b07e9051628185690b961e143c6875112b61c8c0a2871682f301ec0c183e306420474019880310121eac27d851f06e6205c2b484a7012a172c3c2878d0ea2256c39188e5021a1c5c15281458626031437685450a9612cc57a85df166d04364ad89150ad20f842cc810d04521f5430940ef808a097c03d803310060a742f0804f07c102d605483d8812b011412f8033100601ec027c24502f1011603d8169102204744038033100620243d58181048a060c30e85cd103a1e143c887870f1e1e3448a895b0c9627bc3a08723016a14240228453089a025402780ab14760244249858a81570a94055404f8742013c24d409582d206040c18811008a11542268453012a00cc401807b048a17343c286c9122a0474403861d103a09f440485430c0a0cac2ed8805040a0a741fb8646809f0e84027844d08a630dc1a6858b01aa182c1e382cc808b025405a8169102200cc401807b030209140c185cd0f1e1d043c2895b0d92245408e88070c3a207440487ab008a06743f28805065603bc0a24095816a05a44088033100601ec0c0818308960254022c509048a05c4022419d840a0a742f08b4d05360954129826905c210e42988ab4816b205c08e89a5100d019e102829d0bc2095459582e0808b115404785cf139a1e4417b82fb0c961a5c06a810900ce011405a865a831f12e403d880b13e614344e640dd823a201c07d80dc8307047426d880683030474403827d02f3233c3e34177823a23d44034171848a1e220b4c11d133e201a0abc751122a23940b0829111d1) (q (ReplayFast.packedGroup 6 0x17342f38247057e05e40f2848c818f0c1c32240b38fd607243ff80290fea255c12f815916ce25fc0e381f10fd210fc06387e6813b00a43fa81c90ffe13ec284850f0ff6044c3f740438a1227bc47f8a53193617da014c09d00521f9c05980d700861faa06bc0b3000627c43e24029816609340b780b3013a1fac13685ed03921ffc62880df126e020c04082ad03462004072802907161fda059c09d03921ffc0598b710006017c3e28801073e038412180d681c302cc5b88b670fd207243ff85cd0f22240c07082db0fcd03860598b7100061f1404e849e81b3178c3a140b38fd203643f5861d013a03843f380b300550386400809d03921ffc01487f707161784070802b0b9a0cb41be82d881af035c3f340d98006233c3e2409d813a1fac00187c501b203d40ce81aa81eb02743f58003049a03d2086c47316e903660b9809d0fd603640018289021905ce04e87eb03921ffc06c82430df505be00180f4821b1fa407ac27303d1036604e87eb00be200406c87e7013a1fac00180f50f8903663f3809d0fd6000c3e2805f100216f40e487ff00e606ac1f1883f063e00c40b7814d02b21fec27f84a701c6026c05d89110fde03640b9810c82df02743f5800312521f1204ec09d058a2dc44d1409d813a00ac3f4409d8ff6187440081c90ffe13fc26d85c90f0a1d443cb815d0f1e1be43c389ef058a1fb43d4809d0fce0384058803f06420bcc4138a5907360c9c0a6854d066205bc47e41a7834e255a0e4c6210b8e1fac00386191001070e3e8800310f501f603e8ab28377208441480030f9104d609a88a881df0bec07741af92962f544ae4135826a21720cfc155042500360cf800c801f327c00740cb8196003a081c103001d06ae4f3800e8353119c00741a584ea003a0d1c19f180903de0cf80f68343067c5d5419d833e1dca0b7c1fd001d05b62ad800e82ab0554007411f876e118c10a83db06f605640b6411782de064a086c079123e17bc26040df84de003a067c7550f2d01a623a8bc880cb15a42818148809717745ce402d805a26943ee402d80ea18743f1862100ca1f843e5804b0059019630e86210fc606843f0404f8b46068a025c3210a1200cc3d380970f9a013c2b484a70096085c03285c30fb22a7423c819d0f0a1e3c3c6875112b60a2c3a08723023e045c08680b5054d013e04b87cd0c0e00cc03487c9009e0e2c0d181a10f9609b40f0826f18a20cd40408c0480d30dbc032404b8a1200cc3e480b1058a1e9c3e78ac1007f129c2b487850f1a1d444ad87230e2e239406f831300961bc437686b70966162c2c683a103ed00b601987d1073606fc3c7878d0e821c8c01689d50a861534007849d08960d3a016c7d100661f240df878d0e461e3c3a086f90736142405882c50f9e01a401684750c5212543e2844d007d00b61cd802d0c16126a034c0330f9206fc3c687230f1e1d0437c878512b60e6c28480b10f9e087c067802d0c12126a016c58b0b2212cc3768653062e0ca419782f500d200b2067c7c9006606fc3c2895b043e1e34391878f0df20e6c28480b10f9e1844307847d0ada06941948331062e1df40678c36834b0bcc50541a1830201d43e480330f4e1f3c4cf87d7053a153428481a1034a172422982f7072e1e1c4f7865d035e130a0d2c29d0a9a14240d085c908a60bdc1cb87850f0e1b244f7865d01e2069426141a3838e1f744fa800f00ea1f242f687cb0bce1f8c14e89ed06be00cc3d387cf034205a60b487e08343153428485c90f0a1e344ad8723169a2d3c10f850103e60f9a0bec91512b63164307815d06d505a630c86210fc6044604b87cc80eb01943f080750c321f8a03ac0650fc2025c502406580661e9c3e780750f9a05e43eb809d0f9605a40d181a10b921e143c3895b13de05f43f185e1169a2d3c08887dd08820a1c157821f00ca0e141a441a380ea1f340d1861d0fc5068e0198ac10f0a256c03a87cd013a1f2c0ce8af70fb20a1c566416980ea05a20d0c50f01821f420cec50308f217842fe417d80ea18743e6417980ea26820bbc1f10a121b8a03ac0970fc6179c03a87cb04e6314415b893680eb01d414389f5001e09840bb89190fba14240cd417780ea0a1c4fa800f04c2244c0b58503033501d65668441012e1f8c281823b015208e40ae8ad30bce1f6410e8ac10fa21e1438c875100ea185c2b0836d0942042c29d87dd02b2290a03ac7d9015211c409586ad00fe1f5c48c807482d3053433a87cc806713b426d87e300661f3200ac0150451025e0d0860702f2025a0a2c0a1195e003a04ccc07001d025e0bb87dc806700cc00381c70fba07b40be87d10a1a17243c389ef08c627d4007854d034625ba019c1ed08c602643ee800700660cac3e585e1051e14b404b403382d207b423180990fba001c2a185530ab61564007835d03e205143e8850f0b921e443c689030e4616342b4803303ae0c6a0b4c1ed000e0ffc209831b0fa2143c2e487850f22256c4818033168207d43e5403383da02643ee8007090a1f2412181690ab617fc007803303e21b143e2416983da118c003816906560a043e582db001d026604c819d0f96153400385090b921e1c4f781ed08c625fc0d1c14d098602fe05080be8343255c0f6419d8a9a001c28485c90f0e27bc3c8890303da0b6c3e4818f876e1bcc2774099801e) (ReplayFast.packedGroup 6 0x2ec0c88193026601e418f824b08aa0382062c099014e099c382800f1902029c1628243018a20bc05283b701d606941ef830b06a602ec4d6811901f208ea08cc1a5036208ea07cc12501f1029e16280a70022084204dc1b904710266162819f0132026c09a40a78146029c09a40db8b921e143c7878d0d92256c3a0872305ca2d3416183e70692153c2a3804c80830e4c0204047892213c42f28c4e804f1c4c462850b1109003e06d8007058a003c1238957022202941db8027083604aa013c0db000e0b14123811102a6036c003895704e605d4023846308960b141238111080a009c0398479092e02ec39c819312b6016c07189ea808f001c06d82c5048e044405283b7095e0f7c1ed82eb082e009c03980bb0326016c0238b9913d5009e00382430b8e0e9440f882b105e23dc4be400f801e048406d400f804e07540ba800f01b5009e06d8121051e0a5408c80db000e009c4118893105e264c2868ad90289009e1478295050e001c0c0844104ce25ac41d8027108d04660918118827b02944ab83b7025718041ed4123800e171c16281ca824300440538210823304b406d40fd800600ba079c1030f9a1f2412187e0818b1f74123885c80af100402b40418aa2115c02082ef06e1021613e88d4810700b4122807f032620ba032c5090b01016610b802b10c214242e4878d0e46256c5a687510bc2213c3d8856915ee01943cb82870236058c11c86a50d42170c02c885908fe12cc06281f30b1901c623880a9032900ae56d808302120464015827f038e1064201841510a2216418d878307120f3c19683b706ae254c103815d106e2cec410402b95b6020c08484eb010a0c84038831d0f0600ac079885880e3021419084eb02322b6c041810900e2216418d80fd1042094409040fd82d60dda038c08300e20422059c44906110216041810910a21064042848880af0ecc0598057038204ac473813c810b020c084841909d604641248adb01fa021410d882102432f040d640f388062e7a042c08302121d6c428878310b203cc251812b073a04f2041c0850242020c0ac85ff000904860418b7110ba021409088510246107c24441238232023c042845515b601f41fe88588243048408c4083810a08442798211010a0e24091885d010602f2091c2110232040c410808b013e13ac0428119139e115442883fd15b606bc42c4121939e13aa042cadb09d615a4090808510b211e4008813708aa17846108496810b2c9c0424121824216dc275808513462c9c2d0412189d60464042884f0f622084081812101fb21640918904810b2b6c4288181010a21742a68a590e961dbc4ea84ea810b046404281031042214412481590c2a083c0ae84eb07362dc409b86c708623162042c851030202140e7885d0a3a056448c89a3011613ac1cd85ff16e2134c22a86c705d603f20e7c54d14b21d1c3a587510ede1dd44ea8408810b16dc2b4818112c621742a68085073613aa087c30f0632043c42c40fb81da0b3207cc0fb01f100461418010813f027c00840a3814600420e5c607091d072630382be827b181c09e41c38c0e15ea009c617002506e615d801283670af400941b1856e004a0d5c39f0025069e2dd8012834b16f400941858bce004a0b9c26502e500f6132803c806b178c01a407787c601da00bc4a7002d05964df8978801b0efc006405d88aa0172015c02b0361051e1218ca68287151c155413f89f20422064c6190191040e115810281b7036c0174109805e215a081c821028e091443040978ac22b44009405d811e042200ac20505120052017c1a7028600bc4148185115a06ac09f884102ca233c3eb8159048612e404b80130bce140c2e88b850f221e3c02e89030e82112c6538a63002221ec28f810282cb097c0178829030a22b409f88410512050c2668524827f2e1c0a1402f83560614456802f108205943eb818104c206ca081c5e7027e06940818b7c8367140c52841659256050a017c097005e004a0a0c14102c906ae0a18159128a00120d3c097033b13b40094185812e060e30c80128287025c0a185891159050e0a1817f947a00420a1c18103e222a4284826702fe050c53b87d682ff060413388a9048605da0a1c181115214244148097002616f4133819b050e259a04bc14310822a5c00881810a3207540a18841000e091c4f880968287050c1308263112d050e003828f099a050c04b4069889a01a20bec24500760d643c24179809222da0b9c1b9036601040bf416f8b4e16b42f0817c803b0a7400e413990ba036c454413185e60bdc17d8386825f023c330411383862142080c12f10b103d6410805f105103960038860814f029c00840e18d0a25441e481010b91032600985c7000e032447a8118818f04e4008402b8b8e001c4288783024500a60e38182802300a43fa80c700220b14015409d85d61e34391878f0df22b8c098402b8056069a008c1c90ffe031c3fd809d094e13fc01487f501c21e1c4f781850022031c2a687fa81c307243ff80c70ff6307c04e40df897e12f40a8814f05f9035e1a58736818f00a44b887f4801f028400740b38766132204ec0b30ff602743f581c90ffe00a43fa895704be2d9c139854d03e21fa406387e706de11040b5828701ae1b74641841d02f1035e0c9812906de00a43fa87eb03921ffc3a58951031e))) (q (q (ReplayFast.packedGroup 6 0xbc2a6897d0f1a1c8c2c585650f0e01c4034800d029e05442484023880e0eec09d4017801600240178a9d0f1a1c8c3c389ef0f22192c3c28751122a02642a68569094e29c400b88e50b1a162c25e814f03e60d841d183e900461c24152816480bb002401784a90285014e005802f0a9a026400485c90f0e27bc07680690f1a1c8c036800d0f0a256c1ba8b31070a2d2c0298442806b06240c683508017002400580070c42018a00fc02f00120a74067801f0069002e004800700c6267c004807b000e018c45680850016136a028c9150d921c6463380f103160fac0c382f0806b00bc27e84a7040a00242f0854d15ee033c05c879d0f42057c359870b01dd002e047800900161f04439800700c600bc22a807d116e00d41c5807f0b4a178414e826500a22fe423a80810d1a1c3439c805d01fe0b0c01e8a3b0d961e7413440818bc2115414e8bf908ea014413286c912b600f45a6804b00ba13744e0873b0d8d01fe13e85ed18a2078419a8081034500d622a8009000e018c13e800b0f8221cc017854d006a16942f68c5112fe05345038c6f126e07ac0f987470e9e0a1c4ad871501fe10a201ac02f09fa129c004854d0bc20a741028265006a13dc0678bf907420e5c0b089e28073108c01c843703c6070a03dc009000e00c4031407185e62b3c2e4406581a60422009c95b122a0a74170864702de01c2006c4530aa2026a004c0c3033a00bc0c0817f00120194428807b00261e1c4f7800c802725f4031400d830a018c00687cd139e04240d5839b0a9a1434015818f104203cc0b8803b0896113c22b87850f1e1e3448a87410e46126c2c5814b08e215840098287017e03ea006c0630a9a213c3d881bf0f0e23fc4f78381001901ee428839b00c600bc2a6850d0f62129c5608a710f0e1e3c3c6814f13de1d0439184bd0b16158c06e845c80cb00240bf8181033a00bc02381ab00c614242a6832100561ec40c280650f9a01ec084807f10b22a743c887870f1e192c4f78741031e238446f882101e6257406f808d05d101fe1d984010166075a03dc06300ca1f340c2804706e614242a6802b012e03cc0c9816b00fe06840a6808700f5025e047845500c6018426885d1143e216423887870152065447f80b680cb011c03185090a9a016c006c109001a233a02dc0630f6211542e487870f1e23fc4f781b70e820bac17b82fb08222164559808b0c6612fc46f82e8808f018c190884f0f62016c02387cc80b7129c284854d158229c43c287870f1e053c3a888ff13de1d0425e88e101be03bc57e404780c6129c284854d109e1ec40238109014a106c1db83dd05d612f44f787871581011e284854d08aa2b0453887850f0e05340a7875111fe06dc0778a5d079500260bf8181033a00bc1338009008e0194284826700b6025c12180a3050a208a051c2e30881025e0f8850909a9016e2e380e300b60e940bb4047801200bc0bf818104ce011c032c02702ed011e01b800902fe06040ce802f030a011c0d5837300ca0424052841b076e239c497815b08920d72032c1ab04ce1154284819b0b920a1c3c7878d0e821c8c24b809700c9011e017854d008e04240528213029a29c2023c4a70a12153413384551582066c53887850f0e1e3c0a781510ea223fc3a08107016a2e4c1618497120e046c18140278b8e091c03a80f2801305fc0c08267033a00bc01380470306002c3f0888504820022023c18102fe009c01781830fc2000c08480470b4a314401381830fc2000c0508108808f1f84005824104ce291c36d89ef000607c42a68917155e22dc0d3840101422a441ee860105ba0bac10a8449029a13f4261402782fe0604133819d005e07c40238027021202940648c51001622142d282890731009e023818103e200bc2a6817f033a060c0138aff1109011e0c0819d02fe011c08489b30279011e0f8802f0a9a099c1df8455037a002c43987c1119e09cc2d2820505120b4c36c86db0dc21c6435588ff0e82011c0bc83ab0146296c08682c30f2a036417d852902e5011e0f8826705120b4c36f87230db627bc36c86c9040a15342538c6f09fa12f40a781510b020bdc2b1804680f3053403c402385f2008a05dc2430212000c22a815512be0b0c3d387cb0baa022c55983ad0796167c09380d4813f027c2ea40a3976a11ec356409b85ee06da03ac1a500e90266284802e80ff069403f40838f0e23fc4f7838080ff059c04d4079813e0832039c0c701460802031c02b10c1014623e8bf8807314dc29a8422805f00bc42e84db00c600bc42e827d00f2231401c88ff0f0e233c3ee8051007620ba028c079118a00bc42e896500fe2b040c94039805e217413e8099005e217401c808b12c900e601c8079118a2b0422a802f10ba2acc459838b037e17344408965067a020a01cc079118a00bc42e886f0f7a1e3c3a080c5017622a403987dd011e298c5598a81110222cc028882f0072150414b80c2818b115445480bb805e267c42e40a7848a0184028409992ae22a203cc02f0c422172039c02f11ea2172031c02f10ba00c604f8964805f00bc4628007030500be16280c5026a00bc4f88846805f029c04c802f105e090c14481cc805f0b140628139026a06944b380a7018a00bc1628135027206e40d9806300621b74143809904ce088a018c03100e60eac1f189510b92) (ReplayFast.packedGroup 6 0x66200bc01f000215a40038ac10f0a1d4428184e30f0e23fc3c8864b12b60f8400b82210785002600f80010222001c005810915821e1c47f817f011e140c3d8884f08aa00240308a1f1502208408080a907c20a1c0cb401d8002007c003817f0b8e04440058109011e2b043c388ff006e010c0ba86050396112c02a83d105d6011a00dc0010a0617243c388ff0ad205242968b610546035a00ccb690089005e000850307c22cdc6308b5702f62d82002cc7f000300042e38005000e060a002c6210001000e22a806901b50006000836f02d6244c016400180020674001800109b60392001c031000a000c0d58037077a00fa001c00b0002007c084805f000604dc12f80f5000a006c02a803f002600d401b8017125203ca00bc0310b9a1e14364895b004a169c03340038002007c00580f50212017c01a8031119e03cc019803b0f0a24540018837004a00741c581008007001401f80f70081000600181ab006e00040188005077a0082001c001003e0392000c01f000200340794001803e00040d58003002600bc175800b021211542e6878711fe0f241d4803c8007007c00081ab192e002c0188013006a006417580050036005c0208011006e04242e687910f0e240c47f803900060b6c46787cb12a608541d48bbc807300c41de8a228003007c0058109006200d40098005003203d4058805f10b20e2c01c88510a1e00040df40058026001201cc03106e600e2000c39b0001002600480a680030274000404781960002021c16d000101060d48000805300a4000403f8112000201ec0bd000100de0e38000806b0df40004005800a0002018c32d000100be22d8000805b24640004023923a0002010c9390001007e4d280008037154c0004019899e000200bc5590001004e0ac8000801f147c000400d92560002005c9710001002625c8000800f001c03140018302003426d800d0002002c04c802f12fa0e6c3c786f90036267c005802f0a9a00044be878704fa010c00c813f0012045c0104009805e15341cd800b013200244be878d0e46162c2b2802d00da1e1c4f780ed0f1e1d0437c878500321e440588245015628e403e400d80160264017854d0b921e1c4f78013021200340c785fb12ad0036004800b005e0264000800f001a153400b80330b92004c08487850642171c41080f3003e0284011402d8012002c04c807f005d008e2318837065604dc08f401f922a007404a885880331e34391878713de1e143a8800900160264017854d01d1004e004800b005e0264000800f0a9a17243c389ef11fe1ec44278071002630540a6801111f1005e3d8884f0642233c5b880650027020c2e4400d8012003c3d8884f000201ec08489570012002c04c8001073600bc2a6897d0f1a1c8c2c58565029601b43c787410f0a256c364800f0f62213c5b88137008218a417289e301210006000800d09b500060068009001e2144000882100260024007800b005e2a743c287870e3227bc00b844103260dcc0b5836f0252006442c891300ee31441b481e5039100661b98437086a0cd40f281c2802f1d44004800f00160264017854d0ad231bc085814f0f36016409b40018012003c428800d0002004e0968108800300bc00580090132171c10b800101e6172c3c687230f0a1c640068033001e21443d8884f0a9a005c1b9810f002621640f780af02fa12043058aa5054616340f989268027002c00480990b961e1400784070716004c09b8019029a145c10a40198f0e27bc3c2895b0012002c04c802f0a9a12fc1ba84a500450006004800f10a2003421080010a220422000c009001e233c09b829d040a178412f8851006e003421080730f62213c0058099005e0efc00f8373009221641d589e90b920c3c3c287910f0e1b2438c895b00a2036447f8bb1189e071401e83fb05da039c2788ab90262054404980010031003601f8047001600bc2a6800d004219d44b2814d14e213ca010c27d18550036004800b013200bc2e487850ea2003401087ad0f661c5c060400d805e1534005809904fa233c2e4878713de003401687c9009e169c33a814d09dd0036018800b013200bc2a680090b921e1c4f780ed00d21e34391806d0f1e1d0400688ff15fa023c22a85970b3631344ca84bf05f628ec0a78491006a1992023c03f0012003c0058099005e153442787b110a2208402381110b921e143c7878d0d92256c3a0872300da012c084895716e204dc172805d169a312408e404b805e15340058099001217243c6872300da1e144ad87510e321e1c00787b1109e01a4006804b10b211e40568cc880970024007884f005e0f8c2e18105050e012c1a386ed06261c5c03740478a9a03ac467810916e2011c02d403f80f200fc13e8009001602c4029805712ae229202bc27d00ae255c3db405784fa1e6c02b407f8ada2bca02bc00b005e1534538800900160264017854d071600b401d82450f0a1e443c3878d122a256c05589ef0e4612fc03684a50956078403f883b00ae210203fcc59169a0502029c03f00f209f400580990b921e44325807f0f36014a03fc7a7048a31a458a407991ea00fe004800b0162085c0078099005e171c42787b110a2216403f811101e600ec3c2803f00ae0c64084801300a6025c09b807880ff233c5b88047009101f64f1849a80f7002400580990736)) (q (ReplayFast.packedGroup 4 0x40bf81f103b90006000801f0016001407e80330b9a1e3c3a0878711fe1e444818785122a000c03a81bb0a06055c00381470175001e000801f001605d4014844b0212001407e80330b9a1e1400180750376140c0ab81550f1e1d043c388ff0f22240c48a87a7013e00543e54005803e000c3e6802d0026002c045820f0212256400f80010056218412f8503109e17243c287910f0e1e3c00881370ea21a5c47f874108aa04bc3ca8a63092e2acc5e181b48007007c0008007022205fc00e8003048e099c21e4003803e000400385030ad21ec4427811102fe0074009800b0212023c56087850f221e1c3c6895112b6192c47f872300320014081897f106e17840978b4d15ee0a8408a8b3707ae01340f9872d00061644241806b09ce0f940664005803e00042b4801d000e140c005810902222b043c388ff02fe023c3c6872300321e44325878512b62544009884f00120014410820f026e17840978b5b022a2cdc06884e707ca287a002c01f000200242b4801d000e140c005810902222b043c388ff02fe023c3c6872300321e44325878512b61d4438c80130f62213c00282df026e003c0898beb1712006c2ca88e5090d003e00f80010ad2001c2818ac10f0e23fc3c6872300321e143a880370642003c01188e5002e2a04243844b03e6) (ReplayFast.packedGroup 1 0x1a0014000800b01fa05a2000c01f0002000c0138004800300142e687911206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h44 h56 h58 h59 h62 h64 h73 h84 h90 h92 h122 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3979,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z1225 84),Z2251,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z4108,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u126 (R u90 Z1544 90) 126),Z2401,Z3437⟩,⟨(R Z674 u16 16),Z1749,Z2650,Z3666⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R u56 Z2865 56),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1352,Z2267,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4130,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1569,(R u128 Z2473 128),Z3501⟩,⟨(R u71 Z736 71),Z1818,(R u84 Z2693 84),Z3724⟩,⟨Z1077,(R u56 Z2031 56),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3884⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,Z1400,(R u101 Z2310 101),Z3332⟩,⟨⟨Z529,Z4152,Z529,Z529⟩,Z1604,(R Z2565 u58 58),Z3578⟩,⟨Z808,Z1868,(R u101 Z2745 101),Z3762⟩,⟨Z1125,Z2122,(R u121 Z3040 121),Z3933⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4076,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1502,(R u126 Z2365 126),Z3385⟩,⟨(R Z598 u92 92),(R Z1653 u92 92),(R Z2615 u59 59),Z3618⟩,⟨Z935,(R u37 Z1906 37),Z2806,Z3805⟩,⟨(R u71 Z1172 71),(R Z2169 u122 122),(R u57 Z3118 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1253 57),Z2255,Z3225⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4114,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1554,Z2409,Z3446⟩,⟨(R Z678 u16 16),(R (R Z1760 u66 66) u97 97),(R u56 Z2658 56),Z3690⟩,⟨Z1027,(R u101 (R u71 Z1988 71) 101),(R u56 Z2878 56),Z3860⟩⟩,⟨⟨⟨Z156,Z4041,Z156,Z156⟩,(R Z1364 u59 59),Z2271,Z3317⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,Z1580,(R u57 Z2493 57),Z3524⟩,⟨(R u71 Z748 71),(R Z1839 u44 44),(R u37 Z2708 37),Z3746⟩,⟨Z1088,Z2064,(R u121 Z2939 121),Z3897⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4060,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1415 u20 20) u26 26),Z2325,Z3338⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,Z1608,Z2583,Z3589⟩,⟨(R u1 Z827 1),(R u37 Z1879 37),Z2760,Z3776⟩,⟨(R u7 Z1137 7),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3943⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4085,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1525 u26 26) u62 62),(R u126 Z2372 126),Z3395⟩,⟨(R (R Z621 u5 5) u9 9),(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3633⟩,⟨(R u84 Z950 84),(R u37 Z1912 37),(R u56 Z2811 56),Z3825⟩,⟨Z1184,(R (R Z2193 u44 44) u59 59),(R u126 (R u121 Z3136 121) 126),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4008,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2259,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,Z1558,Z2435,Z3454⟩,⟨(R u7 Z716 7),Z1773,Z2675,Z3710⟩,⟨(R Z1044 u5 5),Z2011,(R (R u56 Z2884 56) u64 64),Z3864⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4045,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1384,Z2276,Z3321⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1585,(R u121 Z2516 121),Z3534⟩,⟨Z790,(R Z1844 u44 44),(R u37 Z2716 37),Z3754⟩,⟨Z1097,(R Z2086 u9 9),(R u121 Z3026 121),Z3909⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4067,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1463,Z2336,Z3352⟩,⟨(R Z570 u44 44),(R (R Z1629 u16 16) u64 64),(R Z2592 u122 122),Z3601⟩,⟨Z883,(R u101 Z1889 101),Z2772,Z3784⟩,⟨(R u7 Z1148 7),(R (R Z2143 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3948⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4093,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 Z1532 90),Z2382,Z3425⟩,⟨(R u73 Z632 73),Z1725,Z2642,Z3651⟩,⟨(R u84 Z999 84),Z1931,Z2821,Z3829⟩,⟨(R u56 Z1197 56),Z2205,(R u121 Z3143 121),Z3969⟩⟩⟩,⟨⟨⟨⟨Z61,Z4012,Z61,Z61⟩,Z1344,Z2263,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u73 Z467 73),Z4122,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1563,(R (R Z2459 u16 16) u64 64),Z3467⟩,⟨(R u7 Z723 7),Z1799,(R u84 Z2682 84),Z3716⟩,⟨Z1058,Z2026,(R u57 Z2925 57),Z3880⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4051,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1389 u89 89) u92 92),(R u37 Z2291 37),Z3326⟩,⟨⟨(R u73 Z520 73),Z4146,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1594,Z2541,Z3572⟩,⟨Z797,Z1853,(R u101 Z2736 101),Z3758⟩,⟨Z1102,(R u121 Z2102 121),(R u121 Z3036 121),Z3923⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1495 u89 89),Z2347,Z3373⟩,⟨(R Z593 u92 92),Z1634,Z2600,Z3614⟩,⟨(R u90 (R u84 Z905 84) 90),(R u101 Z1896 101),(R u126 Z2796 126),Z3791⟩,⟨(R u71 Z1163 71),(R Z2164 u122 122),(R (R Z3102 u92 92) u122 122),Z3952⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4104,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u90 Z1537 90),Z2388,Z3432⟩,⟨(R Z649 u69 69),Z1730,Z2646,Z3658⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1937 101),(R Z2855 u120 120),Z3833⟩,⟨(R u84 Z1209 84),Z2220,(R u128 (R u126 Z3186 126) 128),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4000,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1232 u120 120),Z2252,(R u126 Z3204 126)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z4109,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u126 (R u90 Z1545 90) 126),Z2404,Z3439⟩,⟨(R Z675 u16 16),Z1750,(R u56 Z2652 56),Z3670⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R u56 Z2866 56),Z3854⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,Z1355,Z2268,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R u90 Z478 90),Z4131,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1571,(R u128 Z2477 128),Z3503⟩,⟨(R u71 Z739 71),Z1819,(R Z2694 u120 120),Z3733⟩,⟨Z1080,Z2033,(R u121 Z2935 121),Z3885⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4057,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1401,(R u101 Z2311 101),Z3333⟩,⟨⟨(R u73 Z531 73),Z4153,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1605,(R Z2567 u58 58),Z3579⟩,⟨(R u1 Z814 1),Z1869,Z2753,Z3763⟩,⟨Z1126,Z2124,(R u121 Z3041 121),Z3937⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4078,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1503,(R u126 Z2367 126),Z3386⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59),Z3619⟩,⟨(R Z938 u20 20),(R u37 Z1907 37),(R u56 Z2807 56),Z3806⟩,⟨(R u71 Z1174 71),Z2170,(R u57 Z3123 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z1331 90),Z2256,Z3231⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,Z1555,Z2420,Z3449⟩,⟨Z681,(R (R Z1761 u66 66) u97 97),(R u56 Z2659 56),Z3703⟩,⟨Z1028,(R u101 (R u71 Z1997 71) 101),(R (R u56 Z2880 56) u64 64),Z3861⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,(R Z1365 u59 59),Z2272,Z3318⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,Z1581,(R u57 Z2497 57),Z3528⟩,⟨(R u71 Z749 71),(R Z1840 u44 44),(R u37 Z2710 37),Z3750⟩,⟨Z1089,(R u57 Z2067 57),(R u121 Z2940 121),Z3901⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4062,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1418 u20 20) u26 26),Z2329,Z3339⟩,⟨⟨Z549,Z4161,Z549,Z549⟩,Z1611,(R Z2588 u122 122),Z3591⟩,⟨Z833,(R u37 Z1880 37),(R u56 Z2765 56),Z3778⟩,⟨(R u7 Z1139 7),(R (R Z2140 u44 44) u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3944⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1527 90),(R u126 Z2374 126),Z3415⟩,⟨(R (R Z625 u5 5) u9 9),Z1712,Z2632,Z3644⟩,⟨(R u84 Z952 84),(R u37 Z1913 37),(R u56 Z2813 56),Z3826⟩,⟨(R u56 Z1186 56),(R (R Z2194 u44 44) u59 59),(R u126 (R u121 Z3137 121) 126),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4009,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2260,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z458,Z4119,Z458,Z458⟩,Z1559,Z2437,Z3455⟩,⟨(R u7 Z719 7),Z1787,Z2676,Z3712⟩,⟨(R Z1046 u5 5),Z2022,(R (R u56 Z2885 56) u64 64),Z3866⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,Z1385,(R u37 Z2278 37),Z3322⟩,⟨⟨(R Z514 u9 9),Z4141,(R Z514 u9 9),(R Z514 u9 9)⟩,Z1586,(R u121 Z2519 121),Z3540⟩,⟨Z791,Z1846,Z2722,Z3755⟩,⟨Z1098,(R u121 Z2093 121),(R u121 Z3027 121),Z3915⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4068,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1469,Z2340,Z3353⟩,⟨(R (R Z571 u16 16) u44 44),(R (R Z1630 u16 16) u64 64),(R Z2593 u122 122),Z3602⟩,⟨(R (R Z885 u20 20) u26 26),(R u101 Z1891 101),(R u126 Z2784 126),Z3786⟩,⟨(R u7 Z1149 7),Z2144,(R u128 Z3083 128),Z3949⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4097,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u126 (R u90 Z1533 90) 126),Z2383,Z3427⟩,⟨Z635,Z1726,Z2643,Z3652⟩,⟨(R u84 Z1000 84),(R u101 Z1932 101),Z2824,Z3830⟩,⟨(R u56 Z1198 56),Z2217,(R u121 Z3144 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4014,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1346,Z2264,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4123,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1565,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3477⟩,⟨(R u7 Z725 7),(R (R Z1813 u67 67) u97 97),(R u84 Z2683 84),Z3719⟩,⟨(R (R Z1072 u69 69) u81 81),(R u56 Z2028 56),(R u57 Z2926 57),Z3881⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,(R (R Z1390 u89 89) u92 92),(R u37 Z2294 37),Z3327⟩,⟨⟨(R u73 Z522 73),Z4147,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1597,Z2544,Z3574⟩,⟨Z801,Z1858,(R u101 Z2738 101),Z3759⟩,⟨Z1109,(R u121 (R u73 Z2106 73) 121),(R u121 Z3037 121),Z3925⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1496 u89 89),(R Z2353 u62 62),Z3375⟩,⟨(R Z595 u92 92),(R u128 Z1636 128),Z2601,Z3615⟩,⟨(R u90 Z908 90),(R u101 Z1901 101),(R u126 Z2797 126),Z3792⟩,⟨(R u71 Z1167 71),(R Z2166 u122 122),Z3105,Z3953⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4105,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1538 90),Z2389,Z3433⟩,⟨Z652,Z1732,Z2647,Z3661⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1939 101),(R Z2856 u120 120),Z3835⟩,⟨(R u84 Z1213 84),Z2221,(R u128 (R u126 Z3188 126) 128),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1248 57),Z2253,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4111,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u126 Z1546 126),Z2406,Z3443⟩,⟨(R Z676 u16 16),Z1752,(R u56 Z2653 56),Z3672⟩,⟨Z1023,(R u37 (R u7 Z1973 7) 37),(R u56 Z2869 56),Z3858⟩⟩,⟨⟨⟨Z152,Z4039,Z152,Z152⟩,Z1358,Z2269,(R u128 Z3309 128)⟩,⟨⟨(R u90 Z482 90),Z4132,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1572,Z2488,Z3505⟩,⟨(R u71 Z745 71),Z1822,Z2700,Z3737⟩,⟨Z1082,Z2055,(R u121 Z2936 121),Z3886⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1404,(R u101 Z2313 101),Z3335⟩,⟨⟨(R u73 Z535 73),Z4155,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1606,Z2573,Z3582⟩,⟨(R u1 Z823 1),Z1870,(R u56 Z2754 56),Z3764⟩,⟨Z1128,Z2126,Z3050,Z3939⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,Z1508,(R u126 Z2369 126),Z3388⟩,⟨Z602,(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59),Z3620⟩,⟨(R Z940 u20 20),(R u37 Z1910 37),(R u56 Z2808 56),Z3809⟩,⟨(R u71 Z1175 71),Z2188,(R u57 Z3124 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2257,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z451,Z4116,Z451,Z451⟩,Z1556,Z2430,Z3451⟩,⟨Z701,(R (R Z1763 u66 66) u97 97),Z2661,Z3707⟩,⟨Z1030,(R u101 (R u71 Z1999 71) 101),(R (R u56 Z2881 56) u64 64),Z3862⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4043,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1366 u59 59),Z2274,Z3319⟩,⟨⟨Z500,Z4137,Z500,Z500⟩,Z1583,(R u57 Z2499 57),Z3530⟩,⟨(R u71 Z751 71),(R Z1842 u44 44),(R u37 Z2712 37),Z3752⟩,⟨Z1092,(R u57 Z2070 57),(R u121 Z2942 121),Z3905⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4064,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1447,Z2330,Z3341⟩,⟨⟨(R (R Z568 u16 16) u44 44),Z4166,(R (R Z568 u16 16) u44 44),(R (R Z568 u16 16) u44 44)⟩,(R Z1627 u16 16),(R Z2589 u122 122),Z3596⟩,⟨Z864,(R u37 Z1885 37),(R u56 Z2766 56),Z3780⟩,⟨(R u7 Z1145 7),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3945⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4089,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1530 126),(R u126 Z2375 126),Z3420⟩,⟨(R u73 Z626 73),Z1723,Z2640,Z3645⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 Z1914 37),(R u56 Z2815 56),Z3827⟩,⟨(R u56 Z1191 56),(R (R Z2195 u44 44) u59 59),(R u126 (R u121 Z3138 121) 126),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2261,(R u128 Z3246 128)⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z4120,(R (R Z461 u9 9) u26 26),(R (R Z461 u9 9) u26 26)⟩,Z1560,(R (R Z2456 u44 44) u64 64),Z3456⟩,⟨(R u7 Z720 7),Z1788,(R u84 Z2677 84),Z3713⟩,⟨(R Z1049 u5 5),(R u56 Z2023 56),(R u57 Z2923 57),Z3868⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4049,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1386,(R u37 Z2285 37),Z3324⟩,⟨⟨(R Z515 u9 9),Z4142,(R Z515 u9 9),(R Z515 u9 9)⟩,Z1590,(R u121 Z2525 121),Z3545⟩,⟨Z795,Z1849,(R u101 Z2729 101),Z3756⟩,⟨Z1099,(R u121 Z2096 121),(R u121 Z3028 121),Z3918⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4069,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1470,Z2342,Z3357⟩,⟨(R (R Z572 u16 16) u44 44),(R (R Z1631 u16 16) u64 64),Z2594,Z3610⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1892 101),Z2786,Z3787⟩,⟨Z1151,Z2145,(R u128 Z3084 128),Z3950⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4101,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 Z1535 126),Z2385,Z3428⟩,⟨(R u73 Z637 73),Z1728,Z2644,Z3654⟩,⟨(R u84 Z1006 84),(R u101 Z1933 101),Z2832,Z3831⟩,⟨(R u56 Z1202 56),Z2218,(R u121 Z3149 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1347,Z2265,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R u73 Z470 73),Z4126,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1566,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3495⟩,⟨(R Z728 u16 16),(R (R Z1814 u67 67) u97 97),(R u84 Z2688 84),Z3721⟩,⟨(R (R Z1075 u69 69) u81 81),Z2029,(R u57 Z2927 57),Z3882⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,(R (R Z1391 u89 89) u92 92),Z2299,Z3328⟩,⟨⟨(R u73 Z523 73),Z4148,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1598,(R Z2562 u58 58),Z3575⟩,⟨Z802,Z1866,(R u101 Z2740 101),Z3760⟩,⟨Z1117,(R u121 (R u73 Z2109 73) 121),(R u121 Z3038 121),Z3927⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4073,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1498 u89 89),(R u126 Z2358 126),Z3382⟩,⟨(R Z596 u92 92),(R u128 Z1642 128),Z2604,Z3616⟩,⟨Z917,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u126 Z2799 126),Z3801⟩,⟨(R u71 Z1169 71),(R Z2167 u122 122),(R u57 Z3116 57),Z3954⟩⟩,⟨⟨⟨Z386,Z4106,Z386,Z386⟩,(R u126 (R u90 Z1539 90) 126),Z2392,Z3434⟩,⟨Z659,Z1734,(R u56 Z2648 56),Z3663⟩,⟨(R u84 Z1019 84),(R u101 Z1940 101),(R u56 Z2862 56),Z3837⟩,⟨(R u84 Z1219 84),Z2222,(R u126 Z3192 126),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4002,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u57 Z1250 57),Z2254,Z3211⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4113,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1553,Z2408,Z3445⟩,⟨Z677,Z1755,Z2655,Z3675⟩,⟨Z1025,(R u37 (R u7 Z1974 7) 37),(R u56 Z2875 56),Z3859⟩⟩,⟨⟨⟨Z154,Z4040,Z154,Z154⟩,(R Z1363 u59 59),Z2270,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨(R u90 Z485 90),Z4133,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1574,(R u57 Z2490 57),Z3519⟩,⟨(R u71 Z746 71),Z1831,(R u37 Z2703 37),Z3742⟩,⟨Z1083,(R Z2061 u120 120),(R u121 Z2937 121),Z3895⟩⟩,⟨⟨⟨Z289,Z4059,Z289,Z289⟩,Z1413,(R u101 Z2317 101),Z3337⟩,⟨⟨Z538,Z4157,Z538,Z538⟩,Z1607,Z2579,Z3586⟩,⟨(R u1 Z825 1),(R u37 Z1873 37),(R u56 Z2757 56),Z3775⟩,⟨Z1129,Z2135,Z3052,Z3941⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4082,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1514,(R u126 Z2371 126),Z3390⟩,⟨Z609,(R u37 (R u1 Z1677 1) 37),(R Z2619 u59 59),Z3632⟩,⟨(R u84 Z948 84),(R u37 Z1911 37),(R u56 Z2810 56),Z3823⟩,⟨Z1182,(R (R Z2191 u44 44) u59 59),(R u126 (R u121 Z3132 121) 126),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2258,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z453,Z4117,Z453,Z453⟩,Z1557,Z2432,Z3452⟩,⟨Z703,Z1765,(R u56 Z2664 56),Z3708⟩,⟨Z1032,(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2883 56) u64 64),Z3863⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4044,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1367 u59 59),Z2275,Z3320⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,Z1584,(R u57 Z2503 57),Z3531⟩,⟨Z785,(R Z1843 u44 44),(R u37 Z2714 37),Z3753⟩,⟨Z1093,(R u57 Z2076 57),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3907⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4065,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1461,Z2333,Z3351⟩,⟨(R (R Z569 u16 16) u44 44),(R Z1628 u64 64),(R Z2591 u122 122),Z3599⟩,⟨Z871,(R u37 (R Z1888 u5 5) 37),(R u56 Z2769 56),Z3782⟩,⟨(R u7 Z1146 7),(R Z2142 u58 58),(R (R (R Z3076 u44 44) u58 58) u59 59),Z3946⟩⟩,⟨⟨⟨(R Z360 u16 16),Z4091,(R Z360 u16 16),(R Z360 u16 16)⟩,(R u90 Z1531 90),Z2377,Z3424⟩,⟨(R u73 Z631 73),Z1724,Z2641,Z3649⟩,⟨(R u84 Z997 84),(R u37 Z1915 37),Z2817,Z3828⟩,⟨Z1196,(R Z2196 u59 59),(R u121 Z3142 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1341,Z2262,Z3263⟩,⟨⟨(R (R Z464 u9 9) u26 26),Z4121,(R (R Z464 u9 9) u26 26),(R (R Z464 u9 9) u26 26)⟩,Z1562,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3458⟩,⟨(R u7 Z722 7),Z1791,Z2681,Z3715⟩,⟨Z1051,(R u56 Z2025 56),(R u57 Z2924 57),Z3875⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4050,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2290 37),Z3325⟩,⟨⟨(R Z519 u9 9),Z4144,(R Z519 u9 9),(R Z519 u9 9)⟩,Z1592,(R (R Z2537 u81 81) u97 97),Z3551⟩,⟨Z796,Z1852,(R u101 Z2732 101),Z3757⟩,⟨Z1100,(R u121 (R u73 Z2100 73) 121),(R u121 Z3029 121),Z3921⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4070,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1471,Z2344,Z3372⟩,⟨Z590,(R (R Z1632 u16 16) u64 64),Z2597,Z3613⟩,⟨(R u84 Z903 84),(R u101 Z1895 101),(R u126 Z2788 126),Z3789⟩,⟨(R u71 Z1161 71),Z2161,(R u128 Z3095 128),Z3951⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u126 Z1536 126),Z2386,Z3430⟩,⟨(R u73 Z644 73),Z1729,Z2645,Z3656⟩,⟨(R u84 Z1009 84),(R u101 Z1936 101),Z2843,Z3832⟩,⟨(R Z1203 u20 20),Z2219,(R u121 Z3150 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1349,Z2266,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4127,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1568,(R u128 Z2464 128),Z3500⟩,⟨(R u71 Z733 71),(R (R Z1817 u67 67) u97 97),(R u84 Z2689 84),Z3722⟩,⟨Z1076,(R u56 Z2030 56),(R u57 Z2928 57),Z3883⟩⟩,⟨⟨⟨Z264,Z4055,Z264,Z264⟩,(R Z1392 u92 92),(R u101 Z2304 101),Z3331⟩,⟨⟨Z525,Z4150,Z525,Z525⟩,Z1603,(R Z2563 u58 58),Z3577⟩,⟨Z803,Z1867,(R u101 Z2742 101),Z3761⟩,⟨Z1124,Z2117,(R u121 Z3039 121),Z3929⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4074,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1500,(R u126 Z2361 126),Z3384⟩,⟨(R Z597 u92 92),(R u128 Z1648 128),Z2613,Z3617⟩,⟨Z932,Z1905,(R Z2802 u120 120),Z3803⟩,⟨(R u71 Z1171 71),(R Z2168 u122 122),(R u57 Z3117 57),Z3955⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4107,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u90 Z1543 90),Z2394,Z3436⟩,⟨(R Z673 u16 16),Z1735,Z2649,Z3665⟩,⟨(R (R u84 Z1020 84) u92 92),Z1958,(R u56 Z2863 56),Z3839⟩,⟨(R u84 Z1220 84),Z2250,(R u128 (R u126 Z3199 126) 128),Z3977⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
