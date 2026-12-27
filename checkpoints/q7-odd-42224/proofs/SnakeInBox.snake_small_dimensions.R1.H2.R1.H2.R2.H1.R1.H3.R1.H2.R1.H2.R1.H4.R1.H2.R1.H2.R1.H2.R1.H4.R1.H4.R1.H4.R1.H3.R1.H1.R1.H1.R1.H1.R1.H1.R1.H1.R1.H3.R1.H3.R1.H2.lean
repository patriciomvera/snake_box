import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 12101532530700077006856) (lf 139104127639781)) (node (lf 3288473609) (lf 11879620745) (lf 120960776315076) (lf 141304224653533)) (node (lf 30238247673875) (lf 4362477585) (lf 139103053766813) (lf 3440925)) (node (lf 981886983952621714) (lf 9298023808193998979228) (lf 6913024035) (lf 3440973))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 1925339) (lf 69826438324327)) (node (lf 1543675923) (lf 102815948431523) (lf 123709622509769) (lf 141304291885248)) (node (lf 100615985488019) (lf 3691405331) (lf 69825498701915) (lf 3309867)) (node (lf 8117288054694580748428) (lf 8523276319) (lf 1062977070777794724) (lf 3539287))) (node (node (node (lf 110511187370117) (lf 1490998) (lf 110511187370117) (lf 110511187370117)) (lf 15369281699) (lf 15906611405) (lf 1657385143260479536)) (node (lf 46731190542357) (lf 11068532857727317475340) (lf 8255168603) (lf 3547567)) (node (lf 88520954929289) (lf 12282290327) (lf 140202699612375) (lf 3473719)) (node (lf 999887088878043286) (lf 46734143692805) (lf 57731273498697) (lf 3539297))) (node (node (node (lf 95118293049477) (lf 2080894) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 5839167571) (lf 1892535)) (node (lf 99516339658901) (lf 385063) (lf 53332555767885) (lf 3178773)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 141302345490593) (lf 3227973)) (node (lf 53330676293649) (lf 1630279) (lf 130857723322538) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 128107668906121) (lf 139104127590573)) (node (lf 5436219409) (lf 1044931881714614408) (lf 990910679573102740) (lf 140754468700348)) (node (lf 47832447000599) (lf 12953460911) (lf 139103322218701) (lf 3277089)) (node (lf 51129237020685) (lf 8523358267) (lf 57731139018789) (lf 3277139))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (lf 29140078338083) (lf 6241787981) (lf 140203773485231)) (node (lf 10134659219) (lf 129204361715875) (lf 123709622493337) (lf 3195139)) (node (lf 963870386419851410) (lf 169328347856916) (lf 69825364451415) (lf 3440941)) (node (lf 8117414157133615890572) (lf 4362477601) (lf 1892455) (lf 3162463))) (node (node (node (lf 13490069641) (lf 1523770) (lf 13490069641) (lf 13490069641)) (lf 12148121765) (lf 53331750395977) (lf 1657384043480219696)) (node (lf 29139004465157) (lf 130304812916909) (lf 104576584825608357357961242) (lf 3195149)) (node (lf 119307280490633) (lf 12617998506) (lf 1144037465621446814) (lf 3506491)) (node (lf 53328528793629) (lf 11953868503918762827780) (lf 15638257893) (lf 3424613))) (node (node (lf 253969) (lf 12282290339) (lf 5839151123) (lf 8389615707)) (node (lf 117110136316053) (lf 16040468655) (lf 53332555702301) (lf 3375385)) (node (lf 102815008792731) (lf 106115557138589) (lf 141302345474209) (lf 3342663)) (node (lf 87046201075363972919787536) (lf 179227241136199) (lf 7315742765) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 8560262138234951729288) (lf 1067481769849749676)) (node (lf 11879456909) (lf 1400875) (lf 1540282755446358038) (lf 8523735135)) (node (lf 10256777031044749778962) (lf 12953460881) (lf 121510330736797) (lf 3227941)) (node (lf 10478164980977407000588) (lf 8523358255) (lf 13134550210374361710628) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 7315628109) (lf 139654017663150)) (node (lf 1220629) (lf 1053944579064430763) (lf 1008925627905638552) (lf 3285391)) (node (lf 10330320810210796666888) (lf 12617949348) (lf 12913288357932668993566) (lf 3375413)) (node (lf 253979) (lf 140750441906352) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 138552693194836) (lf 24740957921293) (lf 24740957921293)) (lf 15369412773) (lf 53331750363153) (lf 811091)) (node (lf 83418980732527781374738436) (lf 8707709974640019669132) (lf 122060556427418) (lf 3211535)) (node (lf 972861642219094152) (lf 12550750362) (lf 12986944728738600452128) (lf 3375425)) (node (lf 35736342732825) (lf 125908377215173) (lf 1925227) (lf 3359079))) (node (node (lf 1433745) (lf 15503646887) (lf 51132995510293) (lf 8523833403)) (node (lf 117110136283269) (lf 1071953480082866342) (lf 68725718556701) (lf 3490073)) (node (lf 120409073885339) (lf 139101174472861) (lf 9445746397716005191840) (lf 3457353)) (node (lf 106113677910169) (lf 44535120453701) (lf 7315693645) (lf 3457393)))) (node (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (lf 6644097059) (lf 876635) (lf 8523735147)) (node (lf 11879587985) (lf 10994736874783114616866) (lf 122610110881943) (lf 141304359002305)) (node (lf 118207768879251) (lf 3557187619) (lf 8265136760400524181660) (lf 3227943)) (node (lf 103914386186389) (lf 8523309111) (lf 130307766132901) (lf 3408215))) (node (node (node (lf 1188963496839159812) (lf 1409068) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 10773348923200854310916) (lf 14832771277) (lf 7449747505)) (node (lf 29139004465171) (lf 24741897609229) (lf 6376104027) (lf 3416479)) (node (lf 1261025489527668744) (lf 103366241058964) (lf 123710025195679) (lf 3506485)) (node (lf 10805829787) (lf 1613893) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 9887797121270329483268) (lf 1867876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436549) (lf 123709085556937) (lf 2089191)) (node (lf 99516339626131) (lf 401455) (lf 53332555816989) (lf 3326223)) (node (lf 32437673631771) (lf 139101174472891) (lf 1585320401323032608) (lf 3506497)) (node (lf 53330676293661) (lf 125908377182341) (lf 109412288176133265261609002) (lf 3506535))) (node (node (lf 1140957193) (lf 15637733541) (lf 12544200348022960848916) (lf 208915598884972)) (node (lf 7822230218758660702340) (lf 4362477615) (lf 139103322218715) (lf 3244315)) (node (lf 120409073868947) (lf 139100905906333) (lf 6913040483) (lf 3195211)) (node (lf 106113677893785) (lf 57729796874309) (lf 7315497005) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 106113677861009) (lf 128107668906181) (lf 130307900350637)) (node (lf 5435957257) (lf 15637815433) (lf 120960776315028) (lf 139104127525053)) (node (lf 47830433718291) (lf 11215908654132681342992) (lf 123709890928845) (lf 3490077)) (node (lf 1286173) (lf 4362559543) (lf 7181459491) (lf 3178833))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 15705260236) (lf 69826438291503)) (node (lf 1812111379) (lf 129204227498147) (lf 123709622509721) (lf 141304291655872)) (node (lf 118209782210711) (lf 3959840803) (lf 69825498701911) (lf 3326251)) (node (lf 8117414157133615939732) (lf 11732696719620588290078) (lf 127558718357668) (lf 3359067))) (node (node (node (lf 13490004101) (lf 138550679928886) (lf 13490004101) (lf 13490004101)) (lf 99517413499043) (lf 14832738445) (lf 13577299093589848621104)) (node (lf 29138736029701) (lf 11068532859376786243596) (lf 6376087579) (lf 3178761)) (node (lf 119307817394327) (lf 12282282134) (lf 122610245099679) (lf 3506487)) (node (lf 1318945) (lf 55530236715013) (lf 7047274569) (lf 3342691))) (node (node (lf 112711552966797) (lf 1324087980348203042) (lf 6107603027) (lf 1761463)) (node (lf 117108525703317) (lf 909359) (lf 68725987057749) (lf 3211543)) (node (lf 10404369013426501156891) (lf 139100906021037) (lf 141302345474265) (lf 3211591)) (node (lf 87045020344130017658339344) (lf 56630687899719) (lf 1941613) (lf 3457387)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 8560262142083443769540) (lf 130307497500845)) (node (lf 82209907429036952849055752) (lf 127554490237064) (lf 1761367) (lf 139104060407996)) (node (lf 47832446984211) (lf 12953460909) (lf 123709890863261) (lf 3359011)) (node (lf 10477894764999764770828) (lf 4362526767) (lf 59930162274341) (lf 3375445))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (lf 55528357404707) (lf 5436448781) (lf 140203773452463)) (node (lf 10403094675) (lf 129205167055019) (lf 119311307448473) (lf 3227907)) (node (lf 1253401) (lf 1387137825643986964) (lf 69825364418591) (lf 3457325)) (node (lf 1302559) (lf 175926222913568) (lf 61029942616103) (lf 3211615))) (node (node (node (lf 13490135177) (lf 1572928) (lf 13490135177) (lf 13490135177)) (lf 11611185285) (lf 5436448841) (lf 1007715)) (node (lf 46731190509573) (lf 6936768500368374268044) (lf 14967087323) (lf 3244301)) (node (lf 720660063086346376) (lf 12617998490) (lf 1843297) (lf 3277119)) (node (lf 35736342749209) (lf 11953940561512800755716) (lf 15638257865) (lf 3457381))) (node (node (lf 385041) (lf 15503515811) (lf 12470404365078758055954) (lf 8389615675)) (node (lf 99516339626117) (lf 11745452199) (lf 68725987057693) (lf 3408153)) (node (lf 120407194837147) (lf 139101174472885) (lf 141302345441441) (lf 3375433)) (node (lf 88521357631641) (lf 14362935495) (lf 68726792478821) (lf 3375473)))) (node (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (lf 2885984291) (lf 8560262142083443769480) (lf 1135037413930401964)) (node (lf 10805715081) (lf 32438613270563) (lf 1540278906820018198) (lf 1720444884832075870)) (node (lf 10256777044239291965458) (lf 864788446912544912) (lf 139103053717661) (lf 3309861)) (node (lf 10478164982626875768844) (lf 8523358239) (lf 13134568224772871192612) (lf 3490133))) (node (node (node (lf 1122313) (lf 1277980) (lf 1122313) (lf 1122313)) (lf 55528357404677) (lf 7315496973) (lf 139654017630382)) (node (lf 15944596496403) (lf 1053944578930204834) (lf 977398781112287384) (lf 3293443)) (node (lf 1261025489527685140) (lf 12617949332) (lf 12913288357382577635358) (lf 3391797)) (node (lf 253975) (lf 140750441906336) (lf 13208364209916567371846) (lf 3342687))) (node (node (node (lf 24740957888517) (lf 1753174) (lf 24740957888517) (lf 24740957888517)) (lf 15369281669) (lf 5436416017) (lf 811059)) (node (lf 86321931657363) (lf 8707709976289488437388) (lf 1810525) (lf 3244303)) (node (lf 972865490711134344) (lf 106115557187765) (lf 1585320401457348640) (lf 3408193)) (node (lf 53328528777241) (lf 117111478853765) (lf 7315742763) (lf 3408231))) (node (node (lf 1433759) (lf 1035927981531652258) (lf 1531274456545771588) (lf 8255266875)) (node (lf 6641530511650192507012) (lf 1450033) (lf 68725718491165) (lf 3522841)) (node (lf 102815008776339) (lf 103915996946589) (lf 9445746397716005126304) (lf 3490121)) (node (lf 123705863954585) (lf 40136939708425) (lf 7315693613) (lf 3482023)))) (node (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 6644129827) (lf 181426532859980) (lf 8523735143)) (node (lf 14027202705) (lf 10994736881380318601250) (lf 123709622509781) (lf 141304358772929)) (node (lf 100615985504407) (lf 3557187603) (lf 9298154428528259072156) (lf 3309863)) (node (lf 121506572181645) (lf 8523309103) (lf 128108474179749) (lf 3424599))) (node (node (node (lf 1188989885118226436) (lf 139649520484396) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 10773348927598900822020) (lf 14832738501) (lf 7315529777)) (node (lf 46731190509587) (lf 11068262641749675245580) (lf 6241869907) (lf 3449251)) (node (lf 88520954929301) (lf 1499191) (lf 140202833862871) (lf 3522869)) (node (lf 10805829783) (lf 46734412161093) (lf 1071984270166769830) (lf 3473761))) (node (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 8412526040113556504708) (lf 123709085524113) (lf 2089175)) (node (lf 117108525670547) (lf 7449485359) (lf 68725718605909) (lf 3490065)) (node (lf 32437539397651) (lf 103916399665325) (lf 123710025212113) (lf 3522881)) (node (lf 35736342700049) (lf 954875284611965060) (lf 16040960235) (lf 3539303))) (node (node (lf 2214731789) (lf 11879637129) (lf 1531274456545656852) (lf 208915598884956)) (node (lf 7822230220957683957892) (lf 35737416605713) (lf 123709890977949) (lf 3277083)) (node (lf 837756402579759250) (lf 7084401006900703232156) (lf 7181475939) (lf 3244363)) (node (lf 123705863938201) (lf 12101532530700077023300) (lf 68726792429613) (lf 3391859))))) (node (node (node (node (node (lf 141839281831940) (lf 3449251) (lf 141839281831940) (lf 141839281831940)) (lf 123705863905425) (lf 119310502109321) (lf 139104127639725)) (node (lf 3288604689) (lf 96768164659336) (lf 118761551593620) (lf 140754468831452)) (node (lf 30238650343447) (lf 11879702701) (lf 139103322218709) (lf 3522845)) (node (lf 18143888187405) (lf 4362559535) (lf 13060772241828668530722) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1245208) (lf 10000375941) (lf 10000375941)) (lf 93469629776035) (lf 1679437) (lf 13503584176538450182190)) (node (lf 5570207763) (lf 129205167038635) (lf 119311441666201) (lf 3162371)) (node (lf 963857191877664914) (lf 1482805) (lf 53332690001951) (lf 3375405)) (node (lf 8117414157133615939724) (lf 11732696716321784971294) (lf 129757741613220) (lf 3490139))) (node (node (node (lf 10268844169) (lf 105565599039546) (lf 10268844169) (lf 10268844169)) (lf 125905692565667) (lf 15906480269) (lf 1657385143260282928)) (node (lf 46730922074117) (lf 130304007577771) (lf 6107586587) (lf 3227913)) (node (lf 119307280507017) (lf 1531963) (lf 140202699612319) (lf 3522871)) (node (lf 18144022470681) (lf 55531042086981) (lf 7047258185) (lf 3375461))) (node (node (lf 918820095555379332) (lf 1324114368627269666) (lf 5704933395) (lf 8523849851)) (node (lf 99516071190661) (lf 11879702699) (lf 53332555767837) (lf 3227927)) (node (lf 10404369013426501148690) (lf 139100906021021) (lf 123709890961569) (lf 3227975)) (node (lf 87046200935750735069642768) (lf 179226167279687) (lf 7315742821) (lf 3539307)))) (node (node (node (node (lf 10872832132) (lf 3391869) (lf 10872832132) (lf 10872832132)) (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 139104127393965)) (node (lf 9731940489) (lf 127555161342088) (lf 1540282755446358086) (lf 2089087)) (node (lf 47832447049751) (lf 11879686289) (lf 139103322218653) (lf 3391779)) (node (lf 10478164982626875818004) (lf 4362526751) (lf 13134568226422340206660) (lf 3391829))) (node (node (node (lf 13221666949) (lf 102265050841116) (lf 13221666949) (lf 13221666949)) (lf 55528894275619) (lf 6241755205) (lf 139654017663206)) (node (lf 10403111059) (lf 129205167022243) (lf 123709622395033) (lf 3252619)) (node (lf 18143619768341) (lf 1387137825643986964) (lf 12913153249393756520478) (lf 3522861)) (node (lf 270367) (lf 141300197728417) (lf 61029808365639) (lf 3244383))) (node (node (node (lf 900803498022609028) (lf 1638472) (lf 900803498022609028) (lf 900803498022609028)) (lf 15369347237) (lf 6510223437) (lf 1007699)) (node (lf 46732801187861) (lf 8707709976289488486564) (lf 14832853147) (lf 3326221)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 53332690051105) (lf 3326271)) (node (lf 53330676293663) (lf 11953940565911115702276) (lf 15638241481) (lf 3506533))) (node (node (lf 148437157003280) (lf 12282355879) (lf 1744981) (lf 8523833451)) (node (lf 117108525670533) (lf 16040452267) (lf 68725718556749) (lf 3424537)) (node (lf 102814874558611) (lf 106115557073053) (lf 9445746397716005191888) (lf 3408201)) (node (lf 106113677910173) (lf 15436792007) (lf 68726792478765) (lf 3408241)))) (node (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (lf 6644080675) (lf 745549) (lf 1957999)) (node (lf 11879456905) (lf 58827831877675) (lf 1540282755446259734) (lf 140754603065566)) (node (lf 87421443301523) (lf 3691421747) (lf 139103053652125) (lf 3162407)) (node (lf 88521223397525) (lf 3959873583) (lf 13134568226422339960868) (lf 3539285))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 55528894275589) (lf 100344827939109294114897932) (lf 7449976913)) (node (lf 29138736029715) (lf 1417261) (lf 1008925627905540248) (lf 3326211)) (node (lf 1261021641035644936) (lf 12148048020) (lf 123710025195735) (lf 3424565)) (node (lf 6375596055) (lf 1153027620096835744) (lf 13208364209916567371814) (lf 3375457))) (node (node (node (lf 42334217805837) (lf 138552827412566) (lf 42334217805837) (lf 42334217805837)) (lf 99517413499013) (lf 6510223377) (lf 679987)) (node (lf 99516071190675) (lf 1433647) (lf 53332555817045) (lf 3260687)) (node (lf 972865490711117960) (lf 106115557187757) (lf 12986944728738600452128) (lf 3440961)) (node (lf 35736342732817) (lf 125907571875973) (lf 7449960547) (lf 3424615))) (node (node (lf 11678236816) (lf 11879637157) (lf 1531274456545771540) (lf 2072701)) (node (lf 7822122132367603810436) (lf 35737416622125) (lf 105180088500219139439820828) (lf 3162395)) (node (lf 120407194820755) (lf 139100905971885) (lf 9445746397715736690848) (lf 3539273)) (node (lf 123708011454623) (lf 57729796874311) (lf 8389501005) (lf 3506545)))) (node (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 87650737709102135901454371) (lf 1794253) (lf 7449927727)) (node (lf 7674638256168252833928) (lf 96218878664867) (lf 119311441764553) (lf 141304224555201)) (node (lf 118208171548823) (lf 3959873587) (lf 1826911) (lf 3195179)) (node (lf 121508719730837) (lf 8523309087) (lf 129757943210180) (lf 3473751))) (node (node (node (lf 9731907717) (lf 1474612) (lf 9731907717) (lf 9731907717)) (lf 11611185315) (lf 15906480325) (lf 7047094321)) (node (lf 46732801122323) (lf 11068532859376786292772) (lf 6241869851) (lf 3482023)) (node (lf 84122774184073) (lf 3691307031) (lf 123710025162911) (lf 3359031)) (node (lf 10671579287) (lf 55530505183301) (lf 1908841) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 1884262) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 123159329734856) (lf 2089143)) (node (lf 117110136283283) (lf 385067) (lf 51133398294557) (lf 3358995)) (node (lf 50031738724379) (lf 103916399665309) (lf 123710025212065) (lf 3547567)) (node (lf 53328528744465) (lf 1026932878649892996) (lf 15906726059) (lf 3359083))) (node (node (lf 3288473613) (lf 15637815463) (lf 121510599237829) (lf 1711436586065690716)) (node (lf 7822230220957885309060) (lf 4362477613) (lf 139103053766869) (lf 3326235)) (node (lf 981871590655615122) (lf 9298023808194401632412) (lf 6778806307) (lf 3260747)) (node (lf 106113677893777) (lf 12101532526851584983048) (lf 59930162339885) (lf 3424627))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 128106595131529) (lf 139104127590605)) (node (lf 5436088337) (lf 127555161342116) (lf 120960574849172) (lf 140754468831420)) (node (lf 47830836387863) (lf 106114751783085) (lf 123709890928797) (lf 3178785)) (node (lf 51129505521677) (lf 4362559519) (lf 1876069) (lf 3342673))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 5436448837) (lf 131407411994799)) (node (lf 82814444134824463330082835) (lf 102816082649251) (lf 123709622493385) (lf 3187075)) (node (lf 963870386419859607) (lf 169328347856932) (lf 69825498701855) (lf 3391789)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 125906229436579) (lf 1712209) (lf 1657385142991847472)) (node (lf 46732801155093) (lf 130303739125901) (lf 8255135771) (lf 3178765)) (node (lf 88520954912905) (lf 11585104749883086422042) (lf 1008928926708973726) (lf 3359035)) (node (lf 35736342749213) (lf 55531042021381) (lf 128108608659657) (lf 3391845))) (node (node (lf 918828891648401540) (lf 11745419427) (lf 6107619411) (lf 8389615723)) (node (lf 117108257235077) (lf 11879702695) (lf 68725987057741) (lf 3277079)) (node (lf 87421711769747) (lf 106115557138605) (lf 141302345474257) (lf 3293511)) (node (lf 87046201075363972919820304) (lf 179227241021511) (lf 8389501035) (lf 3211631)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 8560226109437932765320) (lf 1135037413930598604)) (node (lf 10805715085) (lf 127555161325704) (lf 12617996332616565440534) (lf 8523833455)) (node (lf 10256632915856673923090) (lf 106114751766673) (lf 139103053717709) (lf 3178789)) (node (lf 10478164982626875817996) (lf 8523358263) (lf 13134568226422340206628) (lf 3424597))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (lf 29140078338053) (lf 5167947789) (lf 131407344877742)) (node (lf 84672462880915) (lf 1053937981860438178) (lf 1008925627905638600) (lf 3260675)) (node (lf 10330320810210796666888) (lf 169328347742228) (lf 12913288357932669026334) (lf 3178801)) (node (lf 6375612447) (lf 106115489988768) (lf 61029808365607) (lf 3277151))) (node (node (node (lf 1155085) (lf 1736788) (lf 1155085) (lf 1155085)) (lf 12148056197) (lf 6510223433) (lf 1007667)) (node (lf 46732801122309) (lf 8707709976289488486540) (lf 14967070875) (lf 3162383)) (node (lf 972865490711134356) (lf 103366643761306) (lf 1585320401457348688) (lf 3350935)) (node (lf 18143888220177) (lf 125907840344261) (lf 128108541542600) (lf 3539301))) (node (node (lf 1302673) (lf 15503581351) (lf 46734814781461) (lf 8523833435)) (node (lf 117110136348821) (lf 16040452263) (lf 51132995575837) (lf 3473689)) (node (lf 120407060603027) (lf 139101174472877) (lf 8302034753247350751392) (lf 3424585)) (node (lf 123705863954589) (lf 1646665) (lf 8389501029) (lf 3441009)))) (node (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 2886000675) (lf 876621) (lf 7449960551)) (node (lf 14026940553) (lf 10994520702001000833058) (lf 12617996332616565440534) (lf 141304359002337)) (node (lf 100615582834835) (lf 3959857203) (lf 9298167940976811344076) (lf 3211559)) (node (lf 103914654638235) (lf 3959873567) (lf 130307766132933) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 117659287601196) (lf 40133852274697) (lf 40133852274697)) (lf 10773132750418740527108) (lf 14027432133) (lf 7449944145)) (node (lf 46730922074131) (lf 26941055131685) (lf 1794139) (lf 3350935)) (node (lf 1261025489527685128) (lf 103366241058964) (lf 140202833862875) (lf 3473717)) (node (lf 778271) (lf 140750441808032) (lf 13208337187768711561254) (lf 3408225))) (node (node (node (lf 9887797112474236461060) (lf 1835104) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905692565637) (lf 12396644407632368042000) (lf 1666398938913718322)) (node (lf 117108257235091) (lf 3288719399) (lf 68725987057755) (lf 3293455)) (node (lf 1269787) (lf 106115557187741) (lf 1585320401457250336) (lf 3473729)) (node (lf 53328528777233) (lf 125908377247941) (lf 7449960491) (lf 3457383))) (node (node (lf 1187857) (lf 11208532105) (lf 1531270608053633044) (lf 1711436586065690716)) (node (lf 7822230220957885309074) (lf 3288719405) (lf 123709890978005) (lf 3195163)) (node (lf 120409073901723) (lf 139100905971869) (lf 9445746396616225063072) (lf 3162443)) (node (lf 88521223381137) (lf 57729259986953) (lf 8389500973) (lf 3539313)))) (node (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 1925325) (lf 8523735087)) (node (lf 1204243) (lf 102816082665643) (lf 119311441764505) (lf 141304291885280)) (node (lf 118209782161559) (lf 3691405347) (lf 53332690034775) (lf 3244331)) (node (lf 6936696433977169445004) (lf 8523276335) (lf 129757943210148) (lf 3490135))) (node (node (node (lf 10268778629) (lf 102266795671606) (lf 10268778629) (lf 10268778629)) (lf 12148056227) (lf 13758931085) (lf 1657385143260479568)) (node (lf 29139004497941) (lf 11068532859376786292748) (lf 6376087635) (lf 3514795)) (node (lf 119307280507029) (lf 1396146124410372118) (lf 140202833862815) (lf 3408183)) (node (lf 14966579351) (lf 55531042054213) (lf 7047274597) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 2064508) (lf 95118293082253) (lf 95118293082253)) (lf 56628540137507) (lf 114912656949392) (lf 1892567)) (node (lf 86321931657349) (lf 7449468971) (lf 68725718605853) (lf 3391763)) (node (lf 32437673615379) (lf 139100906021045) (lf 123710025179297) (lf 3178821)) (node (lf 53330676293657) (lf 1026937276964839556) (lf 16040943787) (lf 3391851))) (node (node (lf 2214731785) (lf 15637733513) (lf 121510330671253) (lf 208915598770268)) (node (lf 1237015) (lf 3288702993) (lf 121510733455517) (lf 3391773)) (node (lf 981886983952629915) (lf 9298010295745849426076) (lf 7181492323) (lf 3342667)) (node (lf 123705863938193) (lf 12101532530700077023240) (lf 68726792233005) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2866233851f0919285e40386a500091d864018760942b042409a491f80960a32362c8030d8924762a9879b923a1e6a406c91f1019051e18583b08127024c00f81470099284e448880a942303342308a0f8652283645c8474941719ac504c4eb0cf51dfe3bf841a940f0d6c19b4a05826e280e35e83aa9403178c34549ff818e27e63788138826304c4378c9f90de127f618a89fb818e0ca24fcc7bf0e720ca24fbc315067d27d624e848293e713f426849f188a20ffa4f7c34304ee0cd24f6c4e308c219ac3c9c79313bd27ae0118407009927a632786530cfa279e3e5858e93cb012c20849e38b860f044f085b70b66097c30b887893c315fc2c0887893bf138c23a49dd8c9a11d24edc1050202222a4dac3bf1369276623089d788ea1e4e3c987bf102a19ea4eac32b13a7195423a49d18cfa273e4b98474939b1f242c649cb8cf2272646686488e5f0f8c2db430f861e0c1c03a430386061cbc03649c78f9616324a0c1d30ab11f2e4a087ca8ddb1bb440287b9137127162f786788de7201437646c18d821bca368c6d100d9270e45d813893830f8c4dfc5790b6526f6077833293770b9415841ff86ea07fa4dcc44f0ab11dee3bd841a91a323444d449b788c211ca4dac5790b1915362a6813293670efc2e285949363077c09949af819a26aa488c9110b21154628e8550935b0efc48d49ab89ca26a61df847a934f0bf41d547a7818e11da0a0c14105091df63d386b188361ac43be49a58f7e1bc2447c3d50b451af644786ec8d771cd439b86bb0d7a20443e5867d0c96163a4d1c363054a0b424c5c5c9131522be0f988ae93431724143499f8b1e26763258678933713f42434999818e0cba3cbc81b0f2d265e266817c932b080c18883b693270d4c198474b80da0e94370c6d50fd21d2a04cc09900e9034600280d10d4a201c370499187ae12024c7c3d10b8e168a4c6c25307b2168a4c5c2410b3d262607384848eef026417480748d4f1a9c3bb841a930f0c044c2c4550c91260e332867893030c5c196889f0cf125fe402881092fb1184248497b87fa020c1fd4979818e0ca432a847692ef15e42da4975910e0c9a4b9c8110f1f20143c749638616258a4b8c64f0cf525864b7896100e925be14f834892db0c241d7496b88c6136c23c49698c3618fa4b3c16d015d1de63bc841a8e070d6c1a546bf8d7e1c0a4b2c3170659258e11e828492c305a41a545d38ba6062a4afc1b90695257618280748e030d943444199869206641a845d390ee1c0215dc2bb0586174c14d495b92ae256606c833292af21bc19845558a260dc434444bd898612f42aa421f851a087c14748e189c615623e8c8e10fa1255645c847692a70a84166495181c620ca4a7c8b906592536120828a929718242cf48fd848623f237fc80f0dfd1cce2f184d30d0909c6138828a8d730cbc35c8732919f035419a46b98d72233a4a4c6650bf619e24a3c4f1128b19ac33d494386ce0cc2497c2c3125e19e24a0c7f3102524fe1e885a2927b0c54195493192621f2a49dc57912730cac4438590888b0b2c166844500c924de1368342926b09a41a14933861209b41464931865a1af439b47058d821c12497c8130e571fcc395492d86d62192495c30900e924a63f687c7901e1f1a493c28f051a087c12d492585220d3a491c23f066124861b58330923f1ae43db855887bf104c208843707bd247635d87b89237118423b491989e219f248bc30b10711bde40486f6922b1d4c393c80f0e4d242e48587349227037405749118ca211da487c36b0665243606a83329217201439448d18ab21e36468878c9213092419a49078c121a1a482c8710ea5240e25580d702a11c76404871c920314e426848ff849a168a47ec375066123ee256885691f312ac42748f783e201d247ac3d10b391f2640287c891e70dac478c251066123be1e888ed8b9a1672475c36b0d1123a635d878f08f5239e252885291cb1734128828a91c71a4c40c87b491c3206c3f548df80da106c36888dd90121de246dc507090523662898688913322641d548d78eb21ef63df87bc91ab154c469c80d11a3203c3db48cf8ea60eaa466c8970fd9232e06e83328fab20143ea47458d821d12464c7c51033206c40c48c786620ccc06e886e918b148c2a948c38a261a2a460c81f117f20143cd473b8d821cea45ec13511771ccc40786ea8ff3195c33d87f91036202a45cc89d0e7122de06b84829163168c458859e916b13c433d48b3844e0a3a458c43d07b522be1028074915b1fe432b48ab80da00ec36788070d8522a607783368db31da435bc06d0d6e1b62453c4eb0aa5229611883269147088c13948a1862e19f4194889f90ee204244ec6bf0f25226e18b832891331d4c44bc80f10192256128833491271f14448c81b0fa11cf640d873c911f20143aa488d83260634029815b02b2222e002806d0d52202436846ad800a1aae35686aa9113163c443c737110b1fcc3e54883862e0c9a440c315064d21fe18a83288eb71b043ad487d901e1e3243dc0b1066d21e6002841b0d56200c3bd48778d761cd243ac0050d6e1ad2439c66b0cf121c640787328e5f1b3c403872e83ff092419841ef83fe07bc03a486f847e093c006486d84420032435c2610c3a16d2434c44d09d21562433c3d109012196198833301aa0394431c23f0019) (ReplayFast.packedGroup 6 0x2c36271867e8f471e8c35a873b0f16202c19684790b1619f2585c5a30b3e181c1ed478d8f1a154a584c6cf0d8e015a583c155015204a2582c44f0aad2c0e18083aa95fb19b457e4b0188c21232538c5e514e12bfe07f815295fb19bc46f4afb81c20cca57cc6510b652bde07384850046054257ac4fd09052bce337869295e30f4c4c4472188aa1c82459c8b30b212bbe1f0849495db02fc575c6f1026524160ec80cd075624141944ae98be61902573c87d08e92b962d987d90faa1e7c40f848d11a3193455c40fd889e03040e984e511a103de07b800701f92b8e2308475091a2b8643e879895bf1e7c39c4add8d6a1cc256dc49114aa04ca56cc1d302652b5e21d85a695ab1e7c3ec4257848a095c0064ad389561212568c78910212b3e18a80c713be273e45c83288d7b030427889cf128d0bae06186b90756004c35e422385d6088a566c23506552b2600980151591088e11182ae959709241ad8330959325541954ac7831a064c0d880590d921b42562c50701c6120a3a0c7a50e812b0e2408483005a0f72560c2ad0449040e083810311152afe18f83210d51247648e895c9133226433f482d86d220b2466c983119a190255ec6f30f712aee44288130cf12ae62918692956f19e4466863e956b19e444f8326956711ec53483bb11bd23a606084f111d2251a558c36906652abe2c6865108e52ab623184db154619ea471c8e30a9d20a6414895900192aae27188e90ced2aa63b88790954f251c4698aa691c311540ee88e082b305640e2818c954f113c0e988e0954b0e5c1ca86b291d323a44084aa390221e3c2394aa188ca11da54fc57b0b192a763bd857d0d592a6e3bc8a8895331c74368477d83b60eaa27ac77d09e92a5e27685f50ced2a5604386489527185c2d94a918f2e124a547c1db0d652a363af875d0a6529ce5358a730be21de2545c5f10bca162c3bf887508ca02dc23b4a8987420e7c3684a878fd21dea542c1d70ab12a0e26a855295031134270854e94ff11d421684768e2f0074354871694fb29dc2964a7b8c121a2a53cc1cb036a04ca53bc463097211d253ac0c71135079e38381e694e729ac2ca83c50ef129c62f8877a9303074c272844f130129be28e8a6d8c361a4a535c5e50af6163a534c46309aa11d2533c6190bca1902532c3cf0b8e1672531c6010d152986482832694bf1d943f483e5065616cc3d2873694bb0e441c986b294b7176c3174a598152049252bc7bd0aa529563cb86e894a724a432049819302191a528c0c109ca11d2527c3710351230634988c109192936174862e93031fd43de855892c31acc3b283e68a9b042423087310e721e5c4d2889d12ba153423a4901804e06a240dc5210a4e237a407c2930b020872053c4650202029a404c46508e903ae07580d900191c8622688de8baf175c00287210531201e3d7852c87830f0423d46d98db20fa235ec6bd0271201627581d90319200e0de80ad0251200617c85e711bd1b8612e86e1067d1ffe35b87b285430a8411e826904491ff61aa87fb86160eba3f9ca4308451fc60b6834a8fd30c6418d86ac8fcb110421e84868fc71ec41a547e1881212123efc17709ee24023eec07502d20d323dfc67f0cf2137c27986670ef51ec60bc800c8f530d844b0474f8cd626023a6c74f0e991c8e3a787228dfb1d3c37e46cd8e9e1b32036c7b100d900163d880048ecf1ec43b346af8fd21aba38cc8030e311c4640187108dcb200c372476590061d923bcc8090ef11aa640486a88d93202436446cf900e1b3a38ac8070e291bd640386f48ebb201c3d4472d8eba1cb23c4c8050f111dbe402876e8f03203c3c046dd901e1b7236bc80f0dad1b4e40786d28db71efc36d408b8f7e022a3cfc7bf0f3d1dce3df87728dbf1fcc36f47d78fe61fc23d2c7f30fad1dc63f987708e1b206c38644c99036132210ec81b0439029e40d80a68caf1ffc32b47a39002195a3c4c7fd0cad1e063fd86568bb31f842ec470d8fba1762385c7e50bb11b7e3f185d88dbb1f7c2ec44c98f46132236dc7a5099111ae3c4846a886b1e0421a421d8e16087236bc70d0439029e36e80a68da71b7c053408b8db6022a036c6d700d91b3e367806c8d671b4c03640058d660012357c6af0009278e1dd89e28b4317242d049a38c0a268a472c04b11c9228e17588a292ef186c4bb497f93ba19ea4aec4610212124236ac6d500d92376278897e8837106c46e87aa8d531aa400248ad807a0a1234fc54b0d3d1d1e40d87468e1f0c344ae46a58ca6163a11cc00504721a94403870e8f87163c329832a8d6b206c4564585800a161435a874f0f85292e1508348822b045405746ab82c2001435586f89493116c2b749d393a60ca2523c67b113e0cba522c36114870a941a44a41808a052a51fc52b0a52237a383c70700d90fc62a783f10919078e03681e30e0f1b3c403870692ff03344bf46e181fe053a1d1c3a30dc201b236ac7e90da928f6266834a9477092c1474a3983860ed228dc1830a350276024809c946f199433d45a1849a168251ac3b9016211e2519c46108e91cd63328734946300ac07d4a2f80960552495c311125528b608f81529457011404e4a298bee19fa513c67b0c9a11ca512c4610925288e1798a21889e19224bfc3290e6b1cd44bf867a943f094c2cf4a1d8542089250dc16d0345)) (q (ReplayFast.packedGroup 6 0x21dc4a44c1f85c61a4a60ec2ab06911b5e2fd86d6983721f444b8b8c93ab21f44ea4c19853e0b2a60bc171069530562ee834898271b54373811293b3139c33f470789e227620f2c70703c9287611e8a1c942313945084c118bba0d42594c17109a1029e05b80a687e3138c332867b1016206455c879708c2148c24688110f1e11cc40a87bd07e20b8c4be81b30aa6153c04386b30eca186c1f34b2386022c8a087c467021d10062e284009593033c5644b0b80122c2a556c66f16511f761ab87dc938316fc4e0480f8cd22ab2191c323101d029e19080a6915b0c3445649b58b8226d25ddc5cd17752b162548ac49527118c23288750ed21dfc1f28a9297f71cc439c88910ee6278c5fd4b338af211841f183bf0b6e2ccc23b4c0f87c611842bc85c1077e16443e287cd0f2e1dcc44e849307fa11dc07f803301620542606c0e5049e0cd2605cb7b02513026152834e980f22145ee4c0587a21212378c6f117fd300e0ec89b8980318143434bff82122b625fec3e317f7113c2e183fa97f3227c33f4bf780de011409481528c771ecc29746398c7618e221bc43708bd2fd62bc85c10b1d1f8e00580070fc52fce2e183e315f12fc61b683ae95f31e5c4488af909252fbe330885c8e430c443904bed8c120b4a5f5c0ed00192fa61798648915b092c45644c98cc613225f3cbc7050e08f40064be587b216925f0c6010d0d216e2fb885a8b1708b42c54933926609b41848be100420a1a5f1c5f317ba24a44b44be180e201344994095812a01341454bdf86ca1a2a5eec2310be62e920a3c36f028d00f6188803d051d2f6e2e1861b11812f6601685a297af089c5d3445188a2155a5eac5c10af21cba5e9c3bd078621e25e8c02d07b52d865b082868daf0efc5e74293863a15e412f8293045616dc36b87d28caf124c3cf86568bb3185c14a85d89353118427880c113a110061df844f080226a2498c5f3046224c45d24bcf8cfa20443c787c9155d2f36118832c944f21f444b8a269627121424183b909a62c4c2c64bcb890a120c21d83dc901b113c40640d981b20cd2406c1d309d620325e4c5ef15762e9a5e3c28700420a325e2c0a9090d2f0e33589d08fa31f443204bc180be06925dfc2290d592ef62fb8982881f111c019840e899302b42644bbb80862ee6129828e95cf07642728ae6976f186c2df85ef11992ed606084f113ad2ece1af834a8f9717bc3e58ba697630d5c58ecb6d075d2b862918b1d15c225f25d7c0dd001925264088948975b118406084f1175717ec4e84ba98cca148c5d14ba78bde2e92237c67710221f242c9846f0ff12e962bc85bf0b1d2b9e5738552974317bc3328ba0969f2d3c3c54ba1974219da5d1c4eb03a623525d0c61b101622445ce48d18a46186c5ce87d90faa1e7c40f88d109212e7e2f78a138c36284c5cec5790b7e16d2390c049051d18e639086390e192e6e1af836b10920e244254b998cba198c430852310a513260de81248363030c01a8138821f1e5c33285290992125c0d8810e972f1ce443b889d102225fa04ac287012a0a2a411c0cd017e208a5cac5231727076433284eb11a928263328a0895cb193434948c187c6148c572864b0ca223025c8c6010c0e108a04cc1b901312e3e05584d0971b277433b45eb8cce17ac33c4b8b88ee2e26328858c8b17162c545846308ed2e1e26c85210aa511ae3bd846b0cda1ad25c2c44f0a9d2a762bd8a9c9707045c4814b4789be2d1a5c0c4d90a42153a1e4ca170ebe0f225bfc1d516052df608d815296f705540dd815096f30b642ac8553011206dc35942d785b60b5c2da4b77877e11da5bac04b051d2dce11682350fd21aa405c832896e308b43564b6f81721aa25b6c1fd03da01d2041c081010619225b5c01507992da6041807f0aad2d9e0b584d0901b203433f4b4b8492250a400c38d1002135c5a54b658cce17b433c48018cf619fc334880096c7077c1d54b61804201325afc5ef13052d762718a0c8f971f2c4c148bd82120c5406388bd13f52d6e038804c96b30c04400c5f510011d0608483e316b2124c32a8651067e1d042db4b598f421e743a287a5067e194c2db4b57867e19542494b55816e03143544b5389b6237a5a8c0b30d592d3e40c8ab8966f19a450c8b370cf52d3633f8651138d2d2e2738b229693135c5a3c6690cf52d162738b438bea19fa5a0c67b0cf210c426b877a967f19244e489cb0fee135c27386670eb62cea59ec87d08e52cee1d5838d0716078446f4b39837e04a259bc8970f311e6e3cd854e966b149428f88de96671e943c84b318c2a2ae24e1c0bf03a2270c1974b2f865e0c9c06187e8965b1b4435986a90fd202d419446a58d4a0c9a4e4c9c90cfd28360638a0d102e204439d878f13a5283606389710cf627ec3268a0c9657089c1974b2988ce14a430d83e311812c9e1c8839311bd2c9601b8b1691a7234c2a74b218bce2c82591c2f91002237c590c6670cf12c7e1e885a68c3f187c30c88de8f2711842718792963b118406389de91ab235433d48d391a619ea58dc01f00560a2a554c44f0b8625a2453c1d3114d1006554840095cf2b9c3db4b1989a61202509ca1313052c5e2e183e307fd2c5633b88d30a9d1e6e3cd848c937f16fc30d89be92ef16fc4bb49c18c362702589c7cb0cfd2c460748334881b1034587c3b90b19) (q (ReplayFast.packedGroup 6 0x2102182c305183131363f48229064d2e162918b8487ab0f542d34af78c362bda404c0bd101131162328a0e92a7090c4a9441187be00bc2084259848e09640064c0d819a21fa5c9c1cd18992b9e01483dc92070d9466648c1810e0792431c7910c9631fa172c609195908365e5802f090907ae0cb8860837306e44818862832f212c0f582e515ce065c0dcc04b007e03a419a82511795065e573804503d60b9446080d5022e02bc0a783330372065c10648c18cc6230442b4ae783d60b944818ae710c703a419a8c0d10c52b9e17281eb0cc6215c48188c190a6148c437884f118220cc19a846101622b9a57bc891103216d43258a6c9207035408b815083d7215c425890305ca198442f885d0cc6214c29181eb172620ca0f5c85f03d603fc1f8884f01c6148c3328ca3146e235440581c30f2e055424a804b07c621320f5c3f103d6213a481c84b0cc20b943318ce119ca20f442e8853173232545ed884d0096240c08b811b0682186c578800d0c46311441c49038096240c57b8cd899cf186c6224ce599c2198c1f682e510ba21644298b99192a2f6c4268ce380960f442e6841099c3321435183650d121a1c60a850099bf287c1ed859c99bb20e41b18cad0c0a323266dc0e70019335e4268bdb10a532161c488489113193c325888898a31e5c6288c84836706cc24848c1918232ba637c16918dd332e275897099870f4c0184c95998620ca541c52115050b961728860814311a4050849295f708442db4623847a1c3c142444993a61eda172c85710960b9466582e50cc2112447c88e70712212464a862291832bec311c3f110bd112642e884d0cc6214c25783e301d20ccc19a825110b2170446086210c4607ac41984491736217a224c4eb089132561af886485cb0b944254c858f2e22442468651190a16da480c03f01be2402172c2e5192907ae071838903d6212264ac84f093e214c330885d11f22f6c42649678e0a1f020f5c96719aa24d464a81eb029600fc0064c5b8f2e206462d849099ab01140fb814a85cb0b9442f83f1195f198c4294901829607ac65742e588da198466a804b19ae03fc08b811b027e050c42e88e70a46330c4be88330f2e22fc3da881f071221241b28cdb00ea09b41a482a705ca0aac00682850a02240266dc52300ee29b4540866d0cde2c9a66bccd5009611b44738b99198620cc66b814b01a6037c66cc9350019278600e89e099af07dc0f58c95992a0d0a66ac46d0cc612ba3c9c0cd1422193c3c944498cca148c51b88d5166e20540e681e10f7a237c224854e93a721c443e89d298df07ac0cf4a9985f60eaa1c2c4e518dd0a663a386b5068e15ec1c28a99053111460eb8450838f071c0ea86b299a70d8c53d47678ece1c6a668c5231601333e306868a985730ac1934ccd8d461a22665c117027e21bc19a4cc981aa03940064cc78cca1c1a661c83d109e11846614967822e259a662c335049e2f2a4bdc3fd12f600e2661c0cd15cd26261ec898899830d5c4244cbf807e012c5e549e793ce19e265ec03f02a932ee01980b1029523de10188f6997312140118bca996f1404419476d8eda0fea65ac253048200324a5c24d129532ce1e785a2938f17bc4e34cb1829e055408e804500e932be0fb8074995b0d8c3434cab81be034c0064ca989c6213c24f8ca2994f16943058603084613dc240494d84d22532652c75d0d8d235e46b83aa808f011c03a49c78b8a271a651c4d309d625442414ca1816212225f5c0db17d5327e30284228a03140428a8422993b18342114c9b8c02169264cc5e30bee167c64bc24d10713256136807499270d941a54c9187ae108a2aac6990aa9323e27f8511084532363448c2f09fa108a4cfc99f064d322e05480f299130f4c2444c5389c6314a643c0ff190b09741a14c8385fa2d8a444c889064d2f9e5f3883891b30d9446c402d890200b42414c8189fa143c2114c7f910a1632629cc5313bd1cd639a832698fb12744334b2989f62ca263dc6890a1213e4600842294c329841d54c7990ba197c42949b5909e20cc289885e8853154c2148556925326d4494863e98ef0d8c3454c758e32297236fc6190dbd31ce0f08b02950b11545424c71817e21fa637c461019a11d262cc1f90ff51c4e1278c58846f02d40618874800b0014389823698db186c4664c6b85fa17dc4664c6987c61232633c211067d31962fa8c6389e619fa630c5f70cf1317e16283489403134c50044c989920d0a62ec1f9075d30ae615832e98b719345364c5981ca0ce262bc3bf0bde31562398c5392e619da57dc37715f5314607f8494989f0d7c1994c4d83c21ada2cdc4870906166c017840307b9312e125802505a531261248338956303bc5584c4781420cfa17ac77905ea0bec368490b92160af2443c32102020cfa441c8871105311617e8a5298870c544bacbdd046225d2529c5f317ba16fc5294c4189c6226261fc1b30265308e6118ba4933f1cdc43b88851022267a45dc8bb026530f605e86a89877031c4124c3986c2292a50ec26b143930de42c85ef10bd091612282d1186b180c3058422986717bc2ca4c31817e074435c4c2f8d0e11043444c2d8346069c047806692e321c444b8971065130ae06487e8985322ec197458b818e2b342c5832a984f031c23a4c25816e2022611c61b14a5308611787e89293) (ReplayFast.packedGroup 6 0xd8c67a471789562bc2294c35b12a5133e2e488fe895b080c520441386d6248a164c3671891095621f8ae683df02f40c3c31b0651006600c8058808f0e3c1c4801b1a0a20944248841059220f4330885d008e20cc2868c9306ca05c40c3883919ce21645c8868a830f07bc1508caa808f0e24424838f1082198442e861b0cc60fb4429801b059220f41c88d05074e060c06681870ea21d4c448887110fa0cbc11387170b7a095442684ad0096011c1458413051e09b46194187871221241c78841059220f4330885d0cc6214c5bf818683ab07541d5404780960d8c4b7834b115e011c5be80ab02fa01d44cb84cf1491061e52e80cd08c20e4c1c88389148a0ea40c3864f15fa13bc50741878da21bdc06684611092061c3c5879510321cec3828a6d18562dcc194852910b20c6c3f48165002e08bc4fd8190830f033453f847508ee134c26e818711be15fc5cd87310e6e1ad439587e918be0f1c41c8cd310b1317e2f4822f05852e6e6158d150651291652e80cd0c360e24424839307220eac17e883906c60d2c1a481570522291c3ca8ced1489291e39d870518560ca40c580170fd129160668a7f08ea134c26e8a7b11be21642bf8b730bca1c3439849fb89a625e6669883885932e6c1998d0706610a5e0e880c10265006e00d885e803b17242cf401b87260e4400d868d074e1a84682854b0592209414b885d003a260c61b85c91931007640b88110eb61cec3c789fb1332291400e8978948b0c6452342c9871221241c7884107223414331866110a621744b8885914ee20e4150824d18d6291468885bd0b862134025828f0b3e0b2462f4a458cca22d451b883309a607ec1b08a45182e340c2114d118c36202c40b881111221cec3c7871698d702c4066883315470d840f7471788c20ca4197865306320c6c2da82630e2e11da53bc61b0cca0bf45de85f718d6202c40b88130b8620643ad87d7109a29b41d58645095a14740e184470ae924be53c8a7711bd07be61c8c1706921fc414f82a5001a07bc5518422803724bc00d4aa380c23442497c38f0712199441e8849108224bc419835d0cc221744b888f110b120a6419835d105124be0e888b5102e1d6c1d582fd159506165de883880370e441c78389107a209442488410cc6214c230886506b60d7441c883305fa2ef42fb84f1102e226439681c709e2199455189d7003602ec0c286ad125e084c15f4d0380c632ac0d44c7583520184006497392e61e9a593c87f117226b2581c3bf0b8a2e2c2c680b7018a2a72547c1cb1a05291e3f48b2d0bce2c0a4b8c5ef13061f2c5db880b06020be4448897704220e3c63a496b8e32098a380c50d0e01179e0e58a8e842f085c13242978c3619941c483910726179c1808a5d12d625c45ac83010da21c7417e8b230ef2202c40b857f0e1a1cec14b831913f525ae06384db12d6291a2f3c5e712e313b450645e7818e179c0ed86b987561d4c17589708bcf0e4c1c886b90c36199452e86b70f0e25ac59385e71642233440985c30fae345e22b864492d7031c26d867b102e204439d878f13f625ac68ac01d0fd1344e0ed8037140925c644b8b2112e1344628581a898eb31d41314d0f803e0a120b3c12102ce02ba47ec5c511f92a8e3328aa297132e2423c4c95823a054a619c45b06252ba6022815495770bf457442558b862172121c25504860032023c4ad115e053c0aa811b008d2a8e2788aa3116923f61df85ef157630ca1bac37511fa3252686c4ed0ef1342e26d867a966717045994cc7998e20ca684c5f718d9341e664822106912b561f18a2515aa16e2262c4c508ca0592682c11310ad340e0ed86d0848f091c2cf402980520f6a680c0eb106533de41c8cf71065044e34683a708da044a565cacb107133de61c80ea822707ac0898cf7107a3404412885f09c628dc40b875b190534061c488391596212267ec6ff0dd52d4e28a8b5294ab289452a813499ef33dc5cd8cfc90530ccc4918acb10520cc201dc0150c3e0eec01d4829805620a267fc00f161133f61c48cf7189f21245d98957989e02ac4ab4cfb83fe20e267cc6891802140267bc11310792d4e303868a8227044c4254a9796d204da543c4650d69284e2f7825d142525c643889710652136c54346b98cca031c4cc86b910ee076c4088a37152e2c845a94b79818e1bfc43889d3031627ec4cc84d309ba13bc00b864f0ca60c6418d868b0d5a178c5bc4c2193f630844cc4cf58c0a0a941664b798ef6186436e49d5878a11ea4d8c4e1089a1562481c515199d1f0e3e387c28dcb21c44ea4113909e044c0f58857104a2d7442f411390ae213c08984d309ca0e2442489031065044e0f5882510ae213c06381df13a61d4c37587b707260eac4d88553071e2de429186e50226311618d8c4499e721d43d942f5871a0bd459d4cf1914a17ec5fc49cf817a273c55041eb83d62182677c23d04d60a22676c64d14fe2bf250fc601143d25264a488a499d7172442e4b738da21acc5b98c2a99d30e3c4204ce5862a2372670c86510790386070883299b317142c641eb83d6212a656c21104c907ae1c781ea92ab033c1e389551599328e06783c7159a22e423d465f8cbe2172622c0bd18892b360678acc992b33241994c7f90de0ce2550c0bd1541241e3518906983308a411780d094a7186c52941eb83d6)))) (q (q (ReplayFast.packedGroup 6 0x22c42b8113109e0bac66684d3136a026c0ef85230aa61f04382834b02ae063405f88c71079022e001831905d600ec427850519a620e432a883d10a6213404d8b89011620ca175c655107a026c001836510660d8c41c8853109a022e05f81d105fa30c41d582eb04521d6418d803708a601440454319909a214c18c8857071e21041c8c66117b6217218ccc8519d2213442c800310a61a8441e803b109e1f442e285050d16178c1c983910cc221744e083190fb6174c180873b16e620ca3e8c00301360d8c1b28839031e20ca350cc850cab000c1af8c230c47231c427441781de1b8c0d1816d10dd0c664e0861b0fa1065e2ee834e831f0bf41188c30800733a433180028037135c2f640038276198442e884d0136214c1c4884910be006c427894d107a2f6c42b8003107209340c7883318722fac551418f87c6074405f818f027227e43758653112e105c4c185bd0ca9063e05f81d107c600d401b831b06321604194873111222422001c3e30722000c35081970e76063c0ed85e7165e13d611782290c45063e36080030362063a0cbc7a1102e28dc0cb84f4831f0e443ad86c1075604dc17d8a5d031e040a350c00307c60e4401a803714ba063c08186230d5a1cc42348a90831f1fa433282290b020c9c0c7887708ce204427a400383a202fc001813913f2270c3798319045e1d5454c831a800702fc0e8839107260e243328035006e297436a831b0d421bec00182290b020594233818e929b04ec330885d109a026c4298389109209440f58335106602c407880dd03a2003449a80ff02661ba430d8bf289eb260c51b8b65086310c427a45ed8bfe17b43bf470b89b6118c4eb46e386ba22a22d9c57f0b651a861c8839314ba291c40b898316ca2d1c2ff88de8cab178c2cf4271871209c4424462387260e445964417827227e437486550f2e2244385848c86370e440818a5d0fd22baa150c255091109c661c82638a0e236c01680db001907ae1ae89bc832f12e4233848c831f2cbc3f48adc821f035c66d409b821e089c3d4809b032e02b442c818f19d1065e04d810f044e20943d4885f009602b442c897110ba0e3c2e58271108102b62e6893e8137065c41287a90d1a0e9c0f584a9015a1414131884d021e089c1c788410cc609a4429822517de0f8c04d40ad990a065c42f83a70d1a1a8441281eb0f5212a41c788410cc2217453b88390542098c27b8503186a108c15289890bc20d440068633015a24da131c185116e00320cbc10f104a065c41e868d074e07ac3d484a910b208c441c813b0a0a098c63b8c8484c71834561413b90b2217c4b8885d071e1984420410f99d220943d4868d074e07ac0878505095222dc09d831b009600340c788590b9a25320c7c82500961ea40cb883d0d1a0e9c0f58505095222dc18d800d04d2063c3118998831f07cc5be413b904a1ea434683a703d6043c28284a9116e213433188530dc60614330800d10ba09a412083e3044a026e2e1861b04d2083c412833b0f521a341d381eb0a0a12a41c483930722063c49a884901c6046c09e813b05420a9c4198285107201d4179809b00ee15bc52e86d10a3a1c6438e82630b722bdc3ea8725103e105c57e86928dc71b8c08749999072242e6738bee8dc7216441287a9032e20f434683a703d6141425488b707122124330818f10ba039c673800d054220e218dc0e7191106161ec8184821f33a4087831b104a1a341d381eb0f5212a467186630cc20fb218dc85f10b219844b8885c830b039c244410f904a1a341d381eb0f52043c5628832821f21341c48849104a0e3c420866310a6198442e83e3032e20f442f868d074e07ac3d484a9021e134c45b818f0162039c197800d10ee0a844088184831f12a4241410f87220e4c1c78389146e1cd4405881706320c6c3ad873b0e0a0cbc61580c90df229740e386a907561b8c03e810f02ca063a484c61b0b8616ca017c02f00191ea601d884e8e171a442d94197832e33a20dcc9091071065e01d868d074e209442781b90952065a0c5c0f1175d00ee01d8c84808f21fc420403b8076006c61180471a0a20f441980c706ca0d245c4829110b2174c0c58839046217cc485832e83170d9460b87f10f5230e45518a43061a062a2e9c365182e1fc417982fd107230e45518a430317003464e8c4a8077308c41e8047018200ec3a9887106520c64329864f03de266437f875b03a2006c1a285d310720d8c1a4834b0522055c0c5818d002e134c27784dd10ea29ec3bf88590c32179438545d3872607bc06081d118421be452e80510316064c26e81648077011c0e883910756011c611883d03a2006c17e883906c60d2c0ab834905222de4375830114ba011c06081d1148e20843ca83930d6e1ecc36886c90d8a0bf4682854b071e33b409c81330ba629f46098693188a240c26e803a8ba70304230891b14fe2e6c00a80590ba530ce419837712b5308e00d8be3871221244abc95717652e262868b53982e2d4c5318422966f32ac63a4417882e17e402a829b057d1b6e23186da95e30f142f88b8895cf33844124a938b92252a524c461152529160678c3c8bb317a42ec4a4189ae2cda4fdc5bf184524a62e1892892af0d7c4ab467380f233fa2ecc6730bb1273e1298bd8932f16fc5f1495386f233e2481c31b139d23fe1bc8902915f) (q (ReplayFast.packedGroup 6 0xeac502875300221c9c4388897085620f405a888104e22c841c5838d04521c7c359829b00f20afa215c35d0dc6089c43782bd02da249220cc415107204cc17e8a02882b042432a440f846a2dc21fec3c516690fe62a28b66871f138426a8471071d0fd629b8b28874b1dac1fe431f832610cc33e4319846226ca16ec4e113a90a5e18a8317107d06d60da852e8277256c419405785fa20e2000c0570cba04ec0ef81d1000220cc42b88410d2e0e0c38088488277195409d812d002d08ee58280370ffe14ca09dc655000204ec41e421d8bbe0bb4317413b8cba04ec10e86971082215c1c1838b071a21245d9835f0692055c148823b10661fc460b8297055a340463f42979066077c28084230632109447f85e31072320c17e8753140a1c9c33982be8477077c060829719fa00ea10ec841070621241af8349185e1a243438a3d0bba108a09dc10910810006000885e807713940c64001807600044304069835a30fa000c65d000220f442080c713fa0e2c1c68877172e1d5440884ed00d219a4333813b11bd08665aa8abf04321e0209dca0d09da031c0ed83010d7101a659080c7141a1c2c2768068825b031c4fe80b7821222ea040c0c712ba2b7c43f406b986a20e2034c8df16461df2000c00100af00ec4304001800221241c180178cba2102007c4ed0ba5000600781d11052003c1d481df03b6072c0e88345007600042fb808108c21d2c00b839316ca103c16e82e30efe1a9c35886cd0f061ebc11d852f0e4a1c9c3cb87ed091a191432083f500d5005e16e82e308c217dc40588171022204c3cb872d0f1e1f5c15f82bd0c8a190400b842b00ae1b1c364875d0f0a01a4035880f12360fd4297812d091d02062fb8345064a04ec3a5834b05c20b740ab808107262d9420786790ef21a9c327864b0c9a1e14363823b0e4a1ca4393878f0fda01a423b80b1016e031443c84f5043908ee15f82bd002e015a040c2dd05c617dc40588171022204c40a872d0f1e1f243eb82bf057a191400b842b00ae1b2c36386c90e221d743c2853100d610fc58186a70476199c2c1870c8003003c1d481db03960e2c000808107262d9420788de81030e2c0ef81db039600ec405879712ba1b543d7852f082a106408484610716077c0ed880b102e204439e87970d821e3c4ae86a1125e2a3c33484db018a2d5455f82190ff1000601d81d103b6072c2f38a8f0bee04ec1a5834902ae0a44040800107262d94207877880030c7c00085f71016205c408873d0e5a1e3c15f82bd16120844276842f067e04b423d408181020e4c5b28d0d0cfd02064058817014e1cb435682bf002e0af2035c06b05c6345a034c06b05c6191432083f908ad003e00784f101821584040400f801e00ec2b083ab0ea21d4c3cb8727112e0e4c5b283a50bee31042ff86a100d20d7441a865d105501a61a2834905220afc15e877f002e01a2350c03b071a2574330c41b0a5d17fe01d83ab0ea61c9c09d834905220afc15e8017068a17fc3bf80698d9a1d3403480568bff0eac3a9872702761d54379838b071a17fa09dc34506ba04ec32d88348bff0d2414882bf057a19cc113887b02710e9627685ff113101a603580690749195632d88528ba717fc33f421984320cfa2b0c2fd001d13d61138336801f20a427a8753001e0b641d544f589e2030401d887d146613d2007c00f105113d627886ff031a055c381883b0cb620da007c4f10182003c040c3ab0ea621f444b89dd1169003e27880c109ea205c40886c10e0a1e3c09c819308f60204007842f158d13d627880c1116a19fc4ee87950d821c1409c81930102003c2198ac6887f19a426d86da881f13b45a143938cd2342a1c7ca9d0b210e261338224805310fc014431b84e20b16067822f065d09c662686ac8277211c1ae8830813b09c442b409b943a2172001cce90f5204ec001868d074e0274162809b1072241c09d809b10720d8c64242eb9936320204dc00302761ea404e809b063613f45c888ee8137000c09d87a9013a026c63e868311dd026e175883d0136000c09d87a9013a0b1442b88530a460e2442483651066173405f81df07a20bf46418c310eaa1d6411386f30f7a263c09c855707da103a18dc3a7000604ec3d4809d058a1a3466642c58a0a09c62538866813b04ec34683a7013a20cc13882c510721a8c4a942718f5202744198003094e0b141388838858b2164162890b10790b1609d87a9013a20cc1bb88c6813b216404e82eb107a0e24424813b0f52026c34683a70d46063c66e409d800604ec3d484a70a0a026c0c1885902560bac41e818f071220e4424836318ee25bc63d86050c1a108c57a87df005a03cc03a8b8f0156116c2b0834f058e0b1404e431986be1a2a175cbe3027733a418d87a9000604ec42f809b05d6215c0ef8665195e148c18c88d48637217c09d809b05d6215c0ef87a90cca000c24e88530a462e5446a883309a60f442e6893f04822fac24342eb85d60c6c41e42eb80061ea409d83d1094e0bac41c824d194d0c6e09d8003048e1ea2175c7a9000604ec25382eb102e1d6c39d831b1066141c433431b8136074405f83ab065e0bec27a431989a6219a175cbbd10bd091e1e885cd04a2168a089c24704b20f54006408b96c6245415e407d80fa064a001c0030cc633a2001cc8510a61a340018675074e) (ReplayFast.packedGroup 6 0x23ba3c2c139026a073c4ed47839256046c1a1477d823601d23b6c26f00e91d9e07485ea8ebb00dc4f8438987660ec40f8830e854f0a9c1c4474d91ee1fea3a5c07512be0eba3a1c26b0b751ae61b286b88e53149c0d685528e4f02fc56c470189c617141df85ef169a1c022d4c5a9149908762d4821c803b007442e439387262172392c5a914b51c8e549885c8e3f33bc42e44cf899e217238eca6510b916862d0885c8e37262c42e4711931e2172386c9a110b909be137885c84d709ac42e462b8c562172313c62710b9196632c885c8b97172c42e45c78b8e2172385c5a9114518be2d4862e84e716a413945bb8b762172316c5a90c5918ce2d4863287db16a41f645cf8b52173a380c3bf09c6315c378c86308e51b8e18583b48dbf0f9c3b382648db7077454b46cd875228fa350c3590765047e025811f0d4224dc47b447f88fa11fc0aa46cb91ae26e2228c44f17022e1429184e90aae11440e4861f0522191a0a1c8f7028624da364c36f14f51ae60b88c2c8d4f187c14886408d470d6434446a1894a28b2339c6690e1519561ac83b08ca70d5c62e45ff807e2ee22f5c49f0905179e11387348bbf0c5c1a345d3820a071409945c989e21b5a2d9c4e512810f6653183d90b63266c211458381c6293a00dc67b003619e22b0c5ef19b1151611f88a8830f02d40c343938096172c145400f96ca003c1c9877a87ab17341ea42958ce20a5436f406d8212031c18a878b0f2a1cf43cb873b0d820cfc512832b026a04cc03482e1002601fc455806d07c61c6c6564531862e19c435a44f589d628a2011cbcb090a001c01144df97aa224c5fa41d596422d1c63288df16460752247c99f1112194c4f3443f8cd61ad2219c03703ba04da217c0bf17fd0f0606283c0885702ac1a5421989c619942918461021224744ae83a1073e07743d087990da21d1443e89df018a086220bc35d105d008e011823a882b289c3b643f990fa225c4bf43f58c82192430e88c087a7144c5ef43a98c2e16ca1bbc31711490cde0ec83aa85f7004441242eb81822ffa15fc2ad06910aee39d87c285371074210861085231a4c16c8afc8477302c0a841ff837604920efc0a90909063e301859e802f16c431f401180220004095884f0476063c33a869703fe20f432d8017016202fc41989b506f21a2c12383f915ea266c25a83d30cba04ac420812700ae30e40b880af0019005e11d818f0d2e215c0ff883d0cb6214c00b81df016d098e1268c9a83ff00440ff818e848f183464f418f8cba063a11dc65d0022063c4208001109e07441b1805683a33004646418f9082004442f818f107a196412381d1017e21fc1c6823a848f20cc420838310920d8461c87f106960d240068169053e228c4568074847721dc3aa881107562d1c5ac8c631645063e4208001109e09241c1884906b6281c525818a81670cbc39b8885174d004632e80108117227c44d4051817e0c54378401180a200443468001109e20e4420883305fa02cc42b8c830eaa1bcc045883d017e30c40c78bff044e2164429823b048e213211dcc830eaa1bcc5ff87590f7a07444dc84d90475022e059885719061d5437982fd1082196c4298bff070602c4424835f066e089c12888590be6022c1488348848f31f41e882ea84772c1409c8a79071608ea059c1d10002213c4208697082a141434480b3085d085e18a8aea81670d7c059883c83d7110430941db821202ce18a8aec80a3004441c88411066217c05988590bf6074417e8383075622643a984f309be1c9c44b85eb0efe1c8c1c5838d0d6e014416182bf04560a6a059c839002220cc0e88841016620f405f887f031321dc3aa89a6816720e4419885f0bee20e40e888410002213c17e83ab0ea6225c33f841507160e34123884d03a20eac3aa86f30ea61c9c3a8873d140a04cc6898035016606243688abf0d52319c16141cb8462220c5ee40118cba00420d0c77b0cd22d02008c011107221040ed883d0342072c0f58858839708c444041a18396068442b41eb8306000433a89b5070621241b28b5283b7072c42b8001109e060c33a89b510820ddc34585e319060bf43a987270856015a0e5c001109e210434b88d900ad068643b8755190506663358c608023004441c884110be068441e819903be2d8c3a98871112e220443f8b65045208bc05a86ad10ea2d0433485ed10f2139c44c4199871a0e2c17d8801113e06620d0c001109e07ac02b4199910208a415d40119082004402bc38310910046000884110ae105442f8839109e141c00881c304c620f418a80570bee0e2c2f38719033221646218231114a1cc439b873d0e560cfc10b82bc83330e2c0e18001109e215c2838263107a10540ed81cb0d1a196c32c83f510a621740cc83a9094e06821d4c6b70f6616f42e685c9109a21743a083e304be0aec39888770f2e204424a867f097214ba15dc881045e2cb20d0c84d07c6070c000884f10ae141c131883d062a076c0e5812b07160ea454786b70e3a1ecc0d0833f0e861e7c2498495097e14ba0d0c98d04c620f41a2825d04be0254113824111022fac006873702da1cac0d0804f0575098e1ae84168333141c46d848104c606641568c9080230044217c8490706210220cc2fd1576216c32040b7816e21fa008c0011082105441c885f109e0d1420c82fd0bee))) (q (ReplayFast.packedGroup 6 0xc409f8bef028605040a58153007a09fc25480b104ba0edc13e89d710b2213c14ecb33109909ee0a1813f006209ec1db427f809623ec0a94141828609b40188140828700c43c184888283046c4ca8074807b04fc01883b7027e24ac08d8031068609ec0a58b7d126a19742458bef10c2043c30d803d095d04fe4cc814080bb04fc1db403d8096050c47c83b71256046c1f889350296217c6648cab0d4220f44198849070a19c45a74031806200f4136826900ba198c429827f0d361a6466489d51956217c41e8793106509fe4308031007a09a4136805d0cc6214c058827f0d3a27546558cc710bd09fe018803d04d209b402e88f70cc6214c5f785230d3e248441e89d5195620cc5ed8385109a1e2c0258aff18b5053e1f889d4827f2df4495405d91ee1ffc3be814e807b1e0c14280450686046c03a811717de198c32e803f009621344298861001a089414e803d10be2f6c34e403d9072012c42686cd17dd00c613f804b00621e0c142403184fe23e4473846117de23ec025814304ba09b413485ad01fe045c08d813f001a24ac03a8bbb007a01dc42c840311a200c4430805b00ba1a64419883910be139427a880b10221e5c448878f09222e7423986170c3a0ff22d6c26904ba11845f7865d029621846648cab107a20cc1c2878b112216b429888490ffa0fc442f8359075e0d24215897704fa088c0068a1f10b109fe331827f17de197466b886084ff050c5f784a30d3612a434e884d10a62184427885f07c6170c30d891d0f16276412e826d04d22b5407f827f01621fe40a5883d007e0334006894d106509fe4278461109a26b423a885909e220cc655814b120209fc45849d98f060d0c0a2828493af2f6445845478a462bda265c4cb0a8d2756087884e87f313c41fc49c391f2212442989ed10bd26f64988838891305041db4097891210dc04b815493671bdc0b2431b840a07cc03a400f912e0c6c007437b856a0dea4d3c20508b615d24b8c4a912e2117c2b647f186c21fc24d0c25d01fe27da03fc07f1155267e2548505116d267647d8a2e908b05dc1a6468f88d2042c24845d584de0a1a1f3c8190baa0f9c55c87630cda1de22eac68f0d6a16b42ea482d86a623c22eac5d507ce1d943bd4417905a0d4c20b482d905a21124ccc30911ed263e675898d0e8600324b8c4ab10cd203e129880e8aa725c42a9498b84ba0cf457785ba8b5b20643cb85230ca2123432585ad157125fe02584ab02a925c6043854e92df1a7448341e78266079c09a48078d62201a4adc0b117990e8e19e82e1017e21fc39c89a50ba604d410b807f074505ce1a5817300e925662fd867e8c6b0b9c139440d888e18d4206495390fa1f1c55740d581aa045c3fc494d822e034c66a816700e924be1f1880b10221e5c3b7878f144a2c5c51980ff19750c6e0f7831a924b1414342461f891a125423381070c3d247630d889115f2321c2dc45ed8bda276248ac121068514f60fa853d0ae9242e2b884390ae92426284868482bb114c321409981320ec20adc15b02ba21e2483c3b1076607d4495460f883a108430748db83ea23661048074914319ac45048d780920a222c9c8810e6e21dc4428811133a164a467c0e9198922ee27b886690bb0da44ac45b187a221742d8408d811a0a1245ac7610ef522b61518605059922a62f588b70475222e1f1844f0ee61e7c58b8493092a00d423485251115228e18b8329072e153409688bd072a079e03f81e6912730ec4274449819a113c27284490b6503ce0c180f2911f138c51448898c3a0bdc32347ad8f5a1eac3b2877907ca0ea2441c1f500e91286250804b040e054c1db811d125521ee12888ce90eb081c0a7485784d60a2a2e3c5c711e91ae628286888b07107435c454b83f2160a18cc5f3063112be2a584ae8963152c258420b8a96082a28cc54b0a31145e2a58516896b152c25a445d8a9611722a3c54b0a8d15262a585488aeb15d442b456f8ade215a2b9c57310ad15c62b888568adb15b442b45778aee215a102c20510ad0826104885683e707cc42b41f583ea215a29ac53510ad13ee27d885689f313e442b45698ad2215a27bc4f710ad15962b28856840f081c42b455f8abe215a24dc49b10ad15ae2b588568947128c42b44a18942215a2b3c56710ad116e22d88568abb157442b455b8ab6215a29ec53d10ad14fe29f88568a7314e442b45378a6e215a29dc53b10ad140e28188568a17142c42b45098a12215a22cc45910ad141e283885683f707ec42b450d8a1a215a2b1c56310ad12a625488568a0b141442b46978d2e215a34dc69b10ad080610088568d3b1a7442b44a7894e215a3eec07300de1f72431c44115ad217630088f48e3b181c38e485b849a0072423c6e90e4d1fa625587e8907f24ac1db438986aa0e2241dc00b001203ca35dc9e90d75050647b826d028224da2b0c7910c96158241bc30b06ce0ec241ac329064e02e42074603854a180c1684831877223a2417c89710fa13c45c6423f847e0cd2415c26b0725203e2e6888e887f0c7421f47ff84062ba23fcc93711ee27bc0a546cd87c6170c2fb86651306186c636880b156e0bdc17f889118a2112c36647e987a202b41208253001a035c24246bb8d760cb23efc0e90665158644285608fa31ba409b47c386b2195404cc34b07660c2404c47a98c02) (q (ReplayFast.packedGroup 6 0x45e2e6825b06de0ebc4b7820b0a2623fc2cd4049904a0d0c07f885f107a01bc090812300920a1414685cd0992198c32e8b9910a6049443080070016316c12d86e9022e1c9c419412390be048c426413d8cc612d452c8125000e2f2a091c1210cc604f2090c2090d3a0eda08bc36f0a2607f45e040f5803e03540578bef023620f407a883901ee2124335831706862094331865d10a6218408b836d106602fc5d48123024206f424283b90356050a0dec5630aca0eda0d5c3b90356101c1e8828710b2089c3e541ab806606ac42641218686048c41e8825106602fc42980f710920c5c09084a7109a121c1dc8143006606ae2e183e3123a0e920a1c285051a089c12685bd12762162091c83b015200341258d0e824300b46458482822f0ec41d781c3037607fc52c81170a4623542698483178a12d420184050519045e2b58569090503de1aa84c9069503d633a82b501ea2164331885301ee19741a184c910c21b3442685cd11ea02b41e88c11196a07ac5e240f7909203d442c8663068619ac42981991016206432e88610c362ae4366884d015a129c1e881df196903d632e883d04621f2c430401f81aa2fbc32e8861003e089c128885901ea213c463836b022d03d606a801f10de198c429825110b2092441c865d10c2046c412846110ba20cc06080f501ee0cca07ac35306d6212442f84f10ce22eaa075c7cb10be03661b5896e803f02bc08d828501b20cd40a780eb003e03d407bc0a90685036606a89210cba046c00580090cc608944a1833513260cc41b480f501b20ac40398125126d03661078009001621842ee89351072198c42f80af050a0a1c5f7811b0676049403781ab13d601342d2840910b2088424082ff05ee134c359896b174102be08d88250286048c42682f317de046c185892b062220e406c81bd04d209d413e8921107a06fc42c880f001a04842cf80ad0c0e2e44300806702ea02bc07b850106e207b40d241bf94a601720dec11b17de048c42680d912560c2c41c82f3122a0d0c0df81bd0cba218413d883d14a621642e68cb50516167c0218b910c02003426882250d060d2c4dd427b90de248206cc05d10be24ac18582f3104a199413d834304ea09f41a088590cc603644294341976e217a06cc9351072217c2fb859f015a203c2d1884f001a0ee41e784611352184c41985dd0fba0364424883d12e6066213dc30b12560bcc1a082218242217c5db8859196a173414580430b3e00342d18225079e1774309412385e62fbc08d83ef01aa0c2c49583111072170c110883d072224541a180ff024606fc0dd88530cba218430d8bdb17e61f145ee8859196a09ec34e83fd086e117c30385a487fb15cc2ba850509650e461858839062224ac179825d04ea09f42e183ef0cc6214c1f183910cba21845ed861b12de1a740fa85b90fa61f1c5ee885907fa10dc22f86070b4d0ff62cf8683172214e42b943918b86217c2fb8c6d00b908865f780d50b8624ac185883905e6046c412866310a60e44134827504422484427885f0bee264c19a88491a0219ac4d4439197de245432e886f10c2248413dcd0910bd08861348275029f062c19a4145802220920a1c0111095050639c8737113a22145c5401180060044430413f870a03344a7411f8bd2237a08dc02101ab212c001805d8cba2182018c03f147500ae18b893080430084426802b03f200c4071897e80632fbc01880d510de20f465a88590056213c02e8cab047a20e4010884d17ba1f143cb811f10a6118449a814101fe2e64248405d805607e45f7803101aa32d442c857910de20f4010884d0096089c0a1899d023624ac3298849062e317402e837106da217c41c84e30cd617ec237405d80560084426804b0286046c495865303f205544ce811f18ba0dc44e1402b80620354437883d0042213408f88530096089c419802b109204fc4278a31019a050c4b28739113a0e1402e413f80620354437883d062e32d442c8bef08da04fc05889d5047a26f209fc021109a00c406a8cb510b221bc41e8bef12fe081c38b800d0cba08f44308b99107219c45ee88c914d900ae06a8021109a00c409f802f001a05140158ad2828b00c406a813f001a092c41c8833196a2164437883d0042213408f885300962fbc4278a31028605041c28c070f21050e49b88f702950506025805d840e23ec02e413f8062035465a8859044e2fbc11083490cba0d6443081178f96217a06ac021109a047c429804b0062089c00580d51706045c41e884f0cba24dc43088f704fe052c0a780b101a602ac42f8833070a1e5439d896510920d641a540218cc60fbc0188bef027e045c08d892b0042051465a8141001a173c10f4141827e045c0188cb510b2214c08d892b07de089c5f7824b1072173c2f98bc704ba137a010c02102860504103413d90a619745ed8860804304fc08b83ef0062089c5f78021027a214c006824110b22f2c607884e828700c40aa802b027e046c495811707de2fbc006821f001a09042e7405d806205540158117044e2fbc02e869d0d36217c430800d0f96090442c413f926e23dc09f8153006224dc47b813f029602c45f788530cba21840a084a9109e0d0c12e827516660edc42c869d049a217c366883882831974430839110a504fe0188277068500c60188cae807b239c426403184f6) (ReplayFast.packedGroup 6 0x7ac2ac420b897e12ec2a741ff8a422bca0f5c4b90aad077e0e681e10da1060626a847281f311cc232846310f1038e17f898481170904056402f804a03e2003c84f000e0dc442540079096001c289883d005e077a003c84b03d6022c00388c2812309bc14240078fca001c048851307de1f9400383d914c607fc6488af50b0612d433185551092040c43040078536144c308848707de144c12a83dd0352069c00381ed16da30740c0408b81b603b4006884b03d620e4071808b0a2621645a9884881170c942aa808a81c715540718849064a022e430808b02070e6442040e38462083c07180b107a6178c22785c504921cc439c87370f2e269444287d704162fd4324863f077a0f0c32f82ff05ee2184412810310a50926118893d0443007c420420b846216520ffc513090d07ae083884a83bf03bc24341bf93321a820dec92b123d06ee137891e835723ec103815482cf13ac4a0409986a602620adc1d703920c0a0a7c4a71175050e39d875b16fe0e2c1c68b72827b03a44bf408f8096023a017c0ef0a8a0ce442e802e826b1c643594097812e15da092c321188d045e32081170c7d02160428a9482470c8454341218d260e84296411b840e0eca08bc0890605024628983710a96038c62e809107b2019a083c69d0d71040e30c8a3f0c3e0fcc081813481eb126c24040eb8a4219bc5418c1f0aa61ca40f140d593262122057c7950e7627f2046c4a910e9007e5f780d5011a197443080af003e089c12880eb10b1007e06a801f0cba0234134811b104a32bc430892110be19940a7884f08c203d41b4813c81eb2184490885f0cca053c42788f1067230dc4d48d00815f1974430808d003e09a406a8bef0236198c4298523015e217c33280f5029e0fc442740f5815e217c412885307da0974113824904ee09e4128883910b217ec26f884d01ea2ac45d1883281eb12c420840af87da214c12e88f312420dac42c827704f2093c4638333109e12c405883df0539023e2e6828e811b1974045c86102362fbc05780d5003e023c427883d04d209b412e88250116217c046836f12de0ebc0e18b6d106602fc331885317b6148c42680f510b216fc4bb88d10a8e1f5408386e90f6a1fac40f8139170e10a44628b6914021a9a07ac60911dd023612e826d04d2023c045885f10c2023407a8371163903d641e8825106602fc07a883303a60d641a5834902ae088c60a868b0cc6134c429818d12ce231207ac839107a20cc41280bf011e213c4248671005621643318b9910a629b45ed8821109a1cec59580ac811b09b4046408b90c2213c33a866501162e7c42c80f506aa20e42fb86791016206408b8a6d109a17341e8866310a60fb429188db094e0edc43385670815045e3668cae81eb0ebc1d8869f11b5022e41e8825109203d441980bf011621845cf88590cca213c33c819914122c846328b470bc620e41268117109a173458f41178ef21eac43086650c36170c090876b022e1f5440f839b073a29b446f852d08a62c9207ac861173e21644278b6d01ea2134090880b03322fc441c41218b86218430d8891022f16e41f18cae81eb2fac41e83170b9a2eec1e8800d02ce121c03a84d30bce1c82047c83d04da2094047885f0cba218407a88db075e031c339811710660db441c8cc10bee199430d80c7005606641cd839d0e9e202c4088813045e08a440c878f0fae29b409084ed02461dec46f88790ec20bfc55083cb0b861902091c57f052904865198c2519e629f208bc665176a118465740f590be2d7441e408f904a20f4063846d04d209b412e80f510921f0c1ac8bb1011a1a641d7874b069220cc43081c3011e139408b82af024203dc42c89770fb22e6452b4121844e093437288590fa625da08bc359083e108460a85190d1503d632e883d062e2094063826904da0974430861b0ce2023407a884d022e0034331809f10a6118455c8821103a1cec43e8781065629a453f89e11235045e5dd885912ee1f6c39d8a7481eb02344308bdb195d023634e812111060eda024c24d011a03da00fcbef015e035400f883d0092213c08d889301e903de1b78bec81eb20f4412834301fe198c32e885310c2118408b80f7109219c407a885f15c2050c1b686bd106503d6331885306de048c0e180f4822f198c4298461104a1974430834301fe132441e8839024a048c08b81c309a603d4613837106b21e2c3ca8833109214c439d87050b0215fc4b28193031a08bc02a815a824b198c4298461104a1974430834301fe20f442f8ae10cca04940a1c3af040204f65da8832824b1974430885f0cca20f4412866310a620e423086cd176a213441985f706ae2124015874f10b2089c2e68286822f198c429865d068603fc41e88250246070c0dd81ff01ea0d641d686851092002c41c802b10b22e4430084d1056618b42a482f111b103d6331885312de2e6456d4049803e03540578bef023603d442f8049068603fc412866310a6048c0dd81ff00ea296400381171266013414281250d3a14144928bc5087a166a092c1bb041604f41b885991185048e32e8861107a0edc1d7869d06e22e644198c5b108d045e1a180a9022e0a1c14284070fc1045e1a180a9122a002c003866310a603fc4128117051a00cc091825b11ea181c2d841238cba21841b783af12de070c5cc8c5b0fa1))))) (q (q (q (ReplayFast.packedGroup 6 0xb7e16f85d68c0b0e2c302431f89e60c7a1adc35b128914de29b88608b33143c2cc46978d2e2182366c0c9017221e2364c6990732218235ec69d11d5064e06081d3032500f624583ef009600f45ba85ed925607c464a42c5858a07bc5df83268a772d145908b49071a17b21b0c361106510c643b81d486bb0d74419437595a219e21b9c53b10c10d6e2188872866320445de4007817e031c0038832808f011c41e4243895214d20dcc1b901d2213c1ba885f04860dcc419836706b62124335864f10c202c432d870710a5090e486824306611a9e6648334835306a4419425984b21a9a35dc99306a6243412c424f849e226a353c22500191a864d98a888b3730740b94593991e20ca2b6c35110911586558883289ff13fc41945559722249229cc503132111662b68459084510b614f88db0ac1105e2c08afa85f70d4c1d941fb862a19d42c3884b186e0e0c42481fb0462220417e8cf107b2164c39b838d071629843348667085a1cac46f807b058507ee425864f10c20bec33a8587186e0c5420b88170cfe134c0fd883303aa1efc43b883483f70d840fd8554882f0c5439d8143065220cc05883610a7207ec2cd8555001a13ec2858061084631bc15284168ce3030c138453589ee120a0e7c535039d19be13582248cbb1d0c32f83ea8cab0c6c2518cb08ca70eec43c400f90e2003a24cc1550296126459c44178afe092c20b430584960c12327c003109503be07788328c731274602462d877e0cb449c87390ca222745bb45b18096247c2b1826f0b620032312c1b70c3f06b4582461383f620ca15bc2b70a4e18e2165c5230c360e1416581d70f161e3c0e488190f722ae4540839f15f9184602280a917ed1836401834e8c1706dc08b41d58eaa20441c5838d03a90db61b688328c13174c16c8785010622aa0eec1dd010604e2302c38d0d6516c647b80a882cf059c2d887b68a0f141c41941e3962a15640d781e285c713c406686ba8403080441942d985c60b643204603873e0c0c32442a38d3a2492122c2a3048910461e884ab082117b663988de849b245c12640e581ca32f2280c2070a01179e33283d88bb30c544a445bb8dda04e22aac5391956286c2aa40af818e13c4057847a851b2d8414645b9818e228a00dcb93003516c605f8cca8b5b1ab4552434386860a321c7c465017611d212dc3c704b503e65358595122216442f8838f0afa03e2062c3c7018a24422d2c1d3118a2af45ff45a1912e1f1c2bc85ef161e19ac58c867c888310f42208480804b009441c424d849a20e21aac35510710f9e1f38838856b2d2c41c4031806220e2024c04910710a6e15a829a800f0ad400340f781ee20e22cdc7f11071166666788388b1722b441c45838c0620e21c4c389107115fe38788388aef1d3441c456b906e20e22b3c85b1071133e26788388acb168441c45638e3e20e204dc09b10711586371883883a3074441c4305860a20e2123c2471071098e1318838831f063c41c4557981220e2172c2e51071155659b88388487090c41c455398ee20e22a5c7231071151e457883886eb0dd441c4545929620e229ccc3910710b2616488388a63312c41c452d949620e2122c245107114a63818838828f051c41c4223856a088a12bc257107114863f988388a131fec41c430f861e20e2280c7fd1071137e4d188388993258c41c44bb856a249a02fc05f10710b1e1638838860f0c1c41c42a5854a20e2151c2a3107112e615a86128967181441c406180c220e21bcc3791071019e15a806686270ad418942af856a0aba168c2d110710b3e167883880c7018c41c44b18c1620e2246c60d10710b36166883885a70b4c41c437d856a0df21bfc2b506fd1226304883886c70d8c41c435b86b620e2125c24b107108f611e8838861b0c3441c436d86da20e21b0c36110710dce1b9883886cf0d9c41c4381856a0e020e7c4a30ae1071623080c1063a02dc45e81cf038a0e5456488aa88e715d421cc5710872117a154c26705520892237c07303e232c2222c63f0ef2237c3f38083162e189221bc49f07210a7e14f8838872322dc016800c859713942918390837f06fc32a4025859627dc07f8c590ff6080c222803f004a0542214c285050e012c2e74417859620e2054c15301520552208c0e9090910263648838880b0944659440394f620e216dc64905b618fa126c5cd049a2dd20f4c6d50e1207a21e6c461079a25f21ffc3ff16d60fea1fec41706650d561cc83b106aa21221f3c3550486281c121852905a6009400643df89f2142421143d98bee2ad21e9c3eb0b750f3659e8798874b17dc5fc8880873b04240638a5480372d9400d86690bda2cea1cdc42f017e30a21c8c78d07090dbe18b8a108657031c29184610212257418a806d0a9a0e8456d879d117e0cac23b8a7f0b1629a40ee87d7103e16243534343843e09ca1a0c57f0bb106ce29281b28643148c40c8797157207fc327864d07ce1232185c359020d0ace0e980c10b662af409942b189c619da14ec3bf0cca17bc62b86770ca2271a14ac3e30ee61d743a0810904be0984445427b8bde288213cc355107109de23083bf08e6158462b427589d6076444c426d8d522a22134c36f1071096e2bc83bf078a2922127c877102221ca09bc8b50799021e01b83ff010e04da124c79708ce1ad42608c6883d7) (q (ReplayFast.packedGroup 6 0x14dc42c869b0442214c08483c90bf602641a2866b063a0ed45d6817f109e024c253837712260edc43781c30aba19642d0873f0dd60cfc12e8285050e00cc2038ca1025d024e42c800108ae0dcc29f892b079202643358853076a2eb44278537068a05fc110812b024e1a6c42681db12260edc437855f0cb217043a0825d050a024c65c41db907a0dfc51c81da876b216400083730a7e24ac22b80990bf61a6c10083b506d20dde41e823106ee1cdc4428ba50cb10266429822102121a6c1d38849013220f418a88a50e621cf419f83a304020d5c1da43c986e62164000845710a60884084853f1256147434d856b055e20f405f8081062a31c439887390e6e1cf43cb89a5110a0cfc216884907ee19642bc825f087e11a461b85bf174a22842c6823509e60f221fbc109142a1a3c2488495006e0fdc1f98651154a103c2c8442d8d3609e4216834888b30d9c46344578a7e000434d883f040e209219cc50308b10abe100836d0769046e1b3869b023509de084823b8cb6214a011c53f0ae1005e0dc88248003088442581450676000400b8505095209dc07487670476008a13bc0170002212c13b801990b2006441e42778d2e249437286b9096612340a284230a6e1af44f94017802e07ee0a2884a802f000442c84a9003e07ec41e80e90906121465f82af08fe0c6c2b48744800309dc425884f0002007c420801706722b9c41e835f86be015a20cc5790cb10ce642c80199886196200bc2771096213c42c865b0002209400f8339037220f442088530cb23034398831508c215e435a838b071a21dc3aa8b7f002e1adc260863a802f3034398831508c215e435a838b0e7a0e340668b2710ee1d5439b87d7110a1ce444e86bf0f2e2dfc35b86cf0d661e1c36380170bca17c446f84dd098e064400c8478802f16fc2bc84610b1e163420783c50216115c24b801713ed0ce634b86aa84ef212c4278785109e1e0c32d801f10be212c42c81fb107a214c420833909e209dc42688fb009610643c6c5bf0cb1106642c895910261f5c40887c905fa17ec4e484190cb215e41f6840c8daf012c47d8b0704fd0ce642c861301c2267442685c50dae134c02b835d0672068c0b6886e8f07212c42c8783109e1e1600088248f07007c3c142cf86c20b3c31a80748f0706e441e81fb90be07ec42047458aba18a434a46f192a225fa15dc7a105761e6235ec5050952267c35e46b986c61ae2157c503055d1b5e23085fb077e1bc436b46e58d2e0de435c46ab8a1a0de43444283859e18d414181a8825314fc09444bd84021a6c1ab83b2868f0d1c25e86aa8d7b15c40f9817a8ca7123435e443582e20694163c2c7069901562778055077629fc225878f08690f0606387eb0fda206443e86e503fe202423d83c10452194a0e7c4f9040e073a288c51100c606a2376c34b02d201d228cc51d0dd90c1e1d883b3060e236a14dc29b0a311c562868688859f0d840b4834a8507017c03a4027859e0b34013806485031a6c10383b712560c2414182810a7e1a54392859e872b0e545528b511119171642c85c5109918d614f8348873b002458d86350bfd0b860638461021228941ce87a115921cec3a283cb127a0cfc3af82e10e2a32b20ddc1bb11ed0a86283849b04020a840d4477d86ae0eba11dc4a701d2012c4cf823a8ebb09ac56046a590ee1f24352474d88c201b4613474b8a7e1a52330c10d0cc11cbe43f8220855f13dc211417586d2233c28d4115884605d408a4073884201cc157884486df213c429884906de20f2395c17106951ca611880cd129e26aa391c83d06d62b9a38fc4a912a2141c241471792a217aa305c61b1016204c44888190fae21ac3058a6c87fb0d8429640ef833213d407783fc8e1f1cf43cb8b568e1320643cb81090a461c24248861515c911062208ac28e131e5c39e81090a46262c4fb470398b61ba2376c6150d29155e0b685568083010406f815480d3276c03481e68dc70e840f346bd80c60b4a34fcbfd07760e02304c1690381111605f860887030b6c222418383060e021bdc18306f50df60c1837c8a33060c28c437f83060dfa07dc18301f501960c1806482fb060c0be417f830605fa0bdc18302f5067e0cf8832834b069441941a7834e20ca0d1c1a310650de61bc88328a1b1434419450b8a1620ca27dc4fb106507b60f6883280bf017c419419b833620ca030c0611065016e02d883281bf037c41940ed81da20ca0cac195106506760ce883283fb07f441941f783ee20ca0fcc1f91065144e289883286cb0d94419435786ae20ca1b8c37110650da61b4883281a7034c41940db81b620ca031c0631065144628888328a2b1454419417182e220ca0b5c16b106505a60b4883282df05bc419416d82da20ca346c68d0d3d152634685488c671a3431946318d1a18c234ac69510c114fe29f88608d371a6c43046298c5221822a0c54110c118ae31588608d331a6443046598cb2218232dc65b10c116862df85a08c6f1944524440d8c6e10322dcc0010b71012648b8048832713940c9427b8b8a09ea0c0c463030117862728c02848b1084122408f84a2023a2ebc8fb134d0f5627c86bc84a7094c1ea44058b9a101203dc6010bc1006e44088770eaa0e2c40887370e560c5400882fd058629841c6807b0036079210ac4311819084610882150e5d) (ReplayFast.packedGroup 6 0x3540158019000221642bc85f30b7e0494412885f09ea202c408819511221e3c3e48849174e16341a9822b0146188a0e5c3410faa0ea20cac1d30b7e17cc42f822109ea13ac335881710262f2438287d7045608cc0718394824b0da442f8221118e213c271812510920d2c0b4816d125631fc0ca83ae824b16fc2f98579033219ac18e812510162f2435a88910456096a068c01901aa0dac34c80010396231c06841cb8826050e680890e81df20f4440822081ab050c42c40a5907a0884449893c805721640008019014a00ac06a85bf0be615e41d38221109a113c42f8701109e1f7c07480ef06a62c4c405881110262054424849f112210fc3e487d70f7a214c5ea858d0c7e082c234825f03950356015801901aa0512015c83d000221645ee87c91022074427a885f00321a6441e81d110b22f743e487ef0f9a1dcc3e28021037e212414b802b068202c406680b9044221642df85f3014a0004426844f17d2213c05285cf109a21642df8579000207dc24f885307c62ff4124829317a507de65f820d051d074642c8bdd0f921fbc40885f3014a006400081f903a2213442f827b10e60bcc3be884883eb213413d885e83a3051400c40d58032000434c836b08261c4c06888cb001902ce01082030c21029642c85bf0be6000400c80b3004204ac2bc8841014a20f4391885f09ea202c40888910f922e942c6822704562c44427825b087e0352052c021108202cc025823117ba0c543e787c90e76204419684f50162033442f884f11f21a644bf88a916f623dc6408629014902ce0a281f910be02cc41e818986d22192059c5f304622f743e480b3102202c4586897f109d05160fc869906e20eca00cc0191095028e12d8a508033051400c8001014621642f982fd04ea217a0a2c145031208841af886483130064051800110b220f411881d90442062444041438442310c41e4019828630cc00c41b3996e1a2200cc2210032028a0a4c64d0365050e110884b028a050c425814906ba015a0a4c14301c20cca0a1c0a3107a088442c8231109617cc00d885e814b1a5432d84ca8147088442580a3014a0d8c02b40a5909605144258001014a028c42c81b9107a19642df838b03ea213c0e881430eea1f043e787f70292015c3458c81054a0d220f7c9b91099052642c85bf0af200040ec85e3048e1a042c681ef0772266c24088f9029221342e78a23043d07d618a81d909ca0334606890507060e3439c873706021afc44e888500762bc43688ac70dee0f1c262847883df12dc0008859021e10dc57a899b10a623e41dc88690b8a213454f844f160a14941c040a59096004441280a3109607bc65b837900ae0ff405241ef80ae0de41fe81ef0aae00320f7c0610496137a052c0a501bf037c069800c83b712d456141cb8c2e2f4a0c0c6d90eca29c416d417f878a254a051c84b0022028c42f40f9877e1e543e7818114e2103c31680cf01f104f6030800c824b19fc5e788110c962732051c8590f1a2164000884b002e20f405185ef09d619fc40b81430441028e412884b10b200040bf8125002e20f42f7848f045a08d423680a312a2216442580010bde123c11383fd109a012c0e584d30cfe205c3ad8c73027a027c00680611985072e1b089510149049642c8017107a00042f7848f045a08d423681250147028c424412580020ff4110844f07de21642f7848f045a089c59f82f305f20c040e5880b102e1cf439d860510fe1c642078125013e0974132800d0b9e00fc14441cb860220020bfc5ef002e20f44278b0d10261f5c4c388170e76123c0f7813d881e181411040d1985e1a1c14d8688814b023414140a3862e19ac439880b102e1d6c39d838718e60ca406880a501460a62046c1f7059d000642c8001011a04f41b5826906b205fc424413d8d360ecc09e86950aba1a220bfc83d03961962098c84910a620f442085b9109d04be429883d10821d34427408d811a217a093c917055d024e10484a90c210236000869b10b2024c1108695011a04bc09e865b10a60424093856b06a617ec424866b175a213c09884a702fe07d446d862903b60ce421141db89ee14d45c7817b09a105fe34d86950c2a0edc2b8857505e6134c223867d102619643eb85bf0c8504c642c80010d3615ac2fd822110a604240958695026207d446d82090eee18ac17785cf051904c634d8695027a0d4c424866b076e0c44098841f0b5219620bac26b031504c642686950c2a117c2b984d30cfa202c5f98658824f1a6c34a813d044220f418a80bf18e2049c398873706fe1cf4442891713ee0edc12e81c311b604c4315803317ae0a1209ec3b3076207d43bb412f90b20004110869b040212f41db83b31092245c1b4831d107a25d432c4127844231c4398873d062a0e9c1a2865b10a604241d1833e811b21640008093003e088434d8825040e0ecc1db883f122e17ec0938853025e023417d884902fe213c25480e9027a242c2b8853502e905fe335846109e219f44058419087d02362fd82070d360ecc34a883d06fe0c541188659043a2f742df83510f9e0b8c401873b109e256c046412f840e21641ab8369109220f4097884d02fe213c25485070ae105fe118866b11f904be4ce88fb033a15c2093c207132a128c29e84a10871026611888fc8127017422b812b0a7e0dcc09380011256))) (q (ReplayFast.packedGroup 6 0x39c000800310961a74110884f000a213442c883d04620c643e7873b00fd03564278005109a0004001884b10b203ac192813501fa0352075c84f000a213422780010442217c42c85c50006212c2f9883d01d60c6418a88250f921ca40fc87ef06e219240bfc2f3075d039e1b5890680ff07740524005844200140008003109601fc072c8c706a604b203fc07f003306541104005803201fc42780010cca2164001884b0442039c002883d02fe03944128bad18f103962e5820711f6012c07280a9001a21bc42b417f8002199442c89c5101615e45e48bb7024608ac11982ff04d9001618a800481cf0884427807f0002199442c89c507e205fc63c407f90be0004001884b00fe039c105c36b118d039e03f822110be0004001884b01ce080e185812c81cf006441e88590462088410180e7073631e2073c221107a080c2e5800108da007c001884b104a12ac025865f0146035c073810f097609ac495839303e221b41cc81531092200c1ac834c84070c544ba885880ff217c03f80010006212c1b58221189e02061cc800080ff213c110885f0032216441e8231062a03341968737110a2f74040800104420fbc0fa882500fe31e20fac003109607ae34e81dd837e04b61cc88488103216441e801904420c54118884f019a0cb439b888517ba04fc63c407f862a000442c8461010222f409689550a560e7c03f41d785da18c200cc0010006212c077801882772b0431840ef86d204ea00cc0010032199442c89c5102e1cec0774195800221642ec883c82ff000440987d710221f2440588191122199442c85f30c3615e42df8ba714da21ac320863f03fe0ada077c83d046203ba0b1c371020d006600080031096217c00c869d06e208041d9884a80330004001884b026a006441e80010006212c42c8221062a050c4ba88a50b960526398870918f1050e41281f90de1006600080031096006409ac3691246050c42f40d58e46217a00cc01901aa03ae427812b107a224c0008859046217cc11080a50e721cdc4d2889d110a1f5c53481dd14e62a2206ac01910b216fc000883d109e0884068c32b18f10066412883d07de0004001884b026a05242e5865f10b208c401081f90096217c427822110a60dc418a80d1065a00042918859046217cc05880bd019e052c07f880312fa068c3cc8797117e134c3e380190f6a207c07580d48293216441e8231000217cc4cb861b174a294c22a844d0f8a0bdc3cb8891103226fc0ff814707ca148c55c81490521051e3b187690ef21adc336852714d904d642c85bf0cbe209442c85bf0b7a20f4118800107de000c42585f3004207e4025885f109e08844298371062a148c068832d0162052c07f880312fa068c0cf87a10f2e134c027872d0f6a153c31e82c281a3148c001884b03f21cc439c87970f7a33444be8a8107c203fc190814b0c2a1d0c06f40a78232003202cc6b110f21bec0b180a68057221c0808265086604d2012c6210db9006627085fd02fd00162fd80cd1232227c5e6400181a20064015802506ce051c33a800110b2231c48b82c9109e02c42718c3718361edc470800503a626c402c88490a5210ac28483e712be183c0be405989c6306c3db88a70cd6282c47486731352205c1e3870502b2064c2998ca500b1001627180b1064a20a46808849041e19ac33b8aab18a620441e3846108ca1f244298005174e197a068c02b002e009641e8025028e00ac00c800110b2034405f81d309d617bc33f88170e0a06340ab88a1109209e41a540ed81da0032068c02b00320db4012814700022164068884902b714240fe82ce81a317bc1b683a70cd621cc4058817102620543a3873b0fae1ef428481c303da07f41878075003e088416a8317008e0e5c05a80c3064e089c1168b2d08aa03442de85bf0ba9034608b82df068d00960f5883d104a080c0158019004a212403ec2790a1218d447b4025803200ac000814709d621642f7867f102a1ef440987d70cea0e9c105884f01a2009442681f5089e0b6c0ad8558804b213c110891709d617bc33f88110f92202c39e804b11f201f41d6820d0042245c5d38227050a0974385802480fb012c110866b122e13ac2f7867f10221f2440b8705101622441d3897f0162043c11e84c9032a09742bc85b70b6a21ac1f0840d072e272c18181d700f9082e0a380190056245c00084eb10b217bc33f88150f7a204c3eb88110f92202c448884f01a2082c426844f0c7e18541db869503861542105c917009623e410481c311ee082c106c5cb0375082e2bc8ba7044e0a1412e82ef0b6e16d434a83e1081a1542104c917076d034600c802b122e21642df85c5032a034411e810e840720940668147000213ac33a802b0032080c4248279186e142433f81c311ee205c14f8705069a055c01d4203828e000442c802b003217bc58688110f921e3c4058891019a1d3c1168235044e1c0418b866b09d6245c4268b750b7a2bc40ca85790c6e1e8a0f5c02b00320db441281d183f214220cac5cb16e90556099810113b61ab40ee845503d629c20a3c85f00560064092c699028d035654e858e818b16fc2bc893d0e721cdc2a6889d110a0b745348a6b018a297c3bd4091893e083465f846f02aa24ac04888f681a3172c4bf88f7061206ea051c04b0b9623e44bf8b7b125606ea015c65901a2) (q (ReplayFast.packedGroup 6 0xcc05f81d300020c5442c800300b2001409981390ba606c40808037153a180c3fb873b010a24f2063c001006600ac33a80899412205c39d8c71104a04b4000864f000a00ac346838881070004327800508b100ce000864f003e21040418033000a0204289836d1092154c1fe8247018a05c416381a6810b08b420786af08d5020e002891700560004346836d076101a61fe80df050501662368033806200ae015884f000a016400080031096140401940598442021433a802b000a0004001884b010603e408b8c3706762094332885900b204bc33b865f0af216fc3054059800a020c000802b0006212c07c8117107a0c5441280c7010a19d461b885900b21ba4398878b0fd6029456680690b12246c42985bf0cbd01a611680c700d1016600280830002000c42580f9010a13b426d805907de045c41e83150cca21644488819011215e430d86b50b7e11843d6812081131e5c39e805907de001404180010006212c07c8117107a0c5441280850cca216432f885308c2042424986b513ee0e7c2be86de80b30014000802b0006212c04180f9022e20f418a8825018e0d140428675186e199442c884d0b8a0efc14e814109b613b40528acd00b21e2c3e28b8a80b32164116800100b215ec54f81230f921fbc04440598742016208bc20106da33dc141850b09f6108c2ab8c7e81f3021433a8c37104a212407c883d018e093a07cc0010006212c04180ee810b001400080031096020c1b6885f0d3a1c52041c221010600cc0028085159620f2042c0f91049020e42f80010006212c34e800504d20c1a034c2d900d2020c0428138820f117c2b9408990b208b4000840f0d5221e4538861914ce18fc0448a8881db001400088590af2186c435811681cb0014240844104aa0b42015c0010056041c327804b000a000442c8207133a03b408780e514261322083c0010c9e001400088250442116441e80ed01f2141c100812d01fb09e406a40f990b20004638889f16bd03d60b6800c805700ac3278000805700ac0008221025a0014280402b8002000c002802b109603b642f8269020d00ae002884b08b200aa06ac3fd018a068c0d4816d0279031606d80ec805720f4002800110b22d7c405881711221cec019827904422094426887f18e202c428382010352144415081a300be214c0b8816900ea27040158422806700044248399044100c60008003018a00c44278221104a086442980330cbd03464e9881c818b217c062800501aa08840188825109e00040688858818b213c0188825003e08840008003109621642df861b018a0efc22780fd125204d441e80c7062a011c481873b01f10316000885f0c360014001884b00622094110884f122e216407a80c501ab33ec41e40c589ca03040e985bf062a0314651822d01a903d6000861b104a001442f82690442216409a883d018e0cac0628853044e194c04088490a8e32dc211817109a2154c2a1843503fa03ae03a80e7853e0d3206ac4e501aa294423d8a691516096c3ed88910d821fac22240d58b7e15e43c587950f221e3c44886c10fae1ee443581548063000401880030442212c00289170cea00043468354806721642bc80010cca00142f785bf0c160ac2018c84f10b200c41df803307de00140dc883d0002217c2e2844f01aa13944d787910f1e1dc43eb87b907f62a145c28b810ab2153c1f481af0301035600080031096001406a40e584d61322019c84f10b200c41df85c10af20004001884b000a245c1f781b9107a217c2e780d5019a13944d784010f2200cc44288b281ab09a40e84031909a001442780310002000c42589170b9606ec42f8269075d00c642680010006212c0028917037220f401888e70442217c165826903f20eba018c0010006212c06a84e5000a06e441e891710b2088416588530062089c11a822d085209744bb87d30fb221f43de838f150a09b2018c04b0002000c42580d5000a00c40dc80e50bc6088442f826907322124073846f0ffe054403a8119053e0d3434584cd02f9039e48b8531085603ea072c8590af2000430d8ba513f61f143e4889110321fbc4df82d703fe25a41f2844d08aa051a06ac84b000a02661b681d08063001442c85bd0b7e245c01885b1109901fe1ac82be803314341b88688800b000403f8003109608840728019000900ae184826f0556189c178400580fe217c002884d0b8a0004001884b10b217cc110820b107a00ac11883150a0a058c0fa8825017e0c9c15d87390e6e269444285950b1e0ee432880f510a6042450a83f3092500ae002884d089e0004110807f0b8a21642f9883d04620c544cb802b104a026406a85950b1e29ac1de83c30afa039c048852301d6136454e86cd05761a3a075c00110b208c42f98b850d4a1ee2073c0b1065a1cc439c87370cbe20643de87d708a2214a06ac221062a000442685c50f8a1f3c3e687c910321cec3de87ef065a02c422880918002000c425809110a500ae42c844f0002265c18a82310be60c9c35287310e721cdc3dc87ef0e7a269444280e305b618942ca858f15120f0c2be802b0d51026603f885f0a260004001884b06e2001441281f912a206a412a848680ff2164002884d109e01fc00086650b8a172403f8859000a213442780010cca026441e800301de212a03fc85f0002000c42580d50d3a) (ReplayFast.packedGroup 6 0x51c06f83b9029603fc1e6406786b2048421180db00ce091c390400590a6148c001884f08c2172c1f78841107a0c54097806d0e12042427087a70dd21ed41cf83a10db62584002416b84f60162041c003010610ec0d4405f86c20a0c0b584cd033e017c167405980b219620b5c1f70a2d04761dc80e480b3217c001884f07e231e2018c03100b1019e033807502d6069200ec0330039009e0018293122e009c136411583ba06a207cc1f1023a150c0bb81c081d705c421a81fd03da03aa059c3570e55009e01482d280072fbc32c8003004e02cc28284a9030a065c4cf864f0d3a0a840e783eb041502ce32c884101f2009c32781390cbe02cc09640f99082197c0ee80f9032e0fac21080270006045413580a30e86075c112411588421074087800d022a15244f98179025908e6289871684170774210800d047209ac051820a83a30744150420b8c620ba414340b383ba03e41ac800303b61a2c04184fd08fa00340ba80b30b35080e2898379049d009e013865883a314dc27b8570804f2fbc0134197841a000a0b6c51306e21a2a001c01f0cb2009c420864f0006080a0a4c3590259000e013864f0416009c4128003108209ec41e816d109a001c0ee8197044e0524197419783ba007409c865f10a61c2408483990dd21c9c42483650e5505b641e8825108200b412085cb03a2197c09c822710a6266c38480b10e620cba042c0ed084501361c5853a804f193c42f804d108205b410384a9004e0c540cb85f70bce260c113880b102e0774106801d0e7a1cec072887f010a02c425c86e10bb6197c1e9419789520c540cb8227047a1cd42698390832f077448b8197050e090c135810e82db2104332804d03ba0834155884d1306202c40a88190f7a05b42758b8518f105b632f816d1662214a0b6c1dd01f2083432e800d073221241ab816d0695065e072818f02e9013642f804d004e065c11388410cca0c541ec4197809a009c4208825032e31c443b8330832f013442081d103ba03e400e80e5010a12e42ed865d001a0e64424816d06ae065a0b7c35702e2069206dc3570fc5013642f8293004e2104412804d18e221dc40889830bc60992026c1d1009a00240ee8917031e036a026c1d103ba03e4026800c81b7077432e856316b618c2026c0db049207740c78175122e03e41b684ff02de068c0f681fd009a01d4137828880030e74000428185020002155cc990001001600282e0854b14e400042a18aaa000214fc6bb000101ee03d800084b30964000429d905a000214dc0050b090a6631c8000852f10440004245848a0002131c26300010a4e64b800085231ea4000424d849a000212bc25700010a36244800084f7152c000406b80d6000213ac00507fd09b62b2800084cb159c000425b880a000212ac2e50001094e4bc8000813b0274000425188120002127c4030001092e60280008493133c000404980920002123ccb50001022e045800081ef03dc000408f811e0002120c5c7000104de0028136847f2f84000414f829e000211cc98f000108d60028238815b02b4000423392e20002118c87b000108b62c180008457203c00042198bfe0002106c7e9000107de431800083eb1c7400041dd99d6000200ec01d0001076e38d800083a31c4400041bb8e1a00020d8c253000106be44a8000831f063c00041a999be0002089c113000106160c28000834f22c40004195993600020c0c989000105f62a2800082eb3244000416398fa00020aac8ef0001051e476800082832f94000413d927e000209ccb91000104d64e7800082672c2c000412391e60002090ca630001045e478800081f3263400040f391ca0002076c601000103962d18000818f165c00040a38482000204dc0050795025625880008113181c000408587ae0002041c59d000102062cf800080b3169c000403384a20002018c3cf000100b61e88000805717340004027907a009c00080e919d6263443d823f0019009e0008ceb131a0944388833502ea0252002c5870003007c01580311082009c000864f0056001448b808904d200b44128033109a173c5ed8853093e07dc08780d7047a2f9c2c5870b19020392019c02d104a0004044812d00b223e400280010c9e09a42cc852d021e2bd4290402d90b2009c00080890b7e00ac041883d0066074c05f809b10a60204424802d109a021437487310f6a1fac39381b1127a2e1c4348aa9020208b42f288788137000401580330123148c21781090e0500b61f7802b10b20014000864f0b7e186c48b8003091600b43988737112220643eb89bf03fe0f943b28a71074203b2016c49d006620f405f812b000a00043278269127a089c2a38c8113ea00b421580f28113020c41e803310be00ac0448000804f2104000812d0002193c0028279010620f4063803300b2217c48b809b0b3203e4412810f0146024424581171336091c21182a50c1a12b401341178002193c002827904aa0f74182857681f30004327800504f2020c41e80c710be16640158033025602fc32f8853085e169437484d30e12172c0ed4085805600043278005089e00cc05f81d3122e000c04289b90b761f043dd80370e760e843eb893d0c06089c2f185471902154a042c02b089e00cc0e98001000a134c27484d90aa6178c04286ef0de61f5c3dc863f0d222c12042c02b089e)))) (q (q (ReplayFast.packedGroup 6 0x2104018805d0272010c034c6c910910176015883d1126213c34584d3028e02041dc822708f622e40524031805605f4011402d80460a44016800310a6209441e822101220362016c2911902058a011c85f000600c4011805d040e00b414b806902361a6c17d865b109e0fb427885f71092214c33584610cfa20443c788fb133a28d403c406980d200b602e802d0042000c018820711f6008c000c02b000101e601589e48003012c4ce8001026501760188023005a017403c869b109e2094060808b10a61184278829d0ad621242fb8bc28117196c03cc05d00d3088414e812c80bb00b40118825109e13c44278a0d107900b6034800300ba0fb40188079013a00c4281869b094e053c016802b0816156c34a84230bb6055203cc0310cca0274269867b102e1cec253824b0162014a02ec65b00d2058c2698299016228dc40b873b00a7007c023403190be00c4011805310a6017414b884f08c213ac14f88490cd60a5c427802b006608c408985e3023a315202ec83d041a093442783850f1e0172029c85f0062014c0118031041a213c41e80cd0056093401e8221044e0c54196887700bb204427a4053894a012c2f6808e8063008c03c882703a600c442a805300660cd403480b110a2139451987950f1e1b043dc82eb1086231402e407980a600c4011802b00660a740348825109e214c424866b1352178c0404053804600c4412883d00a3088402888528063217c331803080771a8401d403180f200c4245802307de0a744128841109e212433580c103a613ac4a388e911aa19cc1fc88170f6e1c1415a85b303260564213805307322a3404d4079806201a601980ac8063007c01184eb07de00c441e8823104a210442781d3159e011c18a80af13fe193423284630e7221dc10b80150d7e20440828193063e063404d80790ebe1d8437a8aa502c900c632d82990162008c41e8a09102e1cec397402f885600ba011c0690062080404580a30d36196c47d8201003e267436b819d0045028e34d83b2812b037c0cd82448117000c47d82010442007c06d802b009609fc24580a91006091c1cc828b10921c2c1ab834c806303bc034885f104a00c441e8221003e17dc045884f13fa21dc4088983097a196c09840318442007c05180310259022e01684a70a0e1202034c069031201a442f883d0116007c42080c509c607e4015804b111e202c40b873d0e76025206dc04b0056214c47380da812b0e9404a887e81b702a4123803c818b04ac0a1884e812b02c4113814b13420a2a045c24d00d101ce01581bc80d303bc034885f107a2d74412404381b6091c0b880db084200ac1ab809500e60034495804301160a2204ac171084200ac1ab82a70dda0c4446b808b84460d3a017c17106ae05bc01781a280630d5c0158917052600c41fe818f084605c40738003005609cc46b828902e6010c006406980d2213a018c2930056025401840698ac2217c034883d0116088406280d309a602b411383a481b3022c062859301a700b4243406980560a4c09e4003803e000a027c6870d1213e409c404182c2177a013c1b51449000e0018658803b0d8403440058a6e13ec2b84003800a000c327801d0d3a0224020802702720452013c0050c9e0074420869d09f2009a020c0050c9e007406c80410032081c0b44041904a000c02084d30cbe04ba020c0050c9e007434e8841004f1a8c096401d804e193c0ee8033003a039421e811706ce12e42ee816b00821a9c4124041804e193c14e884903ba00cc07280ef0006213c418885e804f217c075804100da0774420883d062a1994001884f0c9e00140bb8207004e17dc33c881710221cec396878f026a0d5c093896d09a6142c21185d101a61954429846114660dd440480cf0536083c114821b05820af402782f3033e086407a40d381a6037c123875c826b077442083150006213c00280cd0e0e0cb44298227094604ec2378135034d04ee0ee892b051e06ec022876c824f0014327820703ba0d5c4b6812701a6037c123826b02761972093c207024d009e13c806b004d0106075885f0cca193c42f800502ee081c0b4804082ef210441e8003109e20940bb85f70cf2227c4fe417780d60992075c85f0cca193c0bb818501d601b20c2c83d1082000c427800519ca13ea075c421083a0774001885f01d612e40d440eb907a2104001884f04f2009c67280ea82ef217c420883d062a19943278003109e00140c2824d104a237427d8177109216e463c41858842107441e8003109e217c3278841000a17dc25c89830362205c39d89fd104a081c02088fb009604cc0d54177908220f418a8003109e09e446e80eb04c905ae019866e811302244844169800608ac47d804b133a04ce05480fa80331a7400c412786ae068c0b4810392560eba051c69b024d010610088fb009602a4020800d014620aa041c36500b308fc0d940058cb201643278123000a01b60818848800b00140b580590c9e01b41ac800303ba06fc041868b02721f8c12381a702660864039892a81071a04041406d800a2134001883d00b2193c4278825089207740368cb701da020a036c35900cf1a2c3958138800b2104096816b108220f418a864f00b2000c427865f10a6148c00288251422012c0df865f10a608ac1ac81f50b96000c42781f912da019c269868103b6) (q (ReplayFast.packedGroup 6 0x1c1d38001109a00941038841004600bc00481eb10bd0026001883d0b86186c0958665177a17dc004880b10222334229844b10321e3c17b8693074207a436a87af0042213c066870714f900860018665177a202c40c8a890c361a4c40b870510220c54254802109a6140c27b84230ba22a6c25f84c30f1206342c080c916dd00be42085010259008e0018841040e0004426801910be186c2e18023073217dc42488cd06ae05fa011c2070045009600f80071082009442f869d0292013a012c841104a20f4003802f0386080405f80b7004900be0018001109a001c2e1861b107a210441283a7005e214c3a0810904c22fcc55686e90e62202c6388bbd06da00e444986e2807311b428380d510922c841ad402f800e2104412883d0916009401c8893073221240178bbd102e1cec023402f86ae001c017850b09f61482017c36d0526245c141802f00d60b4c03185208073122c012849b007204b2012c0030cca31c439888771032204453681b7004900e60018001109a170c283802101f900de25489510a0e025a01ac4a903a100c600384bc804b2d1c5908c65100d0086001861b0cca17dc0048983088e202c2b7881914dd001e001802500421a64018883d005a212418b8125000e04ac000884d0b86196c1b7885308da0f8c0e580350f6a1f043dc87970e761dbc50c872f064e2ff405880c9044e0ee409b899b032a109421140358006088418b844f0b8600543fa8739072e22243978327019202e411486ad0d66038c3998a84802b000c2e183e30396113c3b9879f162e2ff450c8015026e13a454280390d8a2a92012c0070002213441e802110be009401b803509e900de012885f0002213403e8849141600d6405881110262054448876f0f1e1f5c3de800309d604ac22785c30ab2153c54281c904760e141f18b1717fa147c1d48015026e00e42fa86c305b61b3a012c00310be02642fb8001109a113c2e183a70442009442481990cd6202c40a800913961e5c3de861d0c2e0bfc001812b03c632a426b84e710a6237c59a83e3021a1252012c1f906ae25b402e83ae800f0004426883d00420e9c4128025024a00ec00381d3005a2124001883d04420c544128053042e27e43988101006e00d455286ad067a08a4191402d8d321f0a012c01f10be20f4000884d104a113c0b380031082000442688250b860084012803d10be20f441288150e722d145908053030e19c40d0402580062104000884d104a170c0108025109200b401ec295047500b642f866b107a210418a88250e92205439c8397168a2c845a48053030e0c9c3bf82370dfa084c020402586da056a011c36d0a110086011802d107a00f4010800300022134022804310fa21c437f844f0c36210418a8049019a1394196838f08f611d44ee8a69045e08a41dd865111c60e6435688790a4e1be42f4802502ca0ae40c840438006170c3db87ed103a010a024c0030002012428a845d196e07e41b8884d17b6214c1cc884912da18cc03d82ad01be1bb41888a2b00b6029c2564049800607e41b88001109a2f6c429868b02720e6442480f902050116010846d008a000c1288269051a245c14980f7059a110c3858049050a00fc032403d803e000c000884d004620f4412802d08da224c01e84490b86186c420805909a632dc2e883c101a2014202cc841005a00044268023107a209422483710d1604e41cc80b3109100f60018001109a113c2e1861b08da0e9c12884d3008a074c15989810b7600dc1108105007901161288001196e245c1498263005203da021c0030c3607fc2278aa90c8e22242fc85e905fe237c40d861e805b000c000885f109a199430d85c3089e1a34004801f005a210201ec39f0605008e00f803d0086000c000884d109e21045ed8853025a016406b810f048e008c03f8c8080470d6424f868b0242008c2408311008a031c10f405986b2127c2f5846f0ffe320460e807480a3000c30d81ff089e2aa432385f90bd20bfc54d4043807a0004021883d104a2134427884100a2000c2e1844f0c360c540e980bf10fe085c4fc87310e721cdc082803710321ef43eb81ff10d225a4444811e80a3094448b82931902151c0964043807a0dc4427884102da04e41cc872b109100f600180010c361a3442f884d1082199422785c3001200b648b83548047127c21b8481054e05d407c807480170f8c13a40098bee2ada000c023005a24b40168021000600b4004820711f6010c0118001003100260168023125a00b40108003107a00f4028884f00461a644208315005a00ac02581450cb6214c09f822716ea0a2c495830904e607c40058009010203ec39284990d2900f6001883d108201444278023007a214c165837100b201a4001802d009600ac011837103f225b41a1805d86221bb201ec003005a012c01588410916129401e80db048e07c408c807302a20e6438580ab0ad90146106802d804600b434e808900a20dac1ea823f0845014600f883d004600b434e804f06b2212400c8043109e20941f78841038a214c1cc865a8087008c34e8089029e0214151402d805a048c011402d804600b401d8825107a196c028403b8d3200c61b88058805b007c0168825107a21044278893006213940e98315181a274c6228a0f042e1ce43db8463020a1afc5428399007500c6011837100b2) (ReplayFast.packedGroup 6 0x3e003800d107a210418a800f00c208ea007c00705260a341bc824f196e14541318015031e00ac014804105a600fc2bf80590cb601f2006c009000e210441e885f0086026c04f83831092003417e85f7001e006c3a9873f0fda089c1c583ab071a01ac03280110c8a01dc0168035109a27dc01e807901fe00dc05582a700ea14fc304400d813e0ff41b0801d09f6142c211855704ae008400640439082002442f804d011a20f404d804300be2134016844f004e01a4429802f1482014c045404d80121f6c3e9875b112e0132046c009107a0c5400780a90ea6205c639838d07161cec04c86b280bf00ac149809510920ff4055808d00bd02561c18008804f001c32d4013804e004a018c0310025005604a8014803b007400a400b80162f4202fc00b00bd023604680148157037c00a40a9911e004a053c9b7002502963088014800300041be40a381c20052050c00b0a35027e3098014813b00041bd409b842a004a04cc2c50025003e0078012812f241400940938bc2004a048c31b0029023e0478014811710540094029801600a2043c5d700290216118801480ff3034009407d801612ba03dc1f3002901e647d801480071c2c00140738c5e000a036c3a90005004600883f5000501ae00888c080d33114009406580220792031ccc900290186508801280bb2914009405b80262fec001405996f6005202acab30025014e00989e300050146079801480971384009404989aa004a023c4610025011612f80028087138c009403f807e0052020c00b07b500f6025801480770004189403988f2004a01bc14d002900d62d58002805f0f8c001402d8b86000a012c0110221008e066801280430d84030822d084500662a084d08027213c005c00b005e0062005c0010c9e002c009401980020054425883d10be00b400f8001002a212c42f883d001612a4420801905fa17dc1c58021013e22dc38f84d303aa009444c8877019209c40e3402180020054005884b108200641c1884904860054000800b09521c7c15281810306108c15f800c8033000400a8003107a0c54425885f0c9e002c254871f0496075442688770faa006432d85c3064e08444294019800220f418a884b10be07540128877019202e411a832680271a5c04480150016141434b82a1006a14dc102823280170054011801500060004425801303b200dc17e846d041a213419b85c3089e1d543ab87590ede1f5c3de8647144207bc30b85f909b21dec3b0800b0041004e11080150006004c23689b512a2034c426885f0472214c1f18037107a0064000801512a2212c17e83ab0706070c42483650d16068c0b881388033004418a87510ea61e5c4388019064d00de000801310be212c110805705260a34101825306c632042878141045a151c18680648027004c017c023002900b6058895104420096218887e8027000400a884b107a11b4110820d109a008400183e30b860e2c227831514820e34012880b102e20443cb88910eb61cec3b78c730652220458b86d10142004c20b86a8804b000c22785c316422d14591877b16761d843aa876f04e9002e001844f00150086000864f0475006600c887e802f005c008c011001100660508c18802b00040fd40098002212a003c64f0003007c00180070002006400481b9002a081c0c4884d10820a7c0108849063a19ac2fb865b10a6009442784f108c219f4018880b125e032c05d86b508a616042d64025800e0024011c0e9035d00564208015004500860048007125a217a00ac003000e00240dc812b003200040c4884d053e13ac424866b004a214c1f18397089e17dc27a85c311a6204440988150396147c3b787d70f7a1a7c00a400980462094004801900421a6c003829d0ad621242fb866b004a214c4d4884f000e00cc19a818b01e2037400c869b005a1a5429b853f12560edc46d855f05520a94211402d8006001c019821d04b2099c46d8725076e09f404040258032196a010c0210047001c091885e80430024003829d10920004412884d154e203442785f708b10066003829d00d900260778007803e0084004883d0002213400388410032008c012884f019a00bc429803110be00b4424800307c6170c0e5802788c2033418a8c0d141e1cc426e84ef0f2e106c0134031800611841f185f709e220bc02a89d115c61e6433386690cc22892017c0090cb500960018001040e1a6c32d84a90502024c0a980a9025211ca011c2070d36082200cc00310820c54103869b0002213400c885f0b8602642fb8023109e196c42983e308c20a0425e88490cd6072c01289d109b613b435887af004e1e843cc879d0e7621f43c087a50fae259423b822713c6042c369815f005e097413085af050a237c179815c805f000c34d8ad50c2a1d2c41f4027804e2c02012c00308c20f8c09580b1019e02f40a580ff144a195c3cc879d0b02225c3b88a170cfa1b0c238897a8047081c00080368043007c41e882500422104004800700060004426865b10a60f8c13b869b18e21cc43cb8bf30a321252010c003000e20f400480311092210418a8001109a170c41283a70cb609dc429874104c200840298aeb0e7206b4011402180061d0412f83e3018602d401086ad0dd21dac0438aa4804726940f3402180061e5c38783970926125412f84670a5e08dc3d94009803e))) (q (ReplayFast.packedGroup 4 0x2842b74003803e00244208057001a0024002800f12ae06bc42f80b109ea205c40a87050f7a20140498157109a0d440018050801f001405181ae801b005c002c01f000e00340078697009e02240088013013a027c2868685027203b429b80050ae601e422f807100e61a52009c0070476001c00a884d005a20f4420800d001e1a5c041807f0e622244017806d00250056003883d108200340078697010601fc39c889d0046013c00a84d30d06051c1dc8039008e08ea00ac00700f21a5c34281390a6e15c4268822b012205e43d88247054d00460038009001a003c34b884104aa015a007c0091082015c0048841107a0054426838b089e003c17e83150022214c023802f071a006403486cb0f36078428f86b300b6026200cc009002a21340088853005e20f44208315001e0bf404b800d06ca00b4269804900961a2c2f18a210fd61fdc448875b00da0bd2008c009108220f400a884d07160c5400782fd012e0034245801109a632dc03486cb0ba207340f081df0daa1acc3738099004a1cc439c873d113a27dc02a804500b90056004884100ae00240138853108220f4007802b062a0bf404b800d010600542698681028e02041dc8227014e22e44404015801220f44208315001e0bf404b800d06ca019a008c00706ca1a2c09c81710031) (q (ReplayFast.packedGroup 2 0x4434b808900661a141ef8195001606ba008c005001a001c0018697010a00ac028808f02260b9c01d81390a6e021a004c005001a000c003800f1082255c0d7885f01620024426803104750026002800d000e000c0198085035e018c153809112ae003c015808f00f2096c089803b0972029422d842106e6) (ReplayFast.packedGroup 1 0xf8005001a001c001800f010a045c00480010d2e0224008800b02721a0c29b84d102f601bc03d8106801700340028003000e045c00780090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h31 h44 h56 h58 h59 h60 h64 h84 h92 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,(R Z1844 u44 44),Z2784⟩,⟨(R u7 Z340 7),(R u84 Z1008 84),(R (R Z2164 u105 105) u122 122),Z3198⟩,⟨Z496,(R u56 Z1202 56),Z2365,Z3454⟩,⟨(R Z651 u69 69),Z1552,(R u57 Z2503 57),Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),(R u101 Z1901 101),Z2817⟩,⟨(R u1 Z389 1),Z1054,Z2254,(R (R Z3312 u120 120) u124 124)⟩,⟨Z531,(R u57 Z1251 57),Z2385,Z3524⟩,⟨Z700,(R u31 Z1572 31),(R Z2590 u113 113),Z3724⟩⟩,⟨⟨⟨Z182,(R (R Z4047 u60 60) u124 124),Z182,Z182⟩,(R u84 Z894 84),(R u101 Z1939 101),(R (R u56 Z2881 56) u64 64)⟩,⟨Z453,(R Z1101 u30 30),(R u37 Z2290 37),Z3339⟩,⟨Z577,(R u123 Z1387 123),Z2420,Z3577⟩,⟨(R Z754 u95 95),Z1727,Z2650,Z3764⟩⟩,⟨⟨⟨Z290,(R (R Z4166 u60 60) u124 124),Z290,Z290⟩,Z935,(R u57 Z2067 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z478,(R u31 (R u7 Z1146 7) 31),Z2340,Z3412⟩,⟨(R Z621 u5 5),Z1534,Z2471,Z3635⟩,⟨Z778,Z1765,(R (R Z2748 u113 113) u125 125),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,Z1864,Z2797⟩,⟨(R u7 Z344 7),(R u84 Z1019 84),(R Z2169 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨Z503,(R u84 Z1213 84),Z2369,Z3472⟩,⟨Z670,(R u31 Z1557 31),Z2557,Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3961,(R u65 Z68 65),(R u65 Z68 65)⟩,Z869,(R u37 Z1907 37),Z2847⟩,⟨(R u65 Z415 65),Z1062,Z2262,Z3319⟩,⟨(R Z545 u67 67),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2394,Z3530⟩,⟨Z704,(R u31 Z1614 31),Z2594,Z3750⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4062 u60 60) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z901 84),Z2022,(R (R u56 Z2885 56) u64 64)⟩,⟨Z457,Z1117,Z2299,Z3373⟩,⟨Z587,(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z2433 u103 103),Z3595⟩,⟨Z762,(R Z1734 u33 33),(R u84 Z2677 84),Z3778⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z945 84),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨Z482,(R u71 Z1165 71),Z2344,Z3432⟩,⟨Z628,Z1538,Z2477,Z3651⟩,⟨Z783,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2757 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),Z1868,(R Z2802 u120 120)⟩,⟨(R u71 Z363 71),Z1023,(R (R Z2193 u44 44) u59 59),(R u31 Z3231 31)⟩,⟨(R Z515 u3 3),(R u84 Z1225 84),Z2373,Z3491⟩,⟨(R Z677 u30 30),(R u31 Z1562 31),(R Z2565 u58 58),Z3712⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,Z882,(R u37 Z1913 37),(R (R Z2856 u103 103) u120 120)⟩,⟨Z440,(R Z1073 u69 69),(R Z2272 u124 124),Z3324⟩,⟨(R Z568 u44 44),(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2407 u39 39),Z3563⟩,⟨(R u31 (R u7 Z719 7) 31),(R (R Z1654 u92 92) u95 95),Z2613,Z3756⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,(R u84 Z905 84),Z2029,(R u57 Z2926 57)⟩,⟨Z462,Z1127,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨(R Z596 u92 92),(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z2457 u44 44),Z3614⟩,⟨Z770,Z1752,Z2700,Z3784⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z952 84),Z2135,(R u57 Z3118 57)⟩,⟨Z486,(R Z1177 u95 95),Z2348,Z3437⟩,⟨Z635,Z1542,Z2484,Z3656⟩,⟨Z790,Z1819,(R u56 Z2765 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z827 1),(R u37 Z1885 37),(R u56 Z2808 56)⟩,⟨(R u71 Z368 71),(R Z1046 u5 5),Z2203,Z3294⟩,⟨Z523,(R u57 Z1244 57),Z2377,Z3501⟩,⟨Z684,(R u31 Z1566 31),Z2580,Z3718⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4014 u60 60) u124 124),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z887 u20 20),(R u101 Z1933 101),(R u56 Z2869 56)⟩,⟨Z446,Z1082,(R u37 Z2278 37),Z3331⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1340 u92 92) u122 122),Z2412,Z3569⟩,⟨(R u71 Z733 71),Z1712,(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4155 u60 60) u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z910,Z2048,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z472,(R u31 (R u7 Z1137 7) 31),Z2333,Z3390⟩,⟨Z602,Z1530,(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨Z774,Z1758,Z2722,Z3791⟩⟩,⟨⟨(R u7 Z335 7),(R u84 Z1000 84),(R Z2142 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z490,(R u56 Z1191 56),Z2358,Z3445⟩,⟨Z644,Z1546,(R u57 Z2490 57),Z3663⟩,⟨Z796,Z1830,(R u56 Z2769 56),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z801,Z1858,Z2786⟩,⟨(R u7 Z341 7),(R u84 Z1015 84),(R (R Z2166 u105 105) u122 122),Z3204⟩,⟨Z497,(R Z1203 u20 20),Z2366,Z3456⟩,⟨Z652,(R u31 Z1554 31),(R u57 Z2506 57),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2824⟩,⟨(R u1 Z392 1),Z1056,Z2256,(R (R Z3315 u120 120) u124 124)⟩,⟨Z538,(R u57 Z1253 57),Z2388,Z3525⟩,⟨Z701,(R u31 Z1577 31),(R (R Z2591 u113 113) u122 122),Z3733⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4048,(R u84 Z183 84),(R u84 Z183 84)⟩,Z895,(R u101 Z1940 101),(R u56 Z2882 56)⟩,⟨Z454,(R Z1102 u30 30),(R u37 Z2291 37),Z3351⟩,⟨Z579,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2421,Z3578⟩,⟨Z758,Z1728,(R u56 Z2653 56),Z3774⟩⟩,⟨⟨Z293,(R (R Z938 u3 3) u20 20),(R u57 Z2070 57),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z479,(R u31 (R u7 Z1149 7) 31),Z2341,Z3424⟩,⟨(R Z623 u5 5),Z1535,Z2473,Z3644⟩,⟨Z779,Z1773,Z2753,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z806,Z1865,Z2798⟩,⟨Z360,(R (R u84 Z1020 84) u92 92),Z2170,(R (R Z3209 u122 122) u125 125)⟩,⟨Z509,(R u84 Z1219 84),Z2370,Z3477⟩,⟨(R Z673 u30 30),(R u31 Z1558 31),Z2560,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R u65 Z69 65),(R u65 Z69 65)⟩,Z871,(R u37 Z1909 37),Z2850⟩,⟨(R u65 Z418 65),Z1064,Z2264,Z3321⟩,⟨Z546,(R (R Z1312 u28 28) u58 58),Z2401,Z3531⟩,⟨Z705,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2601,Z3752⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4076 u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z902 84),(R u56 Z2023 56),(R u57 Z2923 57)⟩,⟨Z458,Z1123,(R u101 Z2304 101),Z3375⟩,⟨(R Z593 u92 92),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2435,Z3610⟩,⟨Z764,(R Z1735 u33 33),(R u84 Z2683 84),Z3780⟩⟩,⟨⟨(R u7 Z305 7),(R u84 Z947 84),(R Z2086 u33 33),(R u57 Z3112 57)⟩,⟨Z483,(R u71 Z1167 71),Z2345,Z3433⟩,⟨Z629,Z1539,Z2480,Z3652⟩,⟨Z785,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2758,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z817 1),Z1869,(R Z2803 u120 120)⟩,⟨(R u71 Z365 71),Z1028,(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z519 u3 3),(R Z1232 u120 120),Z2374,Z3495⟩,⟨(R Z678 u30 30),(R u31 Z1563 31),(R Z2566 u58 58),Z3713⟩⟩,⟨⟨⟨Z141,(R (R Z3977 u60 60) u124 124),Z141,Z141⟩,Z883,(R u37 Z1915 37),(R (R Z2857 u103 103) u120 120)⟩,⟨Z441,(R Z1074 u69 69),(R Z2273 u124 124),Z3325⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2408 u39 39),Z3564⟩,⟨(R u31 (R u7 Z722 7) 31),(R (R Z1655 u92 92) u95 95),(R Z2615 u59 59),Z3757⟩⟩,⟨⟨⟨Z264,(R (R Z4144 u60 60) u124 124),Z264,Z264⟩,(R u84 Z906 84),(R u56 Z2030 56),(R u57 Z2927 57)⟩,⟨Z467,Z1128,Z2329,Z3385⟩,⟨(R Z597 u92 92),Z1527,(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨Z771,Z1753,(R u37 Z2710 37),Z3786⟩⟩,⟨⟨(R u71 Z330 71),(R Z969 u67 67),(R (R Z2138 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨Z487,Z1182,Z2349,Z3439⟩,⟨Z637,Z1543,Z2485,Z3658⟩,⟨Z791,Z1822,(R u56 Z2766 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z830 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2811 56)⟩,⟨(R u71 Z370 71),(R Z1049 u5 5),Z2250,Z3300⟩,⟨Z525,(R u57 Z1245 57),Z2380,Z3505⟩,⟨Z696,(R u31 Z1568 31),Z2583,Z3719⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4016,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z888 u20 20),(R u101 Z1936 101),(R u56 Z2875 56)⟩,⟨Z447,(R Z1097 u30 30),(R u37 Z2281 37),Z3333⟩,⟨Z573,Z1341,Z2414,Z3570⟩,⟨(R u71 Z736 71),Z1723,(R Z2643 u113 113),Z3761⟩⟩,⟨⟨⟨Z284,Z4156,Z284,Z284⟩,Z915,Z2055,(R u123 (R u121 Z3037 121) 123)⟩,⟨Z473,(R u7 Z1139 7),Z2335,Z3397⟩,⟨Z605,Z1531,Z2463,Z3619⟩,⟨Z775,(R Z1760 u97 97),(R u101 Z2729 101),Z3792⟩⟩,⟨⟨(R u7 Z336 7),(R u84 Z1002 84),(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z491,Z1196,Z2359,Z3446⟩,⟨(R Z646 u69 69),Z1547,(R u57 Z2493 57),Z3665⟩,⟨Z797,(R Z1839 u44 44),Z2771,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3861,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z802,Z1859,Z2788⟩,⟨(R u7 Z342 7),(R (R u84 Z1017 84) u92 92),(R (R Z2167 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨Z499,(R u84 Z1209 84),Z2367,Z3458⟩,⟨Z663,(R u31 Z1555 31),(R Z2511 u33 33),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3957 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z859 u89 89) u113 113),Z1905,(R Z2832 u39 39)⟩,⟨(R u1 Z396 1),Z1058,Z2258,Z3317⟩,⟨(R Z541 u67 67),Z1288,Z2389,Z3527⟩,⟨Z702,(R u31 Z1579 31),(R (R Z2592 u113 113) u122 122),Z3739⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4050,(R u84 Z184 84),(R u84 Z184 84)⟩,Z897,(R u101 Z1941 101),(R (R u56 Z2883 56) u64 64)⟩,⟨Z455,Z1106,(R u37 Z2294 37),Z3353⟩,⟨Z581,Z1447,Z2424,Z3579⟩,⟨Z759,Z1729,(R u56 Z2659 56),Z3775⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z940 u3 3) u20 20),(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨Z480,(R u71 Z1158 71),Z2342,Z3425⟩,⟨(R Z625 u5 5),Z1536,Z2474,Z3645⟩,⟨Z780,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2754 56),Z3809⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3874,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z808,Z1866,Z2799⟩,⟨(R u71 Z361 71),(R (R u84 Z1021 84) u92 92),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨Z512,(R u84 Z1220 84),Z2371,Z3479⟩,⟨(R Z675 u30 30),(R u31 Z1559 31),(R Z2562 u58 58),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3964,(R u65 Z70 65),(R u65 Z70 65)⟩,Z873,(R u37 Z1910 37),(R (R Z2853 u103 103) u120 120)⟩,⟨(R u65 Z424 65),Z1067,Z2267,Z3322⟩,⟨Z547,(R (R Z1313 u30 30) u58 58),(R Z2404 u39 39),Z3534⟩,⟨(R u31 (R u7 Z713 7) 31),Z1648,Z2606,Z3753⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4111 u60 60) u124 124),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z903 84),(R u56 Z2025 56),(R u57 Z2924 57)⟩,⟨Z459,Z1124,(R u101 Z2311 101),Z3380⟩,⟨Z594,(R (R Z1497 u95 95) u125 125),Z2439,Z3612⟩,⟨Z768,(R Z1737 u33 33),(R u84 Z2689 84),Z3782⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u84 Z948 84),Z2117,(R u57 Z3116 57)⟩,⟨Z484,(R u71 Z1171 71),Z2346,Z3434⟩,⟨Z631,Z1540,Z2482,Z3653⟩,⟨Z787,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2762,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z821 1),(R u37 Z1875 37),Z2806⟩,⟨(R u71 Z366 71),Z1032,(R (R Z2195 u44 44) u59 59),(R (R Z3261 u95 95) u125 125)⟩,⟨Z520,(R u57 Z1239 57),Z2375,Z3498⟩,⟨Z679,(R u31 Z1564 31),(R Z2567 u58 58),Z3715⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,Z884,Z1931,(R u56 Z2862 56)⟩,⟨Z443,Z1076,(R Z2274 u124 124),Z3327⟩,⟨(R (R Z570 u28 28) u44 44),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2409,Z3566⟩,⟨(R u7 Z723 7),(R Z1656 u95 95),(R Z2616 u59 59),Z3758⟩⟩,⟨⟨⟨Z267,Z4145,Z267,Z267⟩,Z907,(R u56 Z2031 56),(R u57 Z2928 57)⟩,⟨Z469,Z1129,Z2330,Z3386⟩,⟨(R Z598 u92 92),Z1528,(R Z2459 u64 64),Z3616⟩,⟨Z772,Z1754,(R u37 Z2712 37),Z3787⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u84 Z997 84),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨Z488,Z1184,Z2351,Z3441⟩,⟨Z638,Z1544,Z2486,Z3660⟩,⟨Z794,Z1824,(R u56 Z2767 56),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,Z833,(R u101 Z1891 101),(R u56 Z2813 56)⟩,⟨Z386,Z1050,Z2251,Z3306⟩,⟨Z526,(R u57 Z1248 57),Z2382,Z3519⟩,⟨Z697,(R u31 Z1569 31),(R (R Z2588 u113 113) u122 122),Z3721⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4031 u60 60) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z891 84),(R u101 Z1937 101),(R u56 Z2878 56)⟩,⟨Z450,(R Z1098 u30 30),(R u37 Z2285 37),Z3335⟩,⟨Z574,(R u31 Z1358 31),Z2415,Z3572⟩,⟨(R u71 Z742 71),Z1724,Z2647,Z3762⟩⟩,⟨⟨⟨Z285,(R (R Z4159 u60 60) u124 124),Z285,Z285⟩,Z917,(R (R Z2058 u103 103) u120 120),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z476,(R u31 (R u7 Z1143 7) 31),Z2336,Z3401⟩,⟨Z609,Z1532,Z2465,Z3620⟩,⟨Z776,(R Z1761 u97 97),(R u101 Z2736 101),Z3801⟩⟩,⟨⟨(R u7 Z337 7),(R u84 Z1003 84),Z2154,(R (R Z3183 u30 30) u58 58)⟩,⟨Z492,(R u56 Z1197 56),Z2361,Z3449⟩,⟨(R Z647 u69 69),Z1550,(R u57 Z2497 57),Z3666⟩,⟨Z798,(R Z1842 u44 44),Z2772,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z803,Z1860,Z2796⟩,⟨(R u7 Z343 7),(R (R u84 Z1018 84) u92 92),(R (R Z2168 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨Z500,Z1210,Z2368,Z3469⟩,⟨Z667,(R u31 Z1556 31),Z2541,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,Z864,(R u37 Z1906 37),Z2845⟩,⟨Z410,Z1060,Z2260,Z3318⟩,⟨(R Z544 u67 67),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2392,Z3528⟩,⟨Z703,Z1606,(R Z2593 u122 122),Z3746⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,Z899,Z2011,(R (R u56 Z2884 56) u64 64)⟩,⟨Z456,Z1112,(R u37 Z2296 37),Z3372⟩,⟨Z583,(R Z1472 u30 30),(R Z2430 u103 103),Z3589⟩,⟨Z761,Z1732,Z2676,Z3776⟩⟩,⟨⟨(R Z296 u69 69),(R u84 Z944 84),(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨Z481,(R u71 Z1161 71),Z2343,Z3427⟩,⟨Z626,Z1537,Z2475,Z3649⟩,⟨Z782,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u56 Z2755 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1867,(R Z2800 u120 120)⟩,⟨(R u71 Z362 71),(R (R u84 Z1022 84) u92 92),(R Z2192 u44 44),(R u31 Z3226 31)⟩,⟨(R Z514 u3 3),Z1222,Z2372,Z3488⟩,⟨(R Z676 u30 30),(R u31 Z1560 31),(R Z2563 u58 58),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3965,(R u65 Z71 65),(R u65 Z71 65)⟩,Z881,(R u37 Z1912 37),(R (R Z2855 u103 103) u120 120)⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1072 u69 69),(R Z2270 u124 124),Z3323⟩,⟨(R Z567 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2406 u39 39),Z3545⟩,⟨(R u7 Z714 7),(R (R Z1653 u92 92) u95 95),Z2607,Z3754⟩⟩,⟨⟨⟨Z247,(R (R Z4137 u60 60) u124 124),Z247,Z247⟩,(R u84 Z904 84),(R u56 Z2028 56),(R u57 Z2925 57)⟩,⟨Z460,Z1126,(R u101 Z2317 101),Z3382⟩,⟨(R Z595 u92 92),(R (R Z1498 u89 89) u125 125),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z769,Z1750,(R (R Z2694 u120 120) u124 124),Z3783⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z950 84),Z2126,(R u57 Z3117 57)⟩,⟨Z485,(R u71 Z1174 71),Z2347,Z3436⟩,⟨Z632,Z1541,Z2483,Z3654⟩,⟨Z788,Z1818,(R u56 Z2764 56),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z823 1),(R u37 Z1876 37),(R u56 Z2807 56)⟩,⟨(R u71 Z367 71),(R Z1044 u5 5),(R Z2196 u59 59),Z3293⟩,⟨Z522,(R u57 Z1242 57),Z2376,Z3500⟩,⟨Z681,(R u31 Z1565 31),Z2579,Z3716⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,(R Z885 u20 20),(R u101 Z1932 101),(R u56 Z2865 56)⟩,⟨Z444,Z1077,Z2276,Z3328⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1339 u89 89) u122 122),Z2411,Z3568⟩,⟨(R u31 (R u7 Z725 7) 31),(R (R Z1657 u92 92) u95 95),(R Z2618 u59 59),Z3759⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4150 u60 60) u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z909,(R Z2033 u39 39),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z470,(R u7 Z1135 7),Z2332,Z3388⟩,⟨Z599,Z1529,(R (R Z2460 u44 44) u64 64),Z3617⟩,⟨Z773,Z1755,(R u37 Z2716 37),Z3789⟩⟩,⟨⟨Z334,(R u84 Z999 84),(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨Z489,(R u56 Z1186 56),Z2356,Z3443⟩,⟨Z641,Z1545,Z2487,Z3661⟩,⟨Z795,Z1828,(R u56 Z2768 56),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),(R u101 Z1892 101),(R u56 Z2815 56)⟩,⟨Z387,Z1051,Z2253,(R (R Z3311 u120 120) u124 124)⟩,⟨Z529,(R u57 Z1250 57),Z2383,Z3521⟩,⟨Z699,(R u31 Z1571 31),(R (R Z2589 u113 113) u122 122),Z3722⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4034,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z892 84),(R u101 Z1938 101),(R (R u56 Z2880 56) u64 64)⟩,⟨Z452,(R Z1100 u30 30),(R u37 Z2287 37),Z3337⟩,⟨Z576,(R (R Z1365 u28 28) u59 59),Z2418,Z3574⟩,⟨(R u71 Z749 71),Z1726,(R u56 Z2648 56),Z3763⟩⟩,⟨⟨⟨Z287,(R (R Z4165 u60 60) u124 124),Z287,Z287⟩,Z932,(R (R Z2060 u103 103) u120 120),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z477,(R u7 Z1145 7),Z2339,Z3403⟩,⟨Z611,Z1533,Z2468,Z3632⟩,⟨Z777,(R Z1763 u97 97),(R u101 Z2742 101),Z3803⟩⟩,⟨⟨(R u7 Z339 7),(R u84 Z1006 84),Z2161,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z493,(R u56 Z1198 56),Z2362,Z3452⟩,⟨(R Z649 u69 69),Z1551,(R u57 Z2499 57),Z3670⟩,⟨Z799,(R Z1843 u44 44),Z2773,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
