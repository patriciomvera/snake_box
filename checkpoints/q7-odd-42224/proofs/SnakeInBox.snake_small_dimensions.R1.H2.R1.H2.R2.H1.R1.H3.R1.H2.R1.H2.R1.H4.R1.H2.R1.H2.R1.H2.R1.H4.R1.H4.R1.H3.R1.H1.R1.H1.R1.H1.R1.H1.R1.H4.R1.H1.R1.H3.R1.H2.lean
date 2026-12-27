import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2375948 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 114912455598217) (lf 109412288176133265261609002)) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 6107603027) (lf 2056419)) (node (node (lf 87421443301523) (lf 12214460470) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 14967087323) (lf 3490053)) (node (node (lf 990878240020267148) (lf 138553498501216) (lf 990878240020267148) (lf 990878240020267148)) (lf 1564735) (lf 141302345474265) (lf 3227973))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (lf 1026919682631049378) (lf 1925325) (lf 68726792478765)) (node (node (lf 82814444134824463330082835) (lf 15436316700) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390243469) (lf 121510599237843) (lf 8389615707)) (node (node (lf 88520954929301) (lf 15436562490) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 68725987057749) (lf 3522835)) (node (lf 14966579355) (lf 12752126112) (lf 15504007331) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 1105987) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 15906513101) (lf 130307497500845)) (node (node (lf 29139004497941) (lf 16644374568) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 1540282755513368598) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 2031683) (lf 50031738724379) (lf 50031738724379)) (lf 100617260679318) (lf 139103322218709) (lf 3375401)) (node (lf 15100813471) (lf 55530505183301) (lf 8707908163813707907236) (lf 3359067))) (node (node (node (lf 647185) (lf 2031751) (lf 647185) (lf 647185)) (lf 1044931881915957384) (lf 1958095) (lf 7449747505)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 3288703017) (lf 119311307448473) (lf 141304224751841)) (node (node (lf 1286173) (lf 15301640271) (lf 1286173) (lf 1286173)) (lf 1126004372998078634) (lf 6510338139) (lf 3424565)) (node (lf 12013838499) (lf 12027628456416746422278) (lf 136904835916005) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 99517145063587) (lf 8560262142083443769540) (lf 15906726059)) (node (node (lf 10805715085) (lf 92369446043676) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 14698586323) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 125356540198966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170915) (lf 14967070875) (lf 3178761)) (node (node (lf 4228128799) (lf 2031846) (lf 4228128799) (lf 4228128799)) (lf 4228309039) (lf 9445746397716005191840) (lf 3293511))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1630343) (lf 1630343)) (lf 10846928735012479320070) (lf 1925315) (lf 8389501005)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 792728653582860428) (lf 117112149942421) (lf 1007675)) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (lf 99517749035156) (lf 68725987057693) (lf 3522841)) (node (lf 1318945) (lf 17181311136) (lf 13134568226422340206660) (lf 3375445))) (node (node (node (lf 900812294652502150) (lf 1695751) (lf 900812294652502150) (lf 900812294652502150)) (lf 89464347790445215167578120) (lf 15906611405) (lf 1067481769849749676)) (node (node (lf 46732801155093) (lf 102266124582956) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 5973385241) (lf 141304224653533)) (node (node (lf 10404369013426501156891) (lf 13422420040) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3691421721) (lf 139103322218653) (lf 3522857)) (node (lf 10805813393) (lf 55531042086981) (lf 128108608643239) (lf 3375457))) (node (node (node (lf 1187975) (lf 92369177608216) (lf 1187975) (lf 1187975)) (lf 58827026571307) (lf 6510223433) (lf 1657385143260479568)) (node (node (lf 810733705035423890) (lf 12080242740) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 136904298930329) (lf 141304157634784)) (node (node (lf 51129505521685) (lf 2031695) (lf 51129505521685) (lf 51129505521685)) (lf 9224227823600260169882) (lf 6510338079) (lf 3359031)) (node (lf 15235080355) (lf 44535120453701) (lf 136904835915945) (lf 3359083)))) (node (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (lf 125906229436579) (lf 8560262142083443753096) (lf 16846250155)) (node (node (lf 14026940553) (lf 102265050841116) (lf 14026940553) (lf 14026940553)) (lf 90673421238059478307651620) (lf 1744981) (lf 140754200363224)) (node (node (lf 18143619768341) (lf 12482797626) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 1810525) (lf 3211535)) (node (lf 6375596059) (lf 12819325087) (lf 1859683) (lf 3424585))) (node (node (node (lf 22541666230281) (lf 11275395112) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 5436448837) (lf 68726792429613)) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (lf 1062944631225090188) (lf 990910679573217428) (lf 16980598971)) (node (node (lf 972865490711134356) (lf 14227767363) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228309015) (lf 68725718491165) (lf 3326235)) (node (lf 18143888220177) (lf 680003) (lf 13134568226422339960868) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (lf 97318121808009) (lf 1695823) (lf 909419)) (node (node (lf 46732801122309) (lf 13892943916) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 53332287332425) (lf 139105000063196)) (node (node (lf 120407194837147) (lf 125357748158536) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 139103053652125) (lf 3309867)) (node (lf 15100813465) (lf 117111747322053) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 1657384043480219696)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 1117015867454455960) (lf 3252619)) (node (node (lf 88521223397525) (lf 123159530176596) (lf 88521223397525) (lf 88521223397525)) (lf 33539064438813) (lf 122610177917086) (lf 3227961)) (node (lf 29140078338083) (lf 99135754527523827993837576) (lf 128108474212521) (lf 3408241)))) (node (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 12175328519692063703106) (lf 8389501035)) (node (node (lf 1204243) (lf 13892812828) (lf 1204243) (lf 1204243)) (lf 97318390292645) (lf 12544200349672429731860) (lf 140754200363224)) (node (node (lf 1677893641) (lf 13893058618) (lf 1677893641) (lf 1677893641)) (lf 33538661834773) (lf 68725718605909) (lf 3326223)) (node (lf 10805829783) (lf 860289795624386718) (lf 15504023779) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 12214255623) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338427555) (lf 7315628109) (lf 130307900350637)) (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 6375923735) (lf 1711436586065690716)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 139103053766869) (lf 3277089)) (node (lf 10625473221738958618640) (lf 1728707) (lf 128108474179749) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (lf 792726454291169416) (lf 909391) (lf 131407344681134)) (node (node (lf 117108257235091) (lf 15436447788) (lf 117108257235091) (lf 117108257235091)) (lf 26941189365801) (lf 123709622493385) (lf 210014909087838)) (node (node (lf 102815008776339) (lf 14227767375) (lf 102815008776339) (lf 102815008776339)) (lf 94905178115550791936065562) (lf 9298167940976811278492) (lf 3457325)) (node (lf 2886000675) (lf 954875284611965122) (lf 7047258185) (lf 3309923))) (node (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 941365585509941392) (lf 811091)) (node (node (lf 3691192343) (lf 102266795671606) (lf 3691192343) (lf 3691192343)) (lf 1466419) (lf 6241869851) (lf 3391749)) (node (node (lf 720662262378037388) (lf 138552693194836) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810925) (lf 12986944728738600517664) (lf 3326269)) (node (lf 55528357437477) (lf 110514274869385) (lf 1925227) (lf 3506545))))) (node (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 55528357404677) (lf 119310502109321) (lf 16040960235)) (node (node (lf 5436088337) (lf 15436283928) (lf 5436088337) (lf 5436088337)) (lf 837765199746654370) (lf 5704933395) (lf 2056403)) (node (node (lf 100615582834835) (lf 13893025846) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 14832853203) (lf 3514795)) (node (node (lf 990879889489035404) (lf 15436906596) (lf 990879889489035404) (lf 990879889489035404)) (lf 4228341815) (lf 123709890961569) (lf 3342661))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (lf 1026919682631073957) (lf 1794255) (lf 8389501029)) (node (node (lf 10134659219) (lf 16644276252) (lf 10134659219) (lf 10134659219)) (lf 130304007577765) (lf 119311307530437) (lf 8389615675)) (node (node (lf 119307280507029) (lf 16644522042) (lf 119307280507029) (lf 119307280507029)) (lf 99517816152213) (lf 53332555767837) (lf 3178773)) (node (lf 12819095703) (lf 17181425840) (lf 15772442787) (lf 3244369))) (node (node (node (lf 756688309946753158) (lf 1597575) (lf 756688309946753158) (lf 756688309946753158)) (lf 8486322024707295297670) (lf 14832738501) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 138549740404776) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 1777753) (lf 141304224768237)) (node (node (lf 50029859659795) (lf 2031811) (lf 50029859659795) (lf 50029859659795)) (lf 104465886920854) (lf 123709890928797) (lf 3408169)) (node (lf 88521223381137) (lf 55531042054213) (lf 1044961022799544484) (lf 3490139))) (node (node (node (lf 647199) (lf 16912449543) (lf 647199) (lf 647199)) (lf 1044931881915941000) (lf 1712209) (lf 7315726417)) (node (node (lf 117108525703317) (lf 12080144436) (lf 117108525703317) (lf 117108525703317)) (lf 3288702993) (lf 136903762026649) (lf 17249050873)) (node (node (lf 18143888236557) (lf 15302516836) (lf 18143888236557) (lf 18143888236557)) (lf 1126004372998078618) (lf 6510338139) (lf 3473717)) (node (lf 15235063971) (lf 927851487757353094) (lf 128108608659657) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 125905424130211) (lf 7969930299079227113608) (lf 16040943843)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (lf 1417261) (lf 14295916691) (lf 1728691)) (node (node (lf 711652314142883974) (lf 15436529718) (lf 711652314142883974) (lf 711652314142883974)) (lf 12148170899) (lf 14698569883) (lf 3178765)) (node (node (lf 6375612447) (lf 16913318012) (lf 6375612447) (lf 6375612447)) (lf 4228309023) (lf 9445746397716005126304) (lf 3342663))) (node (node (node (lf 1122313) (lf 10469212167) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 1925339) (lf 8389500973)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 1062946280693907620) (lf 121510599237829) (lf 8255135803)) (node (node (lf 119307817394325) (lf 1695811) (lf 119307817394325) (lf 119307817394325)) (lf 99517749035156) (lf 68725718556749) (lf 3162395)) (node (lf 18144022470681) (lf 1597507) (lf 13134568226422340206628) (lf 3391829))) (node (node (node (lf 1155085) (lf 1105999) (lf 1155085) (lf 1155085)) (lf 97318121824421) (lf 14832738445) (lf 1135037413930401964)) (node (node (lf 29139004465157) (lf 11543273516) (lf 29139004465157) (lf 29139004465157)) (lf 12819226795) (lf 6510288969) (lf 1153060609606910172)) (node (node (lf 10404369013426501148690) (lf 13893173320) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691323417) (lf 139103053717709) (lf 3162411)) (node (lf 15100813469) (lf 55531042021381) (lf 131407277777063) (lf 3408225))) (node (node (node (lf 1302673) (lf 94568200896536) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 53331750363153) (lf 1657385143260479536)) (node (node (lf 954848893111279762) (lf 13893009460) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702701) (lf 136903761928345) (lf 3162371)) (node (node (lf 51129237020685) (lf 2031823) (lf 51129237020685) (lf 51129237020685)) (lf 33539064504365) (lf 778331) (lf 3424567)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 128108608430249) (lf 3539307)))) (node (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 99517413531813) (lf 647245) (lf 9224444023324234498218)) (node (node (lf 11879587985) (lf 10469531676) (lf 11879587985) (lf 11879587985)) (lf 90673421184014633310388236) (lf 46734814781461) (lf 17181909224)) (node (node (lf 1677910037) (lf 13087752250) (lf 1677910037) (lf 1677910037)) (lf 12550824099) (lf 53332555817045) (lf 3244303)) (node (lf 4228112407) (lf 12819292335) (lf 7181475939) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 11543830572) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 5436448781) (lf 59930162339885)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (lf 1062946280693858444) (lf 972894631594852500) (lf 16846250171)) (node (node (lf 972861642219094152) (lf 14228676692) (lf 972861642219094152) (lf 972861642219094152)) (lf 11437260579116744491030) (lf 123709890978005) (lf 3490077)) (node (lf 53328528777241) (lf 811075) (lf 130307766132963) (lf 3539285))) (node (node (node (lf 9887797112474236461060) (lf 15033171975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104984289445) (lf 663631) (lf 909359)) (node (node (lf 83418980732527781374738436) (lf 116559775957036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 53332287332377) (lf 140754468831452)) (node (node (lf 102814874558611) (lf 15436677192) (lf 102814874558611) (lf 102814874558611)) (lf 34638576050203) (lf 9298167940976811344076) (lf 3326251)) (node (lf 15100813457) (lf 125907840344261) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 1433735) (lf 10201096216) (lf 1433735) (lf 1433735)) (lf 10994736881380318601250) (lf 123709085556937) (lf 1007715)) (node (node (lf 30238247673875) (lf 15436513332) (lf 30238247673875) (lf 30238247673875)) (lf 11879686289) (lf 1794139) (lf 3293443)) (node (node (lf 86322065875085) (lf 125358553464916) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860077) (lf 1843297) (lf 3359035)) (node (lf 55528894275619) (lf 99135754527527676485877768) (lf 136904835670185) (lf 3441009)))) (node (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (lf 810742502202319010) (lf 1695949) (lf 7315742765)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 95119232770189) (lf 12544182333624451366932) (lf 2056315)) (node (node (lf 2214797321) (lf 116560715481146) (lf 2214797321) (lf 2214797321)) (lf 4094074917) (lf 51133398294557) (lf 3440913)) (node (lf 12819112095) (lf 17248542897) (lf 15772459235) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 12214919222) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 100344827939109294114897932) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 1540282755513466950) (lf 1711436586065690684)) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (lf 855784546461073558) (lf 121510733455517) (lf 3227943)) (node (lf 88521357631641) (lf 1859779) (lf 130307497435301) (lf 3473751))) (node (node (node (lf 112711552966797) (lf 1884167) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 1712335) (lf 7449976937)) (node (node (lf 99516339626131) (lf 16644407340) (lf 99516339626131) (lf 99516339626131)) (lf 3288719405) (lf 136904298930389) (lf 210014909087806)) (node (node (lf 120409073868947) (lf 14228774996) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 9298154428528259072156) (lf 3522861)) (node (lf 6644129827) (lf 1026932878649893058) (lf 7047258153) (lf 3342691))) (node (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 1008921229322190992) (lf 811059)) (node (node (lf 3691175955) (lf 12214362166) (lf 3691175955) (lf 3691175955)) (lf 3691421747) (lf 6376087579) (lf 3424517)) (node (node (lf 8117288054694580748428) (lf 125359358771296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 12986944728738600452128) (lf 3350935)) (node (lf 55528894308389) (lf 128107132035271) (lf 7315742763) (lf 3539313))))) (node (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 128106595131529) (lf 15906726115)) (node (node (lf 82209907429036952849055752) (lf 16644243480) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 745555) (lf 2056371)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 16846135515) (lf 3547567)) (node (node (lf 1302559) (lf 16644866148) (lf 1302559) (lf 1302559)) (lf 4228341807) (lf 9445746397716005191888) (lf 3211591))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 1925327) (lf 7315693645)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 130304007577741) (lf 121510330785989) (lf 1007723)) (node (node (lf 119307817394327) (lf 138550948364346) (lf 119307817394327) (lf 119307817394327)) (lf 12148162724) (lf 68725987057741) (lf 3211543)) (node (lf 14966841503) (lf 17181425824) (lf 1876069) (lf 3293521))) (node (node (node (lf 900803498022609030) (lf 13422362631) (lf 900803498022609030) (lf 900803498022609030)) (lf 1384489) (lf 15906480325) (lf 1135037413930598604)) (node (node (lf 29138736029701) (lf 98967589650476) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 6510288981) (lf 141304224768221)) (node (node (lf 50031738707987) (lf 16912449603) (lf 50031738707987) (lf 50031738707987)) (lf 855784546461073558) (lf 139103322218701) (lf 3424553)) (node (lf 10805813401) (lf 46734143692805) (lf 1062975421309026468) (lf 3539291))) (node (node (node (lf 647215) (lf 16912539772) (lf 647215) (lf 647215)) (lf 1400875) (lf 5436448841) (lf 7315529777)) (node (node (lf 117110136316053) (lf 13087703092) (lf 117110136316053) (lf 117110136316053)) (lf 3288670225) (lf 136904298930377) (lf 17249050849)) (node (node (lf 51129505521691) (lf 1884239) (lf 51129505521691) (lf 51129505521691)) (lf 1126004372998013082) (lf 794719) (lf 3506485)) (node (lf 11476983971) (lf 1035941177349128326) (lf 128108608659625) (lf 3506533)))) (node (node (node (node (lf 106663500726406) (lf 3391869) (lf 106663500726406) (lf 106663500726406)) (lf 99517413499043) (lf 8560262138234951729288) (lf 16846282987)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (lf 26941055131685) (lf 14698569875) (lf 137454121795762)) (node (node (lf 819742003734659206) (lf 16644489270) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550856883) (lf 16846119067) (lf 3195149)) (node (node (lf 2080595991) (lf 16913465468) (lf 2080595991) (lf 2080595991)) (lf 12819325111) (lf 9445746397715736690848) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 10470088732) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707747) (lf 1053962173398220994) (lf 7315497005)) (node (node (lf 12013723795) (lf 102265856147496) (lf 12013723795) (lf 12013723795)) (lf 8707655931444491223180) (lf 121510599237781) (lf 16980599019)) (node (node (lf 720660063086346376) (lf 1597519) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148048020) (lf 51132995575837) (lf 3195163)) (node (lf 53328528793629) (lf 565315) (lf 13134550210374361710628) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 1695879) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 15906480269) (lf 1135037413527748780)) (node (node (lf 46731190509573) (lf 13087637548) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 6510288921) (lf 140754468946156)) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (lf 3557105689) (lf 121510330736797) (lf 3195179)) (node (lf 10805780625) (lf 97926090784102505085681668) (lf 1071984270166999238) (lf 3440993))) (node (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (lf 58826892337187) (lf 5436416017) (lf 1657385143260282928)) (node (node (lf 954862087250813074) (lf 116560312827956) (lf 954862087250813074) (lf 954862087250813074)) (lf 11879702697) (lf 1117015867454554312) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 16912449615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 778271) (lf 3506487)) (node (lf 1351717) (lf 99135754527527676485877828) (lf 136904835899593) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 745551) (lf 1941613)) (node (node (lf 14027202705) (lf 13087506460) (lf 14027202705) (lf 14027202705)) (lf 90673421238057828838834188) (lf 51132995510293) (lf 17181909208)) (node (node (lf 2214797335) (lf 109963645616186) (lf 2214797335) (lf 2214797335)) (lf 12550824083) (lf 68725987057755) (lf 3260687)) (node (lf 6375596055) (lf 12819292319) (lf 6778806307) (lf 3490121))) (node (node (node (lf 40134926016521) (lf 12080021511) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 6241755205) (lf 68726792233005)) (node (node (lf 7748434236364146507923) (lf 11274936360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 972865490711134344) (lf 15033172035) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642841239) (lf 139103322218715) (lf 3522845)) (node (lf 53328528777233) (lf 1614019) (lf 130307497681061) (lf 3359063))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 647239) (lf 131407411994799)) (node (node (lf 86321931657363) (lf 123156845821996) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 48933972287513) (lf 8255299647)) (node (node (lf 120407060603027) (lf 16644636744) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 8265136760400524181660) (lf 3391789)) (node (lf 8264866511433774596240) (lf 125908377215173) (lf 1071983720075411622) (lf 3539297))) (node (node (node (lf 1433759) (lf 13087473688) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 123709085524113) (lf 1007699)) (node (node (lf 1677910035) (lf 16644472884) (lf 1677910035) (lf 1677910035)) (lf 11879653521) (lf 6376104027) (lf 3326211)) (node (node (lf 121506572230805) (lf 15436775508) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860061) (lf 53332555735073) (lf 3440955)) (node (lf 29140078370853) (lf 99135754527527676485861384) (lf 1049465172316979368) (lf 3457393)))) (node (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (lf 1026915284316102818) (lf 1679555) (lf 68726792478821)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (lf 130303739125925) (lf 12544200348022960848916) (lf 1024123)) (node (node (lf 48930482233353) (lf 123157785346106) (lf 48930482233353) (lf 48930482233353)) (lf 4094074901) (lf 68725718605853) (lf 3522833)) (node (lf 10671579287) (lf 17248542881) (lf 15369789603) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 12483354682) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 14027432133) (lf 139104127590605)) (node (node (lf 29139004465171) (lf 125355600674856) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 1540282755513466902) (lf 1711436586065559612)) (node (node (lf 32437539397651) (lf 1884227) (lf 32437539397651) (lf 32437539397651)) (lf 104465887019174) (lf 139103053766813) (lf 3309863)) (node (lf 10805829789) (lf 1613893) (lf 1062977070778040516) (lf 3490135))) (node (node (node (lf 112160656195725) (lf 1884295) (lf 112160656195725) (lf 112160656195725)) (lf 8560081976655523119240) (lf 1695943) (lf 7449976913)) (node (node (lf 117108525670547) (lf 138550008840236) (lf 117108525670547) (lf 117108525670547)) (lf 3288719401) (lf 123709622493337) (lf 210014908956734)) (node (node (lf 981871590655615122) (lf 15033172047) (lf 981871590655615122) (lf 981871590655615122)) (lf 138001528610971) (lf 9298167940976408625308) (lf 3211569)) (node (lf 11208532131) (lf 1026937276964839618) (lf 57731139051561) (lf 3375461))) (node (node (node (lf 5435957261) (lf 116558433779736) (lf 5435957261) (lf 5435957261)) (lf 102816082649251) (lf 1728595) (lf 679987)) (node (node (lf 3691241495) (lf 13087719478) (lf 3691241495) (lf 3691241495)) (lf 3959857203) (lf 6107586587) (lf 3449251)) (node (node (lf 990879889489084564) (lf 15436873824) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723570745373) (lf 12986944728738332016672) (lf 3547567)) (node (lf 55528088969221) (lf 128107668906183) (lf 7449960547) (lf 3359091))))) (node (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 128107132035209) (lf 16846266603)) (node (node (lf 9731940489) (lf 138548666662936) (lf 9731940489) (lf 9731940489)) (lf 1053944579064430763) (lf 679955) (lf 1859795)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 12550840499) (lf 14832853147) (lf 3383707)) (node (node (lf 2214846487) (lf 138553766936676) (lf 2214846487) (lf 2214846487)) (lf 4228341791) (lf 8302034753247350751392) (lf 3227975))) (node (node (node (lf 1368199) (lf 10200743943) (lf 1368199) (lf 1368199)) (lf 10846892702916925472774) (lf 1794243) (lf 7315693613)) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (lf 130303739076749) (lf 121510330785941) (lf 1007707)) (node (node (lf 119307280507017) (lf 13422362691) (lf 119307280507017) (lf 119307280507017)) (lf 12148162708) (lf 53332555702301) (lf 3408153)) (node (lf 8191210140627843104918) (lf 140750240481440) (lf 59930162274341) (lf 3342673))) (node (node (node (lf 900812294115631238) (lf 13422878792) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670245) (lf 13758931085) (lf 1135037413930598572)) (node (node (lf 46730922074117) (lf 100067101294636) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 5973385289) (lf 139105067180253)) (node (node (lf 10404368998033204142098) (lf 16913031292) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691421737) (lf 123709890863261) (lf 3506473)) (node (lf 123705863938201) (lf 55530236715013) (lf 1062977070777794724) (lf 3318163))) (node (node (node (lf 9961593105864873607174) (lf 85772107743256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 6510223437) (lf 7047094321)) (node (node (lf 117110136348821) (lf 109963242962996) (lf 117110136348821) (lf 117110136348821)) (lf 11215841098488869093392) (lf 123709622395033) (lf 17249018081)) (node (node (lf 15944730714125) (lf 1884367) (lf 15944730714125) (lf 15944730714125)) (lf 1126002723126591642) (lf 6510338079) (lf 3522869)) (node (lf 12013854883) (lf 1646665) (lf 136904835915977) (lf 3539301)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 8560262142083443769480) (lf 16040943787)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (lf 24741897609229) (lf 981901281160872082) (lf 141303956185305)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 9224371956933029675162) (lf 3162383)) (node (lf 4228112411) (lf 12819325103) (lf 9445746396616225063072) (lf 3408201))) (node (node (node (lf 40134925950981) (lf 11274616839) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 1679437) (lf 68726792429645)) (node (node (lf 14161207443) (lf 11274838056) (lf 14161207443) (lf 14161207443)) (lf 1062946280693907596) (lf 990910679573217476) (lf 16980599003)) (node (node (lf 7969714099905612644488) (lf 1695939) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 68725718556701) (lf 3244315)) (node (lf 53328528793625) (lf 581699) (lf 13134568224772871192612) (lf 3473749))) (node (node (node (lf 24740957888517) (lf 14227767303) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402149) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 46732801187861) (lf 109962706092076) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 5973286937) (lf 140754468946140)) (node (node (lf 102815008792731) (lf 123158724870216) (lf 102815008792731) (lf 102815008792731)) (lf 171527438139416) (lf 139103053717661) (lf 3244331)) (node (lf 123705863905425) (lf 97926681079912863791333380) (lf 1071984270166999206) (lf 3473761))) (node (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 6510223377) (lf 1657385142991847472)) (node (node (lf 954862087519248530) (lf 123157382692916) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879686313) (lf 1008925627771322520) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 16913129596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 123160269275294) (lf 3211577)) (node (lf 55528088969251) (lf 99135754491495030974873608) (lf 136904835899561) (lf 3375473)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229469349) (lf 876623) (lf 7315742821)) (node (node (lf 7674638256168252833928) (lf 109961632350236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238059478307602444) (lf 12544200349672429731908) (lf 16712007896)) (node (node (lf 2214797333) (lf 12482895930) (lf 2214797333) (lf 2214797333)) (lf 1482805) (lf 53332555816989) (lf 3293455)) (node (lf 10805829787) (lf 105015911309487) (lf 13060772240729089523746) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 12080701492) (lf 40134926082057) (lf 40134926082057)) (lf 100617059360931) (lf 5167947789) (lf 139104127639781)) (node (node (lf 1220629) (lf 13892911144) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 990910679573102740) (lf 2072701)) (node (node (lf 972865490711117960) (lf 15033983072) (lf 972865490711117960) (lf 972865490711117960)) (lf 100617327796375) (lf 123709890977949) (lf 3178785)) (node (lf 53328528744465) (lf 1630403) (lf 130307766132901) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 15301640199) (lf 112710479126669) (lf 112710479126669)) (lf 128104984289417) (lf 778319) (lf 131407344877774)) (node (node (lf 99516071190675) (lf 125355869110316) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 53332287234073) (lf 7449862207)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 9298167940976811344028) (lf 3440941)) (node (lf 1335331) (lf 125908377247941) (lf 1908841) (lf 3228003))) (node (node (node (lf 1695919) (lf 109961363914776) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 1008921229322191048) (lf 1007667)) (node (node (lf 2080579607) (lf 138550545711156) (lf 2080579607) (lf 2080579607)) (lf 797232803100295312) (lf 6241869907) (lf 3350935)) (node (node (lf 121506840682645) (lf 16644735060) (lf 121506840682645) (lf 121506840682645)) (lf 33538661785629) (lf 12986944728738600517712) (lf 3522875)) (node (lf 24741763391493) (lf 119310502125765) (lf 1117020815994978472) (lf 3482023)))) (node (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (lf 1026919682362613922) (lf 1794253) (lf 59930565189677)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 130303739125901) (lf 12544200349672429617172) (lf 8389615723)) (node (node (lf 84628054144109948558278664) (lf 125356808634426) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3557072917) (lf 53332555767885) (lf 3358995)) (node (lf 12819095707) (lf 17248428193) (lf 15772475619) (lf 3440973))) (node (node (node (lf 110512261177481) (lf 1597447) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 14832771277) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 15436415016) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 1540279456575832086) (lf 14020088513050138345532)) (node (node (lf 50029725442067) (lf 1884355) (lf 50029725442067) (lf 50029725442067)) (lf 104465887019158) (lf 123709890928845) (lf 3326247)) (node (lf 10805829785) (lf 46734412161093) (lf 1062977070778040484) (lf 3539287))) (node (node (node (lf 112161729937549) (lf 2031623) (lf 112161729937549) (lf 112161729937549)) (lf 1044928033423917192) (lf 1827023) (lf 7449976881)) (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (lf 26941055115281) (lf 136903762026697) (lf 210014103650366)) (node (node (lf 981886983952621714) (lf 15034081376) (lf 981886983952621714) (lf 981886983952621714)) (lf 855786745484361882) (lf 1826911) (lf 3375413)) (node (lf 11476967587) (lf 1630279) (lf 7047028777) (lf 3391845))) (node (node (node (lf 2214731785) (lf 123155503644696) (lf 2214731785) (lf 2214731785)) (lf 129205167055019) (lf 696403) (lf 1666398938913718322)) (node (node (lf 84022336846697872777953286) (lf 109963377180726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 990879889489084556) (lf 16644833376) (lf 990879889489084556) (lf 990879889489084556)) (lf 11658617006051033448476) (lf 12986944727638820388896) (lf 3178821)) (node (lf 29140078338053) (lf 119310502125705) (lf 7449960491) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2375948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d0635185290d791e763ce8418949b153c258433b86820cfc1678a4c849b0cec1268328967f2cc455186bc967b1acc5644a6386de298a59dc3290d1612ca59cc7cd0afd2cde33b867b0d7e2cd63f185aa966711fc26383c3093629542d44b318a421262597c67509312cb6112834096571afc594caa309312c9e11d89fc964b1aec591c9ed0ce12c8611689fc963f17bc2e14b1d85e60bac03c4b1b8fc616a2535c1b30afd1f8e53587e295fb135c57e47298c461aea382c7050e511c4638880669633039419349a7934e0c8258bc0e7064d06860d0815e962b179c3484b1380b60ac2588c4eb0d291e8603387a1100e1c3a143c2c1050d2c3e11a833c961b1b8c3494b0b83ba27f24d7c685000e028c4d78341059e0cfa584c441087e1b4a583c0b709312c16051832696071a141924745900a1d12580c4470b892bfe0788381067d2bf6234857e8f331e6420c49ef93de2baa57dc64315cd2b8e35686810b9a2b8c2e84af98be62bde275869695eb0f0c2ec85b08dff02ac37f4af3819e2bc62918aea95df16b433c849a95d713445754aed878628ca575c3c3093d2ba6274869495cf1b8c3694ae5838a060a571c2d10cb12b862f285be95bf032424d4add80ae05fa56dc357052e0e0416b83a095b307143698ad7889a060a3b0c3d70b891bfe0ce815e8dfb1d843b186fd0dfe20443f18ad58d7e19cc2d54abb8b32179455d4ad3860a0d02568c5df08d20fca544c6a307062a2435d4acf8bae16c410081fb11b217a445343a780da0bcc1cc83a6959716ac33986ba86d31a341b4848915952b361b0835f0d6a2b2e0ce815c958714e456147b590361ed2564c30d071a0d8a563c4490c1210b2391c0a50a0e0572069c00101a61bac4038722958b0f5c2574ac3891212d2560c59907aa178c2e14abf820a01e24e8c9d10ee52af624484ae9577082c2df4ab98c1a1a3255bc093058e01e255ac8090dd92ace237867095630f942f583e2955f1a7435d4aad85fa0dbc19089b90d750b36301865905a60b341b04aab88fe12f2554c6a906a92a9e33b86dc954b23d40fd8984954720443d6c8050f592a561778a94872f09d41cb4aa185da0e841678260953f0f542de4a9d8b3a16fa3cbc79708310e5e1cb83609537137c34b4a99860a0c9a54bc6b10dd12a561038258952709dc1b346f78dee1e7252bc38f14ad2a462b286dc85d30ba403c49df90c2250c4ef832690331aa4383c5650e0e206436e4a8f8be6286a546c68709612a2e1ca83a095131b744f1880a950f14842bf4a85871a0cfa541c5f30d2d2a06118807894ff138c071813294fb273c1904a7b8bce22fa53cc5990b7929de106832a94eb18fc2df4a73846a097a538c2170649103e524840d081e0f4c23d4a6f8d3a18c435d4a6d891612ca531c6a30d7928de5318a36948f0a5c52386ba94d71fdc4094a6987aa170a533c20705d208ac12e4a6584560962531c40f081a0f4423d4a6183a213a409a4a5f801a29761da83b70819296e4d385ac94b30aa4155844d00b9295e1c8807894ab1f8c3fb87ae94a708c41c9834294a308b4187833a8e671ccc3e98814949f0b14526c19b00f1292e176823104c1292622d845d081d28662758a188e6b1c1439a4a4790261d663fb8758948b0bb403c4a438ce216c43f887df901e1f7a520c26304c207741104a3f84120c9251ec309064928ee184820d064928e624484b0946f103c206843d07b928d637e87cc94231a1c2ce8a11096528ce23f849a946317a44a94a2f86f614bc35f472d90121cb23aac80f0ea928a65148760945b130c34b4a2b8bd617cc4c44a29900a1d5a4f7c57f0f5727bc3d54a278616035c1934a258c7e1b32511c4e101b204ca3a6c8090e99288610a88c4943f084c46b4a1d860e0c9250dc4eb0d3124ce499800c89cf13ac273897e94331b8c34c4a178d0e12ba50ac85112b601e2509c4eb09c225da508c0d900191f8640287e09227244c41e800c941f085c1964a0d91ee1b8c47a4a0b8be2085c12f4a098bc21a42503c6d9140b278c3e44a0386160c9a500c3830db927fe03384190e2220243cb49fd867a0d040d1810a93f71a1c25185c293f3153c36749f78bc21a4a3e8c7d30fa127d634785b9096527ce271869693e315e4406c80d13df203c3e549ed93661fc24f5c9e30fdd27a618580df064d279e2f785be93cb175c34b49e3903620624f0c305067d277e18583090019277638387b50979276e2b2857893b3153c368476b900a1daa4ebc81f13ab20143dc49d38c2a1b323b3c7050ecd1ff633f86bd0ffa274640d880a939f1c0c3b249cd81b2122c25849cb8a5e1af2384c7fd0cfd00e603380390e1e201c38449c981ce0caa4e3c5110d71271602a82b28e33019c37b87189387015403c49c18a5215e24dfc1e5048526f60e081d300f126ee05b83269373267440847038e061ec24dbc47f093126d615982af03be0a224d9c80f101926c627186948ed3206c3b449af801a09040518340935b001c10e49ab82de05b4027813d027626a600080670dda202438846f180021bbe37886ee934f1d8c4d2c7f70fc5268e40787aa9343000420c86ef10061e624cfc42b0ab5267637e876093371a8c35d499984260c924cbc915123e246c1e18496932b077c1428429885200324c9c0f9099a12fa4c8c5170ac215e24c7c3d5095d) (ReplayFast.packedGroup 6 0x190c5e04bcd8d9e1b4c35686af0c862f2e00580090fe92f265be8578978f1b3c36986ad0d5e190c5e2c00b0012244a5e1c00b00121f5a416c03709ae2b42379c6cf0da61ab4357864303ef002c416402f819a013c1e2802f03ee1bca5e0c00b00121faa5dfc26713512ef62f3898a97770b843384bb9898a21fa5dbc6a90db92ed62f085991767170c2df844507b12ec61358aa8975f189c3384b938dc62ac61d283a9058a2ab61cc8a5d80d60bda51bc19d015604324dfc055055126be34184b0928f0e341d08b1d020a2eb24a1c2ef074124fe13b8b9f001524ee18a8b93001124de2cd868c92670c541898426925f24b45ce82af088e12d2496c449088a12d241fc6b5107e0d8a494c2eb05e6239247ec315091604040ac80b491cb295c03c814f06bd233636086bb0a3a14c434f87989087141c35a884311630c4c1b348958d0612ca43ac68b0969213644481fb113d210e35a8427107e0c541b3483f82b6109a416c0091005206e1c0880f8aca2d42404c3b50969103e2078a36900f000c4d748058d462ab2006c85500191fde43287f68feb20a43fa47eb90c21faa3f4c83b0fd11f6e41b87da9007214449947d990ba1f623ebc82d0fad1f4e42c87d28f8f20c43e347c590661f123e1c8470f851e9622e8ab0885b2134216477b90961e9200cc0190ef50ede01483b6875721041d5480185a629723ffc027137d0f9622e83e487c711741f147c1909a1f021f0c455075e0f82216c8430859002e005842c80130024216400d926e00323fbc94700191fd643a800c8fd7250c00647e991fa00323edc8e500191f6649f800c8faf225400647d3927600323e3c8b100191f16466800c8f8724a400647c1925e00323d2c92d00191dee41f800c884f109c00643b7876e00321d5c3ab00190ee61dc800c883b107400643b5876a00321ddc3bb00191bd63bd86f48ef31dec3bc47538ef61d4a39fc77b0e7d1cc63bd873088331f1c20c40678f8e019a000c7c700011e5e3e387a48f131f1c3c4471f90061c7a3b8c8030ee11cee401873a8f0f200c3c3477d90121e5a376c8090dd91c36404870c8e03201c380474b900e1d2a395c8070e5502863be80a0810b1df404247498efa1d223adc77d0eb519fe402867e802f201400b4791900a1e423cdc80f0f351bce40786f28e2f1f4c38b46f98fa61be23dec7d30f791e563e987948f3f1fdc3fa47938fee1e4a300c81b0c0113fe40d84fe8e27206c389467f900219fa3cdc7ff0cfd18063f486008e431fac30045978fb2165a38fc7d70b2d1c763ed859689ff1f0427f471b8f8a13fa38bc7c309fd10ee3cf843a88331e6c20c40a18e420282389c71f0141021638e80848e1f1c6c04240678e2e019a380c70f00cd1bee3898066802f1bec00b46f98e02005a379c6f9002d000637980008deb1bd40004a5d8c0619624d5c37113550fa626583e8946f297451b49af801226ba1d3c06b074d2de61798b78859b11841664a118776284201cc01b00712ad62648ab495b3154456c4bad861a0cfa5bbc1bb16ed17062f285c095630edc5584397861a0e5a53bc30914ed282e0208a0a8453007c11440ff803a03fa113c01f044d165e1d98596879f0eb41e743cd875a0f321f0c02107c111c6229847086cb116c1b24ab788c22ada1ecc3b507b1011e01180468087008c02140458046011223cc45b08f111ee22d847a88ef116c23b410b804a042a086c025021904260128108937f0b244df4241804e090211fc027047d090e0138242891f0ee424743db876a0f6a32bc4610cad196623086588ae3117c2b8456f88be15ba1f2c3b707c90f8e1db83e28093008c0244b4580462d12046c02301191c8e0ba872297572cbc35e4ab588fe03e425e47158e2a019a392c001156a1c92376c6ed00012ea601d8a948eef1df43bb477390361dca527c093149d2e9e33d85aa974b0bc403c470990361c225d1c0010b2e1bd43bd87da974309dc1b04b9f8d660d8213cc27903d51cbe06886ef828e0004377872e86b70d6c15446f788321bdc3a94b9d8892112c1574b9b96521af25adc91916b52e6637f8130972f010409b4b95861a2e4e359827b06c12e4643481fb11012e3e0f3868c971b0dec1b78890971705741b14b898ada15ac4ff4b878926125a1f4c57707d212ea39bc06703721c3c40387368b8f08542e34b8580da01ac1cc4b8388be116c2c647ed8d3a1af238ac7ed0e290d9621f847a86bf0d94342835e9703193c2e94b7f83f6235a5bec56512392dee02a817896f3074c1d443dd876a0f725bbc0d5020204c2249c679092616b22e0c2150b3217025bac46108ba174a540c33f067a04145404b73820604b25b8c39306792dbe0e281d10aad2db61c0864f0db52dae07884bc96d30e541c9807896cf08040fa88bc96cb009c01485d296c70bd45224b618076025a4cfc421133d2d7e23f84be96bb11a4338455d8b3217322abc55d083e155a5adc83d00f12d66103827705512d5e13b81ea96ab00fc1304b5385fa0dbc1904561890a158425d4b518d3a1b725a7c0550386060a375c8070dd600023c0c8030f012d362b285769697010413047b18f621f4c40a869d0d712d261f684bb0f6a1e3251ac5790f7328d43dc4ac78d060ee436786cd0a062b1a046c08d0252010a5a3c2ef07452d16046812900892d0e2a784f1096d)) (q (ReplayFast.packedGroup 6 0x2dc24d4c9589a62cc2649c48d06161a32648c23b0fb5323e40887ad093d323640887ad092d322e06d81829913228406d87d8938b0bcc4e24c878906126a642c593183506560c381950af1320e06d880299030c0c2ca879a93971a8c1ba89ca98ff1e642ca86f097271df46328b9313fd31f62d0823b0b9d31ee1928c7986160c244894c7786161fd263ac3830db531ce240849698e3194436d418d831a0d5a637c89d01b60032314c52b0c521ae2636c30515320c9410c82110f8a036c4454c6b86161fa2634c45308b219a2631c59518c5215e2cc85e30b7d18964b0893910ae27fa30bc59d0b8905ae56e816b0c4a1df22d3c6250c2e169c3ce86f5090602ec24d47a18f4211c20fbc95b03ed319e35686af17c931961c583890e21318e0f785aa98c3036c4894bcb90f61ab43578bca98bf06d42bf4c5d81b61fd262dc8d5043225ea622cc4505fe23ea62cc5130af1315e22984590cdd31563e8857c98a70ee41dd868c98a3119c28f8576886b126421a849a89eb12040a0851b09ea13fa627c63f0da113d624084f50931313624085130ac613fa2dac6a9032a16d20c5c18903161b72625c45908ae1b62622c3b107661c2261ec6a90ad216d261dc1ef0b2a124c3844c358d520e145c9c6530db505ae56e85b107921df2058c0b1118605ac4604713916e1c4a0b5c16b11561b8c5c98869069222a253dc8a7147629ec5f1c30b0f8d29ee53d832682d722b40b588a90dc62f8a56fc57309dd29ee06d87c682d722e40b588688e27002c00487c682d720c445b86e3186e229c0b5869509861a4c17e8a7b116611fc38980c9117a2d9c1e18adf06412ef645e871393ee22fa0b5c8b710620dac1d283a9186a229a058c71302d626344878925187a25e4622888701620b5c1d440b181621a543498c3b0d52130c2eb8305181a2ef44c084e512ae00dc1e1847f09361ea43d987af13c61d243c989a504920fd457a82250cba0cf4624c3810db52ef626185d7177a31225fdc4e517f531264ab8037078611a41fa878f13461f7c6154c45910e1b9c4c084d3060a2194620847f188a1ea460788a518020c9c0ee8c4781b61fda622c5650f6a278c5558bd101e2310e1c089e098830c1461fc341160a27f261ec887069a23da61dc98713ee262a5e7c5650db1143e2ef8b5c82d71c4c0b5850f110a2c2e1a688f495bb185c2c985aa900f194430b866a8b6b0e1c36e450f8a1e1b3c356896b0d5e2f0448683050da62f3c31e8327064a087456e800701d5143e486830512d622144bb86e5064e0c944bf81ed09a6143c46d82e10b6a1a0435686af0d862f0456e88a301d606cc29180070146201c10e8341044a2c2c61c8955006e11a4124857f0fa21d1a61cc3d30bc616f2585c5d70bbe16f41e9895495bb0c14430896b17be077419e834116d21bfc56e45b5860a0c9419386d1060a2c2c0758007015208742da868c96170c144308bdf01b62c2a287c6e5060a0c9c430896b14761fac051850f0d5a1abc361880706820cfc5e0823d07362da42b7c0591369143e1828327064a28ec3f580a5015225ac368863b0c860a8c5e083a10a1e0e542b74c2193d619aa5f4c6ad0c6e1b420b5c71302d621f44828be9069a23b25f4c6e30de630820b5c71302d62fa261bc3a9074a30d61ca8b1c82d70d340b54c33922a30c62f38920985330a44be4c2f87c61752616c5d512cd30ae26a8aee985311fc6074b7f83ea2dfa56fc7650e062b7a612c3df0c9e17323d3c6f50f4d307e3d789a50b592fa63718713183e30945f486930d2a1b3c1d483a50d5e0b1417b8395012a15c42c584ef184f179c4794c25983e2f8e5f18c20984729542d54c218d260c1436986cf18020c9c35686af0b6e192410e844d000e077407583410dfe05fa60fc8df17272f8c5c94c1d8c7a18dc5f2c8eb17c9306e0fc85aa98330cf41a081a30146042a60bc903001600243f44c159346303a609c2cf03ba0902608c7d10ff1303e26980c30a461262606c1ed1801302e1c08bd0981316642f085be98030c141924bd384320c925e6c5cd0ba226ee168865882d721c44dd86e317a622045c8847f05fa2f3443586950d260dac17084c302d6300443b4c07817e03444d0416b8c4e2bd41e187e70fca1d6c3b38703052e0c8424b804b02d602dc0c18866980b1b64601c9d70975290e170862708d2290a5ffc5130a3e1e724ddc86f10da1b8c34a8305180621fc272887708fe130c4dd888117a727dc44149bb87862ffc5e98af50fca1c0c4dd849a98071a4c34a857309de30062f3888297ff18543694bfd8b321e4c3cf86710cde185432785bd0b9a0ef41ef83ec97f7179c34b47138e260d2c4434bf98df61e1c1f04bf78f221fca577c5dd07862bba058c0b7018602c44524bf58bce173a389c71317dd2fce35786ce979f25ac5e74bf192d62f3c46d4bef869622125f0c5630ad227fa389c34b17c103ce24180f30e250b7e16f804d052d1bce4ad86f297db120c24c4beb8ed6207c5484be9941a2f9e4758ae70d9e18ec32186af17cb002c00487da97c71b4c367868507520a8c1924be1865e1b8c5c98bcd90f62f325efc0db0fd52f1e48c8bc697bb189c57a40b182fa0c9c0588bdb86121fda5ecc30b17af036c1934bd588ce27fa000c0010ea209c25e9c1ed06492f463548a90979f1b3c36986ad0d5e) (ReplayFast.packedGroup 6 0x35ae31185d91649358640686c081ff1b9c6aa85b3124a24746b084eb0d1e138c48a891b0a4211fc5be869d08d215dc3e487cb1346248468d85991849026e04d80fe9ad311fc48e852116fa1a7435e880b102220543da87ad1acf1f441f484969ac31a5c48e8d550b66249449085e70bc217a448a891f08d2188c6b08b7d1ac7358c6b2c6b9101a15da6b1c5110a521484448891b01c6071409b8183010e011a6b0c5b30d3a24923dcc7b9097535566b086e71aaa24726b0c4c318621a5a624cc49179e2472624c6e718920e8a4ebcbcf13ae13026afc5290fd93576187823b068934d658e83a28edb11a42be476b8eda1dac3de881f1a691eae3d5857898c331841934d5b87b216f26acc7010e16014a6abc5d90b32247a6aac4cb1229354e1de85bc9aa31fbc4f18bce9a9f147c1df8c511a9b1eac24b4d438d4a350a6a5c6530dbd352623f84ba9a8f1a9c5e74d45846a24826a1c6a713fd35063538a909a7f03841934d3d940a15f269dc59f0d1934e629c84b097ab11bc5ea4d378cf216ba69ac4bd0cea2a42603c5130a3e301a699c8ad1a632484697c5e90d25348e23485df0cdd3456313866a9a231abc29c86ce9a1f137c58a4d079a0e247a5e3cbc7119133ce4d18498978b300447045b3978a247441e86e3161a175c68a88711a46344468788c90c2a16cc48f89210bd2179c456891505c207e401b8469069623e433887fb0e9209241a6822511c227a418289fc8b67343c2d98cf29a47345458686e3178a30cc1f38d2189de1a5268acd15123e1b8c6834d159a5e22b468084eb122a138c48d84c3161a1b8c5e2891d08d234843d787ad134a1f3468a8d230c4e23245e3851116fa15da68ac1ed03f607e447088c9147634541964d219a02138c48d84eb122a0f0c2d2847f09861b8c5e2891d1a36126c2888523016e224456c8d210da534be5868d2d8bd22482695c42b0c91326626b846913df030c0d9852313dd29166948c9916d206f452283a29a530724693c2f50751347e05b80c91532238268cc5231a2f11fc24c84bb1a0b268c3db4bc58dc21a4c3708bc51a0a232468b891f1a32246c68f84e51a4e24842f488ad03f2348c3f286cf0e06144468d4d279a2e247c3708bc51a0a189c4644d1f8dc21a52682c919178e151429a8d1f0d992f1648c86af0d5a2f1437085450da6341448f8615178e23243428d1912362c3434a84e909ca21c448a83c3124217a445681f9069a2bd447087e5064e349638180b7195d347652a84969a33346437084db0a8234743674d2395ea30ca690cbc70d9e1ab43244d1f8c762f1268ec9190d061abc35684af088a2f1268cc6e11a31346e23f8491122a131c4cb4d1992321b3436986af0d5a15145e24d178dc2341268ac0d71225344e06f891299f7136c34a4cf39a1e16dc31b8cfb19e61b3a688cd0f178e18ec6794d0f8d9a1b4c3568cf299f7246435786ad19f61d845e24d0d86122c82679c9190a7233ca685c3810e0e1f22684cbfd1041341e4fb89209a0b246468286af0d5a33ec5e285450da5341636786cd0a6a33ea681c20912253406371869499ff1e4c3e74cfd841e10a267dc9190c6e18f45e24cf986522cec1858309076933de2cc85d0979324742618bc899eb1a2c2584cf38a962f12678c03707e933be27084b299db23e4351890e99d719fc4084b29818614bc59489ca99d30f0c2ee8aeb14aa16c261fc2c9187d2e861898ba099cf0c540a98362987f079414241ef83de230c2f4898a9857084c50e4a85842630023a3c305067907be0f789870bc2262a2d3c30d150907be2eb810f10ca25b44a288631316179c4ab84d5006e0f0c1a688f70b4e1d1c3f281ef0f5e1e4c1fa834b121e0c146068af50cca09241128c3e83df0f0c26a80c3093e126c615851b0cf207f40f745a781861c0c65741ef8b5207bc2d34ce594aa32ba671c52319bf06cc26989db0a46030c66f4ce1860a32ac4f0834103ba0e4c1204cdf8f9633764d18ca299b717cc277410983320422056c0ad02192afe5b4833d067e08f455f4c858c3e321266cc28103d5335e18783110769335607b80f5135128d62698a35156931e663c8bd293d71b644f5866899a72abc668c9ed0cd5333e3cf86709407244c6308a02999b0c141938c01041a320a665ccc90c6232364d288130d7530ee35d89ed0cd130963da89e30976309436c449389a2148435e88110fc21eb440583c30bba2bac65f8c8d092e18bc30e867d0906124c3ce8c3b03fa1bd2647c0c30a5e323c4e54cc98c62306a663c8150fa220443d6880b0f6a33162698110998717442e68cc185a208fa65fc3c30bba32f62d48679092d32ee1ab809f0bf70d541ab85fb028e1cc43ce4c8d8902146464686bc997318ac1708b24996f139434b4a07940e15da65ac4c90a421ae44058811102a1ed43d687d1022132ce193832d06160c2410c87c49963222c5ec87c4995f13245194cad89a6148464786b899570c141944c5788a6115462b8bf707e532a63c987ae994f0c2c652c3090fd5328e26489b69943134c23781b7150d06ae09d81ab02d9327e21586588223148423f8565166212f408885789937148435c88110f5a1f8464d4c9d8a4211a435c83f50f22204264dc30518020c9c0f680b70b5619e45984c9996d20e92613cc2711cd325e3d687e10b6216a40f68679065a))) (q (q (ReplayFast.packedGroup 6 0x2da403c8a03820a0d0a492c1031445247e09688e1816e0c8241ecb3514dd1cee30a85110da51c9e28b85630aed1bae375877f079919b609b8199026516ce39d86fa848707ec2d8408183920202088c00f124502060de807880ff020403f857c81ff19d435f400f801e03fc47c82430692238448f88ad022223241098c7a822303fc47c8243069223845018c7a801f16cc492869d0486247c456800f05ae0bbc69988c90dce18ac48e86bb1b12202c4088813102a1ed44f187ad0f3e1f4408840398ca219b2007cc6107020e8407f88f9048631841c08d7f0f9616cc492869d1a5a1aec40887ad07461b9c48e8d89103a1fc4393838907160cc41a488e1123e245c0d4883d1236340c6578ca1150e047c0078469007120f60d486e7123a36242d989250d3a20f45be8d311891318663c85b3124a1a7448f88ad05de34cc464862b0d7626cc40e86e70b6631844924c7981fe23e4121834911c216cc4928d1f18f22aba68fc0ff11f216cc49282430692238448f88ad101620444f187ad16a2347c6c08d57123936062b98b7c9aff16cc492869d136634b435d4d5789b6360448d4d2d81fe23e412183491afd280e48f88ad0b6624941be8379112223841048a02822320f4088891a922b0b3c1d14575836e15d4663866c907b20f448f88ad0dce24742d989250d3a2f3c490864f1a5a355448a83e308d217346ab86709a67247c6994d89899a090a6c3c623155d3606681847f048616cc4928ca3192a14bc48e88911ad31b9c0e583a89a07247c45680b7065a0c9c1858d029ac7202c5574d318cc215f268dc6e70d312e061f384690bbe0f8c5c089ea9a270b3c11f4ce58dba28142bc4c2198421b6a618c0bb018e1bb25fbc67117ee0fd248fc24301fe0d2c47c424384862454618887104862bdc48a424390e2247c12188ac99c328dc0be42438486346a507c5ef0d2d090e1f380ff0b66249426184e909c6247448d85211ad211fc6728ce1092e17bc1de8a0f11c20de45c688c9038a0bbc10a89431a8a170c16785990b3a090a672c4e3123616cc49284e9123a1484689869d0f521eb44f188110f9a1b6435c865d19c9283e271891b08fe16cc49284e9123a14842618ce1093202dc5074d1f8b6624945a88d2d0d321b9c5be4d1b9a5a1a5a689c4e916f9341e0e280e30261339648e85b3124a130c2718b7d123614842bb4ce18b66249427484e3123a346c48d4c6196fa2d42619c6bd0d7610e428a8798964f268c24b491f923e21c24cbc38103520e8248fc24507ce03fc41e83e312422c9c4cb891f178b1b9c34a491f923a248407f83e7048a20f41f18b27132e247c23485b3124a188c2658b7d0d3a358a4cbc91f0b66249426184e909c6247448d847f132d2c9e2f085991226174466184e303ba2eca489c5e10d2d1ee61e18b488c171ee42bb40ff81fe1a4c6198d3101fe1a4c1f38913123e17d46c08d0710e2182c4708a99180202dc0f68b2712360f0c6728af4964f182c4708305107a27a45938d12964719cc59949138c16238407f869313ee2f1410882190b72244c464860b11c20c145918c6111212c8e69888ad05c23604683887101fe182c47086930bae1a542d9892506fa361c05b8d1f19c2246c05784db096a2474288846916452f163058bc49b0f360407f86930bae1a542d989251b0e246c26d891d08d214a45914d879b02341c43885b3124a14bc3608d8590221eb46514d818c1635fe63c88e09a0f03fc34a84c30b6624944d884eb09d2246c48a891d08fe265c6834d7d85c22c8a698c0ff1a61346e2908d1a9aeb193c5e7460b81fe246441e860b1aea3602305c60b119235d66ba891b01fe1a5426d891d09be24543498d7d0b66249434e85d708d234b465c88ac8c1706a46ba891b01fe1a5426d891d1afa16cc4928919107a34d4448852909b6182a6bec0ff0b66249448c883d171a0de44648c371a6b07240de8b691a6935d607f8d751afa247c6c188ad1afe13a41a688709b0717bc3494d7f9afe24546ba84c3092216cc49284ef1b0635a2591cb230d81360e07f85b3124a246441e8b8d06f207146c0cc37119135fe6be891f01fe17b43494d7d9aea130c2d989250c4635f448a84eb09ca21c448e8c410a421ec26bec5b3124a35d426180ff08fe265c48e84e910e20d346994997878617641f386230b4a124429089970f5e1eb44d288111af716a46bcc6730d7135de61b83a303922da26bac0ff0d2935ce3f08811155d35c62518cd70d1935562f98a9a8c33186434f86ba998f194c32889fe967f11fc2908b3e988311fc0648b3093e327c435e4bc98d3a32d25b8c59f0cb1182e2d989250d3a2f2440686bc81ff03fc438883d198e3104470834d115a34b46aa86e7123a03fc43885b3124a2df4663883d188223841a688ad1ae220744d188230f7a1f44088891b0d2e137c1f1892119521744305868916e219626b8c5b3124a1a745a88bcf0702193c19e89210d1217a42e74d458bde085412d4cc781fe21c466388e1069a3512663c5b3124a1a74373891d01fe21c41828c79198e1ae4294852111222c5c48d4cc7998e246c490823b1ae127060d989c098f316cc492862b0c46232463c891e9ae3344c54c4d459a8a22b2654c5e90ba5327665483f48233188c1e185d9195a046464e4d6f8f2a0fd26b6c5ef05de085413189c50089) (ReplayFast.packedGroup 6 0x1a7436c4db18692243a6d7c8ff0692239a6d5c7e10f5a0f0c0618c489b4b11fc29780c3165532761e18469193a2baa6d1c48f0d193686188810a9643135c2348b209b2f1afc40887ad0fc232f26c7c37904020c826b0c5d907861eb43f08c49063e2bd268dc2090771305625984b108860f6a5b2c025004e0d02590c1b30a5235842bf4b0583da0ca2516c30f1641214624580a309690e6e516839b0d3a199633285f306922c146aa8b6510a217cc6f48bab961a26025b2cb0d12f12c161cd869d1bbd2146332839b0d3a1aa400786750be60c34264838d161a0cfc432896f01e206742b28aab182a22921cdc66510a22eac1cd8a2d069235546de85f3167a3772516c66510a22eac5168d5511d928b659e8a0d1a5e23ca1ffcb0517350e6e6db8bab0cca214451683ff09a60e6c6828db887370e6c5b24cdd86de0dcc4624b6585da0bd426985f3161a3414432896f1b42041c19e830f0fed2cf62698d0487ff17cc5868d5511da25e41b78b3d06221a5c1ff82ef11a618ac557880b13c62f3c3278b6512e92cf659e839b07fd2cf66aa833d046a25d2516c5f3145a003c6db8bab061a0e3419f8cb7067a08b411882351aaa19941af8b3d050a0bbc6dc8d0512e932de0558d8e97572eac2f98cb7024e25f25d5c66510a217cc65b8dba833b0c341c6833f067a08c41168bab05de0bd403c88e5033a2cf414246658be6199465b887e8ccb1994093888298ef188c290866b13db27b435c466590a221bc43685730cca1b8c4438d5518ee21f45dc87a9101611fc66e4d0d83520ea266ec69d0a42369263bc5730be63554586887d177236bc443485190a217cc63b8b0d110d31de4288c771bd221fa63bc8511b5611fc262865d0f5a2cc4607c0b717af0cb4193820918ed197626285210aca1a7440887cd103e1ae42bb865d179d21462f98bd7161a1a5c27284c30d2635546008a990426214409380eb014637344f08db1070233744be48519802082454c816110a234346828c6e97af17cc6078bd71bd2365c4838d051aaa24125ebcc0f0d3a1adc2f98de517ae287400783831bd2355468d8da3065a0c941848c829bd317cc65b4da3913625c40d98da297af17cc1048d550d26346c40186e706162f5c4b84db18986137c6d889709bcb303c2f984911a3632dc34e8d0508fe379444e8de797b228fc0064de59bb22ca41be800f1856235251fc309147d303e2f98ddf1aaa1a4c5418dc509ca37045868c0f17b70c2c5ed4c0f892215cc2b28c0f156a28744ea800f1bc7207c6f0c38317a1377e2f98ddd961a243a6edc62319a5333666688d29b5b030c2978dac9bb3030c2978b9a9baf1f4c06d889e9bab223c5ec83251ba708243f44dd18a221b3a682c56502252f5e104821317ad044e23f8113022e04546828b309a1b219406d8d0d0fed373e294886682271334290811290a3214406d8d0d1905044e2bc87c90f961ed44d18aab0226328a6e6c6e31315372e6c286bc975702041d043ff9aaa0ffc4ba4b058cfa2eaa1ffc5f30d2e08d413083ff0ba635345824db98be636e4371896f131608d4130803f16d20cf418783110fed2eae5d583209b93134c2b28c411a0b34145554dc787420b540404dc58dc625e25ebc80317ae36c26e1c4b1095e037c1da4dc18dc626026dfc2cb050936f6482834911d936ee4778349120d36e6011802704c136de2f986929b6b1f243da8aaa9b671ea43da8565156936c644d88d30d3a15940d9852906fa27c26d7c69d1b4d36b634e8b2a982b30543db4c0f92f22604487847f0aca0d2455a88f70f6e08244d187f7181e2f5c4524dab9aaa21f26d4cc650e2215a436e4da78aca1ed44f18aab06622a426d2cb31063a1af2332cd2f1105197e34e85650cca2f3c330865f1ac9199640e882313661f4435c86650aed337634e85650a422a44672881d022e33726d1c97112f2226c2b2852919c92f265e4862b118d2fae07c838317d636626d0c02712de23dc1a4890f045a08c43fb81078622041a6cfc8ed11de23c43118cb4820f2da408380789b3b242c1a488f29b3726cc5374bc9920e243c5e489049b330bfc1c183329a37130c68d8bb997721324266897097732ee443e4107820e0cfa6cbc4c310de346c26689069b2b17cc6c9c04104c5364601f82629b1f067408543fd8b9e0ff42ea4d8d81c6138425b4d8b861e08ec1a04d89808e04d25d3cba706412eae3b2899d0e0620445d54d818a5e328a698c30f076d2e9612d808f04bd049e11a85e9024e2e9419e8689061e34c25e1c0cf018221f25d2c5e90d2e2d94697823505a62dc42e8802917860e6c1304b65846a17a465485cf16ca0f8c34484eb13f9049e09385e90d2e08d45ba8003000e0c441a0833d0346360465485cf1786166412f826104420b145d24d81846a35326bfc69d1aaf14a44f84d4d86220cf41698341015e2dc455ccab90cb134ce2cc820b1a630edc2e84b05804608d42f485d10d021a242d08c52824f2c1411a8305068200942f4869713fa2bdc09383e314e61744104868118a52f0e1ff83e2960b0c1411a8b050681226644c8bc295c71b4c368868f15c534b66a685769a3f17a434b4d0392d618dc31e8bc098ff0b2c16781ea960311345804c7b842228f263cc37106ad318659786b89893126c33c85a896fb11a42bb4b358b2631fa511c2f505da)) (q (ReplayFast.packedGroup 6 0x217451687d8999f043c1f38a4b161a135c0018099127a25944b3898b0aca041c34e82f513e22284040819d001e0bf41b783a107022d44412881d10461ddc4d987d106ae298c557876d09f214940d785fa93e306cc294837b13e127f62f482350ba2174c3448d4d0e0f2d944fe465b848e044c1f38039021e175c2ec865b117a260c42c823507c61c1a32dc0390bae1a5c089824707ce15cc087865b10622e9445f4bf78b3217345e684210c06356a5d2c59909de0f8c2e68bcd0c1a180c6b885bc8cb7044c2eb83e70072196c11a85990ba22e0601483e28cb7044c1f3810f0072175c34b857309ae2144277846910ba259c5868a2d0aca262c32d85110a5222840ce800f0fb20dbc06e8a4b170207b410a88d90c562014557811718aa2052525c06d008a292a5c0c081020e0bd413180870305196e34e8d650cb6281a4e3cba5008a097a428c247022600e408788a9106e0f9c1f188f30bd208d4383c5d30ba2353434489fc848f044c26b8037069a177c4e38b0d11ee1a74123885105c2231441b846907ce0f8c47987070b32208c5e687950c72354c1fa4851848e0d344e38b0d11ee1a7441b81130bbe11a426b83e707c61c1c68488f28e0f2f3c479864f0ab9091e01c89c7069a2c3447b869d106e20d447188e90226177c01b846909ae0f9c47881190c4623b46a885110a4a14541f1856511e627ac5c0864f047617342c88689048e1c1c5fb8381077a0cfc42887da848f177c26b82e5048e331c2d581af0fca27be3e8876c938f0d3447588370226135c01c89ef138e341447886231aa214a4667888d05ae0b846bb88c49a0b0d3468249c7869a27bc089868f007223cc48988f10c460464476869d106e177c23483e70aca0f8c4f5864f138e1a1c24585d504760ee24e3c34d13de044c26b868f007223cc48988f10c463544294888d0a2204644768837021e271c25886890b9203744fe4d518d3a11a4648c5651ac9271e34e81130bbe0d3401b846909ae00e448988f10232188c4768c9117ee19c41de87f1095e26cc4e34c918c46177c23483e70d3a20dc1f185650cbe27ac28885290c9e12c444685d501ba3242682c5e111e5333e1a680390226333c007838d0bbe11a426b88f10c4619c43fc83a50fa206a42b2876c999f1a7447588370bbe11a447989f711e2188c3838d6b070233741ba83a51a6a22324f7c34d0226177c12284690072283447b88f313ee23c466786850d361ab463386b11a0a354419e823d13de190c1d183a501260bda4f7c4d7146222344f788ed1adb152c5734d5191d620dc1c08393072a2da438386150c4e231458e856e9a0b23ac41b82d705c20f14462839316d2190c2b74ccf869a283401c811311ee23cc4fb88f111d620dc2ef803708d2135c4e98ccf07020e3400786a90e0e0b844628c370d9e1b3469a84490c7622345f289ef0a7223b2383c4690ce21c1c3f74ccf93ee23c44e985df08d20f145fb8ccf078623b2667c3c50d2a1594667830f06221f6a667c33d067e1724078868d08fa128425e86cb0f7618546674c27861a2b245f5ccb7067d28c62a886d2878b0b5c1d14113878a26a40898a310986137c4768d05141a309c3494a31878a26a40898a21984e1a5a089c34d117e179c34b8b0d0986137c2b288c3022622e24d4c8b3069a239a1e2c039021e0e6c47383c50aeb255c5188b0c89ef1b8c52243c5821e0e6c34e8847021e13342b283e3078a13dc5e7864f12a608d465444f7908e252c40e882313661f4455789c106de225c0ce800e878b1854311862b12a2233c2f782ef042a098c0228087056500e60878deb077e0e6c01c8dae877f23d41a4890c80730f9c6f5810f1bde2c346f2869d0aea237c41b8d9d007236f41f183bf11e2188c34e8837077e23c42ec8565106a238c474846909ae27ac32786510ca6173465485910d0e07a41e285a9077a35941dd85110a5212d406e888c878b03e42b2869d0fba1f943da89e30fa212f454885770afa13dc1c58525036e27fa1dfc5990ba22f342e68225045e10a43068beb09161a3418a800e807320d447188e90d3a11a426b81190a4223c42cc8a210d72202c4088813102a278c3d6879f0fa215dc2bf8ca10ac615a408b849f09320ef41e283bf0cf2120c2e18b93198e085401c86010db6231415a826d1351288630a862b144230222bacd9d0aea37ac0878def161a37941a48d6d0d3a1ae423484d7102a1f445a64575869223ec41c89011076043c6f78b0d1bca1a7423484d707ce37ac292851507c615942ba880b102a278c3e88bcf0afa06bc0db8cc68aeb15941a4869d09ae15d43b687c90f96278c3ef8bcf0c9e17342c885991212176431185ab06362aba2bac5650a52223c28a852511f620e4480869d035e06dc2ba8cc71aa115d62ba8d6d8c4637c44844575920223ec2928839036e14540d78cc703521a7423483e7021e27ac55785750bb20de416b8909118e0e842cc8d6d100217326f8c6150c56302410a88c69bdf37ac2f48d9c9bdb0e8c1d282ed010137ae6f588df069622a26f5c349069a22aa08cc4d70d3a04626f4c8bd11e20d1c4844de59b6223da6efc6230d7136ae291857e9a7b34f45484b398366135c2918dab1671377606f84ee9b37366c40e4a2d800e28b2235c46b0af937361e083c7134136e61a081a3067936c66d888869b6f) (ReplayFast.packedGroup 6 0x14499893f06be153402d814f095e111458e82ae9be3176c2ef895091cb188c2d8423987a2153425741e583ba079411c89bf11c937562758b809b3b1b3422486ce830305f40c0808900bd2a4e18383269267055c35a8933152535c605d8bec98070b9416e8a489793113436843fd87fa24140738c6b064d0ff641d890317b237c4635832701c21fa46b8886f03be078c1fe8c031792241c6ea86b30d6a367460b8df706be05fc02b8a569bef0d746fb83a49bab0d9c0ab84911b452f262488bc906ce055c6d14bc98ae612443588bc8980702040b8838f06bd0ff60b08bd918d60c9c3f48c7b121237544558df11ae2231c0ee81e301c221bc41d890311f237e46fd81bd0396020448384d30d5237cc47f8c0307462adc1fe890a9bfb1fcc33543fd87fa1a544864c0387020b4c48585d507be11fc2b28c03152137ee0b08bd91be231ac1938dd5115603844378d71118e1fa463d8909156237e647c85db0c4e02dc6fc84d3121a1b8c4878ced06e614846658679165537e64838df78dce24326fac2f7074137ce1e18a429be30c9418487e89bdf15946724de5850222c26e6c521093d36fe31881f9148d31ae1848c6a857f1b7415f86d884ff0e3c13f83609b5f13a434c4da78c620f0c6cb4c61934626cc6304d9d8a6e151c60b4d9186f2064a458c6b3116135de2a6853b182d35c606d820d0fd1354e35a815706c52e7e3048b9e9aa314f43674d4f86120c9a5cdc52f08fe131c5cd4d3d8dce33ea699c20d0fed2d5e18985a1040e2d5a66cc6870b79327601d812c948707e4521464d89a23272079c0bb01e5044e001811287d3168c66c41938a421a7435e880b13c62f3c26287b508fe159425d88110f5a125c40a87d107d22a4415f8aab0326116400e85790aee020c5fc46478c8e10843264bc99792243a5c9cc4b1725290e2ef8a429a430eb46e64c9d8bb2327266ac4c51b4d331e22c8cc697ab114c5ea4be189a2353a5c4c01d19a91aae22b8b8889eb1aac27a4a4988ae2f82207ca49081d041e0018106967f131459f46eb875a1baa684c245016124fe189893e86772d9419d4d058bca34ca516c00514592d061ba8b409883134c62040f3860203ca089c6b5022533661898cd8989b1a9c6264c398b3230e2667cb0b1181320e0738c8298bb038462e4bc192d62f0247ec0d911f91e9601487a487cb00a41f24c5583ca0902605c58d0a0314042b84b4d8e121f725a1c7dd0b592a5e13d83668087024402149f187aa12ca428c63b0d9920fe035803b08f3043409a43e3887a11e20adc63b0da5045e1c7836703be0a12089c15b062a001c215883f1b7e0d9a01cc1130de600e458588c1022e26142b2885107c5275e0648cae87c721841f18989124708d408a411b85ea364208bc56513e2045c26b85d910461e5423487d10eda046c1fa83c312ee0ef40d988a307ce25ac4308573021e29143748b4301ba28b43f54117969a27c42b9810f022e236c4eb89231816043c2b989d71246262411a833d0d122a5a617c0c9174b0f0c24d4a978d5226241f388610db2193c61749d785de0e341d18a9713ad045e4f88989046a045c4918b6b871a0c3419e41178c4e08042ec846909ae15cc354836b16d61db408b83810db92dae1b582fd0c4e08042ec83e7021e1f543e587cd0ece1f7c4d98d61064216c45378977016e03041de898d1686228a08bc2fd0352045c19087630f3e0e8416b8670969b043c4308989046a28b41a089fd86221faa4f8c9550aca2146428898893af32dc564485192d6218411a85eb099a21445b4803f05ea0982428c343067a03c4344830d0ba2173c49183df0c9e1aa44eb46f3822623d2173c5f10b79091e06e87da822b179467b4113807215cc087811307ce091c42882e71062045445f85e1174a244a1e2c38d074906de35681198c6e1b3208ac8bd117e046408a8511035e230c37185390a961a5438984a10d5a167c346830f06221f1a0d7c46909ae1a743118c90822b11a426b81af022a2d320d7c8bd0bb211a426b87c90f961f3c3da89e30fbe26cc3cf8565035e230c3118aaf06360dbc2d5800f0cf22dac2d341af821e1b8c613800f17a20e040d783c50ce106be30a8ae6822b22f408c88bf0bb222dc457882f106222d423484d707ce27c43c889d507c61bcc2b288210afa1e7c0d7811b036e04544fe83f5097a230c1de83c108fa12142578cc715c6185433449fd8d3a188c2928515198e27aa4f8c46909ae207c379c8af105e22d408785650afa06a40d781b70de6230c3718c27001e302c1d246f38a4a14546638db68233043c1f385731172046446186e31a41196e37988d285cf044c1f38039021e0b9c5c089fc85cf196c4288247022600e423484d7021e333c2f7893d10ba216c4b289671306159468282e711b208044f8898b09ee309c450800f036603041bb82fd0afa0c843b387d493e311a426b869d1aca0de453789eb0a4a14546b5881505c61f44663875d835e1db2173c56512ce259442e893d08d2135c1458d0913161a746b289f113d6149428a88a10ca2194c3be819d0eba003c1b78d6b155e0b9c40a81b718a934262b2896710ba043c27b86e3184e22845a3800f03660e043548d3c9a0b259c42e86150c46189c4c588d90dc62d1c61b8ae70d9a0e040d485110d363392613c38d0d62309a667cccf021e)))) (q (q (q (ReplayFast.packedGroup 6 0x189c0d9867118221db26fcc9670aba258c23485650d2a130c1828423084a106c4d8895b08fe0f0c69685231a7e22626eecc01153228d45138ddc93cf108c212841b069a21ec4f389b112be256c5888565098a11fc4a585df08d2259c2ae8963078634b428885230a4222644b781c515ce0ea430a82d70ce235843f94df7847e17526e3c94b1ad2286a6cfc2d71a1935a62f389668abb17842ae49e789d2279a694c10306812e861838d3e973b27a451f87c09707084c1964ad181ce2a6251ac20d0f81265e2b28a91132e15e24f3c1d11705270e22e807708c217345ba85a1047d24fe2b28a348abb1174230855c92670d0405187c08e4b167439249298416081c32448b19a52295c6f647258416279a32fca9b17010ba657a85d90fc21fcc2348668808b011439282e90842195c32f480186ba22fa32fc38d0cbd1c960028277138624a45ac82a9041a380a32fc2771386001449482a903ba371a1f7c52109a63182174c9c304ee0014499800b1162053c17483ef008a22fa1f7c9c304ee00141f7820d12520aa21f7c005126624fc022838d1bed0d764c181fb11e507f62ed81fd07962392158c763133a26944088aca83cb08ec19e4045808a270c13b80051266001c49482a9041a197c0f2838d128e24fc0768b9d0305079613b8005095224a40f282b104ee270c0028929055208343268277000a24a46b481e4856335a446041e58e4a1a7432f8005008a001c13b89c312520aa410689330e4a1adc5d0818301da251c05b817f062612a415881ed055e18540f285a115a211041d486e907420e0452b88010b9e0d7404b8bf50bae0fbc346847d1bf2367c6fd4df992e623b44828add0b260bec5a64d9f8a421ae440887ad0fc22cc456e84d112a12b4632f8005008a001c13b89c312520aa410689330e4a1adc5d0818301da251c25481ed055e18540f285a10562002c49f85f90c060e0452b83ef012e11dc5fa86619182193670388f487df02dc015803d0b9e17542eb83df1b3e0fbc45e88b9117622cc290864c87df198470483ee8cc337e447743ef903a1e3c70786611c1a2b441f784d1075a213c4b983c118061b72707c7f10ce211a4706c8e71c170d1c47f42bd857a0adc1244d9f9bf6367c704c9b30d7214844b988ed11721f7c1a388e5120a0f0c47f4dfb9bf623ba6cfc81d0db52e865ce85528cbf00144998277125212a44e182a9041a0ac402282af0c2a0794189872503960714040838f05aa2e841af864f0d3632dc1a28bb91b3e37ec704865f12e632d44404e09917232d4434465f869a21f42ed85210cbe31da6fdc8bb1bf30d1c4834d9f9b3e21b2392c005126609dc4e187251c0237e45ac82a91186077410688f716d62d5e1a3890e8e4b270c13b800512520aba163c2c70cb10bc60038da284730324442409b81a202fc392809a808b0c4c6fd823909522d5c178804511ea0e34703c34712192d5e18980451bf623d40028277125201145d08005126609dc341893f047212a4178892f01c6299e1a6888493870014499805b14ce24fa254c22f16ad0bc602288c085d300145ac82f105d10b364c28623131908e64c48045808a137c34a8045000a0c4c13b84df04721a0c1b0868714ce270c0ee8367033e12a41578e07073a0b32703c5e71002173a166c0451aaa22fc02284df000a0c4c6fd82390d0609dc1b08d55059a0e3452b8deb007a21b41fdc34710dd0b3602284df04720c4c13b868306c2299c166800506ce067c25482af138607743438d55126637ec6ff84410016180c1fd85d5071a380e6fb88be87f70fec2e783e48953137c52782c5095137fe208840b0bce0f924e1c04509be08e4343831304ee1a0c1b08a6706ce067c00282a918fe293c254c079011e025454d85e707ca102c166c4a9094a060a022c2770626001402284db13861a1c341836106ce299c0cf82cd040e2d641788c7f00f10b36002893304ee0c4c02284db13861a0c1b08a6705621a1c2a182cd1bfd0ac6107804905610b36189827706c20d9c0cf80050ae20b3452782c50b0e025403c42cd84ee0c4c15782a903ba0b326ffc4db1c0901161898277000a24cc02280e309c6270c343868306c20d9c5338dff1c060abc154804903ba138c1668e058bea1a5a701c19f149e0b1403c808f026d37fe5338277000a24a45ac4045800a24cc022893f174209dc1af8683029e37fa3b0c20f0c821d826ffcb1d125e05c41d04045808a37e6002827712511bce379886c937f37c42ec88bc809318e46fc404594ce09dc0028933008a26fc02482af055216dc0ee81e30bea380c0058a57088201b40408096859b0b346ff4e038c0637fe5c085d494cf001402a8a56937f09dc00289330626081c5ac89bf00b6002c2d188b118fe380a022c277000a24cc6ff820716b226fc02d80450016299c4588e03833e01e2700c6430c76002a6ffc693009209dc002839d14ae015404b82af088211da6fdc20d139137e6320800a9bef242c1a388f2847300144998313138608e400585a30d661a32589c8bf0bb6260a4e1c277000a24cc1898df71626083c2ce8c7f1bf20f5c005863911620ac40cf89c29bf3167410784af0b8a153431c800a962737dc13b80051266305458984af0a9a05d4458800a962709dc189800507b61114221844716260abc0f18a4f02fe0d743464df784ee) (ReplayFast.packedGroup 6 0x11fc40e882313461ef46b34e3381aa1fda718c0d510052fde2f08bf6997708243f5418d831a32ea717ca3f0fd534ee3568d3a9c0716847014e2d910237cc4354b75800e2dd2629c0df18a538ae015812c9c53152c0c34e1380ae060a0c3c00b1c25007e00f81869c4f1b944e14e25846a045461783409c4708d41a14a23846a288a316c62d00a20a5a710c2351446098270fc1cd037e049403c823d068538760e681bf00f1386e3218bca9c3334c44514e1784161faa53ac21514e9385632086391781384e00487f49c23002400587d29c1f14ec5fd4b1d91122c744534e0d8bc233da704c0d50fd5380e11d85d09c0324dc5fd4df9898a132c4a64ded807a37b26fbc03d00f137b60e1813699a3334435d47a58baa1e942e74dc781ba1faa6b4c63b178134d64bc836f123534c629e8551178106760ce802716d533e631b85c498bf1a2411a8c2f0ba130de2cc8c370d1930fe2a58c2c986f08d46178114846308c403c4c2f862234c2616c009001600325fdc3d7176f10b45cec00900160ed25bfc00900161f625bac23b0e0d27f618789fc916f148445b4b69804a009c1a14b6393ea270a59cc9710a92226a596c6cf0c7614f40fb4b1d8a7a18ec3894ac7877a2b1a574c1dd047d2b8e26a8c2e958f144425b4abf96ce2dfc45348b18c2a18ac604821511a901be03788b0808b01bc0224a8180de2d8a52bc06f1c0101260378048944701bc5114a4f80de37b227bc06f09ed0676037819c820f01bc0834a4580de2b8a51ac06f148927d60378d34810301bc04049ef80de2afa4e1c06f186d00260378008927701bc49d49bd80de2c72005c06f0015251e037894692df01bc5b4496b80de293a4b3c06f15010cee037833a92c701bc563495f80de26f24adc06f14ad01e60378078929705e40c1850702bd24ae29c854b178124664d285a892072dac08848eb8b322fa45e648b79546325243dc4d309aa253a424c5e90bc222f23e0c8bf141e260a3c5c5e90bce22ca3b5c39d067d16ce0d489ee8abb1ab43578bc088c3176c2d5406f80de25aa22ec30514e1116e2f489f280ef15943b5406f80ee25bc371806f1a5e259a228c6e30d9910962378c5e88471bd43c5441b838a250a03bc07712d50e2e23f8dfa80ef259c03785e91a5e1b9c4af841b12061a7434b855d12c6188c03b86b90a42256c2718b9d10f60d24475407780de17a4230845d0b9a34bc373895f0aca106c481869d0d2e130c34486810b2232a4117892b109201dc212880b102a278c3e88b51179e0afc1c0838b0706194448c842306c223ac14282fb05de1c241d0848503522f542be442380de10946158c3f06c101be03788b6883701bc45b82350bd22dd2037c06f12d5090631586ba822f045c1b14229838a0e820c3c5b3045101be12088eb00de0d1c481406f848223ac037834d10f501be037841b09861a3c27584e309d2252c4ad895f08fe090447584690bbe24ac424845d08a211842b2896717c215742e689630b221a040fd83c30b5a34b43ee87e50a22144c21187b50f2a1f4417484bd07ea15f43298651030e01fc4ff44238c2a188c368896e883701bc20d86e312dd106e12088eb08360dbc08885a716d6040c4b3823b0f81106e12088eb083601bc373895f0326256c683869701e2116c4b181fb0bae15943118aaf12ce202c40885e70f6a1f844a585ab099619e425e441b848223ac0378423084a106c44c89c312de0dec373895f0ab214a434e87ed102e20443b387e1069a21ec4b3855d12c607ec4fa81930bb6239405b895b077a138c25b49f58c462cfc4ad84e30d2e175c4f3cb370641270e371806e9267039427189f319f227d4468c2110973122c1dc445b8aba259a120c4b908b6240c122830500ee300454c88d10aba31ec120893291a31174230821d03ba078c61644b988b6240c54c8c01060a01bc371896f0d3a1b9c4af8bd3146a258c51380df0bb6188c4ad8bb91935116e03786e712be1b8c4b7824508ba01dc230832f12ce15744e185e712c637c44a5862308b6234425c8689061237da25cc4690846109420d8325064e28d451380df01b621ec4ad8b391131116e122832f12ce270c2f3894b0aba258c22d806f0dce257c371896f0846109420d837d06e637cc44c811112b6124e1838b1688b70cbc122845d00ee1184249868908b5124e197806f0dc625bc34e86e712be0914495884908a2259c2ae89c30bce258c6f8894b08d2124c65c895b11a20c944f48a3488bf038454c445b861208fc61643f183ba1c1a037c9e711d635a44af8ae910f60d2c4818d3d12b611fc5fd894b099e00dc2ef89670aba258c1e1806f03520fc2037c95b060a091403b806f08b6117c2c583a90a220b5c17b8497180228d43d98a9903da028c3a48b2d04910fc669e895b0786133c21184250836072c44c80c3195e1ea43d987af13c61c143c9811f07e203c425c89e10b4e0e045db891895d335a4574895e97f735a44af8bfb12cd35a66b48903069621ec6e38df91362256a6fcc9e71bf223aa6fdc3c30c46125c551caa30d7137e623f84690996108c212841b0aca259c2ae89631be60f0c4688d2d0a46289c44c8a351bbb03841964d698d2637746b4894a9bbb15944f388eb0d26175c34a89670aba258c6fc846907ce130c2b98423084a106c43d84ef1bba2b44468889905c2)) (q (ReplayFast.packedGroup 6 0x7740f0833c965b3a7459686cc99b3128c66c4e0f8966383c25846398c723a7a7a2c62312e535a63218d689e87188c5904f41936a015403c4f3f9af216aa79ec6b90ce611825afcb350f3203d43c383e116bd36060618d809e7723d4775c8c11dd6228a79cc34d11753cde1008af49d4f147c75348f985f60bf447c42f183d20bc279ac481093105b6291816c9c2b385446d42ad8c06183c1564e5b9cb6241a625cde711751c5e35085190e2d2ec6625869d12d90c0e1818bb09e671abc0044f1f8d663c7a798c44707b13cbe02287d898e714646394f2d80061fd2795c1dd1831276e26689da9e532a743f54dad899211fc6d64f27895e2ede1e88bb69e4b0f542068043081127764ee87c89e471aa409d8569154e31e2790c5e90d213c7e30483669df31a0c35686af1df13aa6754888e8c6b037c3f546218c6a18843ce4f1d93d238ba78dc34911e93c66100883c86b70d6c0bc4f17842e287278ac0df00193c4e26784cd129d3c4635a868c9e1f1ad45fd4f079e0e12c2786c48b182934ce69988dc9e1728fc4f487f69e1315f467f83f29e0f12bc06e83b49e0b0cb41928309190520f6318883c9e07028c54c4f019dce0f6c22282ac9dff03643f54a1187aa17c45088a689dfb1fac0f289889df71a0c35986b51df32fec2574ef793c60afa77acee702f53bce06e87f49de3295c3684a978a9a14ec54b4eef80823052622c0df0fe9244648886a918893bb627e832c9dd72f647174ec1917e28fc6444e4b8166392a742c1dd0681312631184d51bf614ac624471789021c5a741c8c11d0a221253ac5e514e900c62298030936f13144db4d49898a352273ace831ce916b62ee85ac9acf132c6b34031803600c26bfc37b1afd2cd61d98b349a33131468c4e5b860a3b0272ac3151cb52dd61878b74963b112458e4bf98b323952010c02117f1079618781e4993b073464e47618b3a1d82766c0e11d9930fe2a08c3e9dd31ac422849bf87ce26fa6d7c6e71b5d3b9e22383da98d70c146354a758b3229d2772c03b04b13b8e295862f0d713b861a488fe989313541e185d9189216a405d80c716693b7e05b8aed898e2bb276dc6b11db539864678a571cc13b762a286430da5305e3218c169db7398c50e4ed98da6190c6334ed788fe115422c84571809311e62388a483b307641134ed5875a0ecc2d447a18d562d42018c031006e1e8254bca970d66002271bc0cf1c6d32362ec8c8c9da70f742054ed1807604da704ce0911453b3e2638d609d9b03543ed4ecb89d2244a764c20d0fd53b1e4d28bdc991b0f0c3118c8d11c93b1650e8a271cad37761098ddc971710ac3598b8a9cb31f6c11d88f289fb32ec4604483842e39620a5c4fd0906052a761cec3042608243e24ec3914e08343e34dcb8186372a54ec2111539377e4d98dde9d8330044f08a99067a028c0ee800c9d7f28143b64bdf97be228a747ce8f093d3af613282909d6f154475b4ebb947e0cb4193821306161f125e3c6cf0d622f1a49cc3b3075a16bc49c4aeb8bba2baa362c6c51a113ae610487f497af2f5c51f8c5c9d6f18f43684eb5862e00e2759c6b10d9d3ac645c8d2f12e93abe24187089d5b230c697898a9d5722ec697897c9d53049c4504ea78792127a2bfc51f08ce15fa752c5e9046a096a751c6db0ad2331a750c5510a7a061a74fc59b0b7d3a762a88e9b8c861b4274cc56500fd23461ea8b3b11a212ca740c5e90b423a0212ec207045e097274bc30b01ae0ca274aca3f144e003267cc59b19f134e62448d389cab17942e144b981ca12e472a848b0652085c60a4e9388b62282748c5111cf934de3f087ad1a6e125a747c0b706593a363d687cd1cf93a2e2ec85a89d1328fc743ca2710053a1647a8a3f1c7a0cb4193830b1975321e05f8c869d07116422b86de9d0308bc2e841338cda04340994e7f8c46176c35c87e3048539f62b284cb16f939ee29c8e7186c239c41b340d38022034a73cc4450c9139de2f0859919822f3431b8c089ceb331c6a186da97db02fc5f64e739366357a738c19f02b916b626885ac9cdf179c57b4e6d9702397a54bc31502a62a5c0044e6b95260442734c2110fb130fe29c8c3e9ccf0c1c5e94e6584221fa272fc5e11cbd108e21183e09a3b1b3436786150a2234741214cc18ba217340ee8cc09cc716dc3664e618c7600243e149198f5e19cc48c4e5f8b32330c2e881dd1769397646b83c3119d396e0a98ce70d0602d272cc2110f8d395e10887ea8973010401180e50652082410b84b9182939560728133065200941048d1b076a12ca729c4c512ed29ce11a85e51a0a29ca728c04107aa17c42064a4d81c62932727c59b0c2539365be81690ed9392e285848e98b3158c62c4e498cfe1dd268cc0cf1a31391e104800c9c8b035c0064c1381aa00325b4c209100520261dc8808838700ec0e1812c84632da4118834295a727846098ad29c87228c271889a98ab13ac4c442c985923152720c01d004213026fbc0231bed2dee001815316f601e271fc94b033e05e2718c37d032526de29180cf136d11ae0da846a8e7b1e2439e4d498aca35225fcc45517f1301e00e802116bd2e1e0718e308b5b0f0c3ef89a303f616b45758aef0b2616546034aeb87861f7c4d18b8715d538f606b87ea9c771ac43664e398fc616c271bc69d173538d60c988b89acf) (ReplayFast.packedGroup 6 0x35c0948a650fb1023604688d90212220c1b2ca271ed90b667b788a0821322fc127834b1215023645f824f12160b6422f8975028a07444be84c508be25d423f83e5028a22fc0e288a103a225f462a8523039a07e42d281091626189c64480b7011a33a424c89530f5e1eb44d288110b623d941de898b081605cc1b286ce99130a2c2d2832d135a31de6a787d898ab148c63b8c5512a531de0fc83c3098611fc38bc4971d8e1eba22fc24f121621744f4844f117e117c193868b06120ed4259834b1106138c4c4445f889e22fc127890b01ca0b620a2c10912ca24f442d83a5028a113c45f871703ae0c2463d8a3b064e0c9458b898311b202dc07281df1142220c1b0845f12411c5e4f487d8889f27a41424145874a25d40a28983089e1b12386c30b0fb11b164c188a11ee62f64734444f82e6262c4c486e712fa38c446c8bd3061605c216cc34b110505164ba83a5074205cc4c5814513120b5c127890b0dce25f414988bf05de3dea149c6230a5e1a7435c88130f3e20443f0880b13c620544b2893d10b6176c0fe8c6318ee201c338865308de119c6d48a490dda1df409f8716828b16944ba83a507420b5c0b9898b049e242c4b2893d10b622844c486e71ee62f644be862303da3dc4290869d11b21ae440588171022204c40a89e30eb61f843cf8285117e2c4c64281fd18c6239463b86710792194c2378da914921c343a686ed0efa1c5c029814504e60a4a142ca3f0fb105c663d87d88213093c485885d0d0a0c941938171124204241d283a105ae113c16c88bf14e228fc1098a8113061f6446c80a501460dc431381a70abe2a2414242d9889e24843428325064e02dc4b2893d10b60b644f480e51cd23dc43ec8883130623640eb845f82e6262c22f8f7c85b3113c4908685064e0c9434d828512ea093c48582ff016e07b44b2893d10b6272c297837510161dcc3628a271cd23dc43ec898311b2075c6df82d902c60e0c1ab46c592ea272c40887ad1b02220a323c375167d113e3428327064a093c48588a119120384104888307df0d2c45f42998d6e1b12084c24f12161a14193832502120e7c14c88bf04a61a4c4c4429986962624441812b0d2904263428327049e04240d4817112420c9405b81ed1216259449e885b07460a647348f710fb2260c46c81d7041222fc046817313160d2c4c488831a7e298407288a112fa25d429182d885331a1419380b7000e27a4644897505320dd414242998d3637d44be8b3f050b262c0b9c6e3131105c63428327064a1acc0b8800701ae27a45ec80a519120d7c0b983a10746220c4ba86b3050a09d46a14285850a065e03680751bea07520b9c29905820a120b8c6b113161ad47b58685064a0c9c05b869b1cd23dc43ec898311b208240ef863106be3ddc4418197162e05c40b9817512ea0e941d082d71626191c7bf83bd0786113c4a9846308e619c44be83ef0fe13dfe6568f7d92fa37d63738988832f057403a806b032e37d27bbc685064a0c9c3ec81df06be08247b886b501c2057403a806b037e37d27bac39312bd3d6e1d483a5072a2a025b9c97d185206cc5b94d4390ba06a44af897d18522dce2918ad38f5a3d6a22fc1f91a85117606b8b72849f262412786e708ba25f2127cf77060a0c9419386930d2a3dd422f816101d6028c1a0824f15a5117e34a8f75060a0c9c19288a119122f641f8445d9eee25d418283270dc6262c34e845d11423b04644845f048a31ec44189831626134c3118c9a88bb1b8c4c58f7712ea0c14192845d144e3dc47bdce3111b111760b086e313163ddc1828325064e03ac051833f15a6169c1c08a8508ba248446c89831ef30dcc6cd4f77860a0c9419389e901ca0fc43ec4f23870e3c8a7bac305064a0c9c51381230fb228fc5694f73865a0c941848c889ee308343ec4f6f97b23db651d87d893a30d5c4e886ba9ed71ad43598b7e9ed31a1469f4f6781c6060a77bc4eb008219b23f6c69d0fda3bdc40540498092185a7a5c9b30fbe07e47a54e8b8c463a2a6c6c4bd097603d42114ae1861208244e44ad58fbe26cc56a43d18a9a0f446c645eb808217ac12f45098b322b820d0c509034128a60fa82e1064228a414b4f658a521a7a7b1c3a9074607344ad4bbf8d520d5c554813b027a2efa6cdcd9b101d39ce407837b1ce62072728c0e318292a0e2718a82821304840518108973b0f445ce4a119422394410583b68f07088c0ee87a48ea70f3413987530f0510b6216800b00120ed41dc84ae886f18cc14b84370b613d864fc86d31ebf1a0c25a892d07b531d63548c749ebb14bc35c881501861c0c24f4f5b8f9a276a60fcc1f15d9296e52d83209c7f066c71f4f0f8d663c3a58dcb1b0d7124ce17282dd13fd1e8e49989b08d3f18ac1be86c08c3b1a7c30e86b88f031e043d14f59808a21aa7abce290d9d3d561c3835703221b72714c5391c513d4e4ad8b9e9b470b3c12c45c78bde171a57bc5ed15ed0a061408360870b001c2d08da285770e141aa82bb0db5295e36986cf0d5e295a7a8c3210fc219ec2304d2b883e34aa6a1c1b30a520b661b886310d461afc40b87350eb60b7c4d5826705b20a42110c0070202088406b812c8db3295457642b58db21b7c15a8d429e9f1b8c46d4f4d8d621abc0af4f4b8c622b2a7a4c21107713d1e08181309d3f2b0410883b69d3b))) (q (q (ReplayFast.packedGroup 6 0x112c2ac82751ed6141c70e8ac912861ffc772895a82670bbc0e2841b06ca04cc1ad45b580fe1444227439f871a0c341b0436988de0b943384285902a1f9479e41718f962bf203fc07f07c904ce022885d050901fe4c4817112ea01fc27184b108fa1a2c25b8369136227cc371898b073e04cc1f7880b1abe2abc6c388a10c2a18ac4c181c5046e23642f785b9026e271402343ef8aca1ed44f184bd15fe203a099c07f13120214479817112ea138c25889b10dc6262c1cf869d13e6175c23e84b7077a27341b48965127a242c09982fb005610144a987d908d2075c1fa878d0f1e1c244d986191b0e1c7c6194171810a23cc4c483ef13161b8c03f8171114226dc3d687cd0a461a54275844e82e32b640b886ce846f21740e28ded026225bc08181050fb201e4187823688f32dac2d3838d061a251c1648103038a2b321f7c07f03260e7e04288f310ba0dec1b783791142248446c81c5169e05f44ad814f137a0e821b4c369099a220c26589530986262403f885d096e12c44e6868b07721a5434b8405026e04cc70e839d046f08dc19e4369898a25d215ac4690e4e39f42b285270afa11ac0d68cc7056a19ba092ce1d024a294a03fc07f131108ae66382b50cd501fe03f83e482e70ea41d282f312b501fe0b9897508f201fc11586cf0da605c458686950c7a0e7a03fc3ef06d201fa1f7c17312ea064c03fc98b04562a3c4a9817312ea2c342f78983078613442eb8469016e2bb43d7879307ea1eb43e687a913c61ed4087897509a2259442d85651cfa07a4555876d00fe148c49085b5186a1cda115c17312ea0fbc115456187de25d223cc98b08bf0da40c943ef8dc6262c1f78369810a23cc1b7837906f624841b488d887df1b8c4c580b70d3a2cfa1b4c8a106cb035479742d586f218ac6be422b810a05cc4ba88f311061b8c4c5865d0f5a31020b9c22b05aa0d94115898902e6248405b808511e6038c45086e313162d0440b84cb0ece254c6aa8b53100217b454d4365931226c411582d5899a220a115c17312422624115808511e60db41b7836b1142262c46c86e301ba295c3ec422b87ca2624115817312420214479893d10b6038c45082d50aca1aa42948b411ce635fc3f6880b102a0e1c0da87b513c61f440108bcf0aee15843288bd484570f944c481731242038c450856504560b564c5827d8dc626c2115c529168220345be417382e60f920f4c6b10dc61b3a0b9c0d90fb20c4c0718173016e2174115890b04fa26241c684e316d60cfc16481e906d21a0c35a86b31df612bc5ce8e0484fb0e34528810502422a041d0422b8fb20214479885d065e0bec1a388bf13120d9418988d9010a23cc450837710ba08ac54082f5037e0e94371898b1eca205c3b38d8f0642260c0f6859d0bde1c942e18f53088a192a115c313074238740df822b04fa2e2c32b82d486cb138c1c7895b1c3a20fa0b9c08511e60d9445083ef0fb203a413b817313160dec4c484e308be242c17d8347117e0bbc1038b5914b202240438d5f1752250c09a880b044a0e0407887690665117e13b83130b4e0e34566417385160d440b98bc6889f39f44a943ef81b20f96441808500710d9606e8f2e8527273c5a9428f952e05f2146c38d04510a1602a805b12b61f647b58ce684e30bf41ac424f8c562eea120c6a9140104a61b98240823305c408c8b7e81e704f4079410983663392042c109010a260c127890b0252085c1f74129810a260c63d870d06490236192868917650216084808d0702259449e885b0b4a262409488d904e20a4c4be86270d2633ec34a85d712ea130c27289530bea0f0c1428c9711421dd40618aed16661ecc3d7867b0b2a26945ee81ed04062874490837115522efc146828f036200cc236808485b31b645ee42938212093c48583ef0ae609c44c48109021e113c3498cdb0d290a165ec828484e3023409488d913121b8c4c586e712fa093c4858381021209c44508bd9050a0fba138c37d1b3504a64c48109011a0e0449e885b05b204a44ba80c309920a4c4c5869d0a5e09c4373862312fa318465681b30f9620741e48ce5194226447514271825225d416c8293131614bc046869d051604241c0824f1216259449e885d06ca2de407c847f1b02256c3d487ad12421da43b987b510220bfc1ba8d99156a1c241aa86bf0ad616542c982b904e218bc37b429393120424094897505b21b8c149836592fa093c4858db318510a4e76e81710d9e1b3429a863b16fd05c635786ad16fd045e1838a93143a0e443918f1f022d05160d8816e825327a47b6410991060424046824f1216289c1b288d9050a22fc4c4817112fa0f94371814505c2262c4ba8293114204a469f43e59106289c14289890212169434a8693073f13ac2fa417183a21b9c27483a9058a0bdc035808f08f105160728c7682530c243ec41098252260a046c08d130604244418129944e05c2084c989011a260c127890b021225f43738d8307dd042604686c508be25d429181450352093c49f890a811b117c4ba814510ba0234084888302520e7c5408a4f03820f92094c1091106117c4ba814510ba04a4040895f07cb2dcc45041978d3a191a094c3a302520cb4084808d048a05140cb81611d8104a6084808d028a08243ec8bd9032d0426046814510ba387417681090412289c3ec4109865a) (ReplayFast.packedGroup 6 0x1ba419cc5f00dd20c6711806e905330dc03748019c3e01ba3ffce0300dd1fb6710806e8fb3389403747a58f4a01ba3c5c78b00dd07960f2806e88b7116c03747c1909201ba3c9cbf500dd1dc6475806e8ebb347c03744a9895201ba39ecb7100dd045608a806e8e4b3414037470d976a01ba37bcd4d00dd1b6e522806e824f049c03746c5979a01ba32bca7900dd19566ae806e8c5f343c0374619995201ba2fdc91300dd17d6612806e8bd3330c03745e793de01ba2f2cc3900dd178e42b806e8bc3302403745d598fa01ba2e9cbfd00dd17062e0806e8ba32aec03745cf958201ba2e6ca0900dd08f611e806e846708cc037422f845e01ba11dc23b00dd172e2e5806e8b93195403745a18b4201ba11ac23500dd16e62f0806e8b6b1794037459f8bc601ba2ccc5cf00dd16162e8806e8a0f1734037445f8b9201ba1aec59f00dd0d6e2cc806e85ab27dc0374025804a218416a86e706b60d744184441889e21621adc005004a2184274835a85ab01c420f802505aa110422488610dce15c42c244398bce01ba012c025010a108421c834b1061113e03788610052009c7064025800a000c0068861010a0cbc0148829089e20c4012880308be141c42c85619cbe01ba283c45f108e11fc11b82d50c2a13e443286431be620ca27cc3c309a214846fd84799232125a22fc2d5088211144308029004613ac2054025800a000c00682d50882111422488610046138c25b8dff01c6039442384cb0fae20dc43084e3000a000c0068023004a04d468081a910ca15946bf42d585aa20c4227c421087321840398029004e1964654885c87cb2184373835d831a21821a2c5e900dd0b5643082d510ba179c42380050bc221641a2835b9e5a0d2c042434590c2008c00280250006298400684690aca132c1a284e310060f0c23f8d2d0a2214845738864868b00140018861004a008c530800d026a34040e288650fae1a7431185291ac90b5603984210cb200a401382578ba601ba11bc5d70052009c2ee885d19ee2162113c1c5004600140128ecd025904ce1f0873d044d02963118668810b21840998085014a001400186e31a7a26c412b800c810b029441b800502660214796834d10c220c40cec6e3031b34bc0374085907600940138085000a000c401834307020d0434286a90266008c43086e30d2a2984275800d108e15945488dd11acd04ce0428865014a20dc1b786a3107600a40138023000a009400181330d121a2c1a1838110c206740c6880308fe064c42a86e714c21a5479684e5108e08dc36d864f059317540374237903a268c571834d10b2360c418418d907600940138343070202141b782fd0d46008c420884b000a000c69e800d1ce62a442b287d7104a20744118a7f0eee26cc3de87d11e5a0d5c35d86bd099a13e421c818d0a2212f4258848709be17ec3ae8846833b20ec012802706860e04042883706de1a8c039807100d200140018237142a34f4006819d04af00e47964237816e008c012800309222cfc0768a6110a906760028003032639cc5c387d682672d9441d40a5907631ac5b24085907601cc0388069004e00945ad830d071a0d1203fc0a5034101be4c4807f010a04cc037897d03a221741d483a5058a067403c80951816163a0cec1d1074a0ea46d7806b034a068c2c68a6104ae101c023413380fe01bc4be84e9131104a67b183a505ea256a08cc6a30251021603786e712f901fe441806f12fa0214479885d06920d344c486e7121622fc1cd8cfb1b06254c4ba898301920f0c03f898b161a2bb43d789a5033a389c7ba8b4680ff0f0c26a885d0c461a747ae8a35114101be1f2807f010a23cc08c890b068e262445f806f008213ac5478a830dc625d44c58b6f08be04da037c119121601fc2888953026625d4037898b1cfa1a7466a87c880df254c09989750232242c4c486e300dd067604288f311b2189c567406f810a23cc1a388bf00fe144442e85651cfa359c3e58241134624844db806f114104ce4a9898909c604cc680898a82670214479811912161a7435b8469068e22fc03f85110996159473e8d650f921854311862b13c6260c46c8241042a04cc4904119931201fc28882370986138c275897512a606744c586e31d1a11fc03f8511010a23cc24b89b70786228408c8982833b01fc11b84eb12a614440ce82758f9639f20cec07f046e138c2b986b70aae25d423f80850986144447989a313661264531831d12421af41868b6b071a067434d82c906c108de197810f010a23cc4b2893d1a02262c11b88bf0f82188c34b85f30b6a09d41a787cb11421dc44d9837b119909d611b88bf0d2e17cc4a98d010f82279416a84cb141e262c13a8e510f921a2c23e83ee85ab11a44c5862300fe14442b9808511e625d42ab84d11ac220443f98a630ce2248416b828c846f279404288f30ae634044c582d507ce01fc288885b0d2a1a5c2f6898306ba1a7473f86230d720ef440b88110ece1f842308c630cf608dc450855706f6124419080b7019602f425986eb091210bc2ac4237846e038c2b042d592a611a404288f3048a01fc288885d05aa236423c892106b6298a225c8150fa239f208cc53d0aa204621cbc6b1128e0e5c70e43659d1a125a1adc953102a1f44748807e84eb01fc2888a83089d04ce177807f0ae6217415981330556)) (q (ReplayFast.packedGroup 6 0xb8446a8a1112ce25ec45d81f909de18c426f894f0bba27dc5c08a09000e168450085070e8a193c6fe4a1193ee043c1a288bb141220ec4ca4a099e2a0c9a500c037021e09241a582250e0e241a4dec2e10c463d2c6688ccb0e86193c2c889bd049127de18489f492cf17ec26f8b810b720d6c28382d512ce2604479868c9303122c4ad89fa92cf183401448f386120c2c006471791e6037c46844ef92fe260438b88ef0dc6259c28884ef1d2a289c50488bb12f62c4434a89b1129e130c4b883c308fe125c3d789a51422270e0fc8bdc89df25fc4c086e30d2a25fc2778439175625fa277c87f09de259c38b88ef095a2a644fb8a1b120d259e4b3871711de25fc4c086e30d9e1b4c34286ad161a0c9c19289c30b6e28044838a1510fe285c4f48e4714370d2c45d4a178dc61a540758cdb135928564c0871711de25fc37186d30d9e1a141928b0d0b6e25ec35689c311aa07b419380b70d2a138c275897105b2253a500c9810e2e23bc4bf86e30d9e1a1434a8327142a048c4248a00942b260438b88ef12fe1b8c36986cf0d0a0c9458685b70d5a270c34a83f1147e17cc4fa84ee87e30c944d683f10439259e38b88ef12fe2604371816118962f644c58a150d9e1b4c34286af0d5a3da41938c2d10fe31bc22681dd0696241c72d8db907263d344b34a159302153c4b885510a7a30b44bf86e30e2e23bc35686cd0c6e25ec30a81610a22262c0f686930d2a10e4261894f07862bd43f2870308fe125a508c8d514760032504c71711de289c63d800c94031c5c72288ee93ef1c5c4778327065a0c2c72349f593d2003238bc71712fd27be61f8f26894f0c0c04244a18d16128425389ef026e00ec1b2c40b06c927be3458919039a0e4c1b2494789c2251a4f2c5a1061e1a324ebc22706c526f611282c88e2f260437189bd130225c416a899112f61c5c588894f0d9e1abc3568c2d1386235410082d9016e033c56c889c8e2f1c5c588894e8e2f25ec288871711aa25d400782fd08fe0f9c1e184c7092e1ecc3b3818d117637c40fd8d1d0d5e1ab46168551113a033c4e7c36d06411c5e23f82011622253c1e184c70e2d26f66e089bc9387295c57386cf001a190c79949bd9362264643f834d1d5516be43f834d073622ea24dc23b0baa2db419e431f8c46125c24d852f016e227443d88ef13220c7c2d749918fba1f84384881106321ca243dc32d064e07b462582f9169a11822d4cc8701a22cd218dc3c30bb2188c429893512ba1a741f3887b132216a418d8679102237ec3d68519189126461f3887b0d3a188c1e18f5d0fca1c0c4c889d711dd26461e1889d1896264454c89958696241a4c8cd250fc9009e32780268637188c35c852f0e522bd40f6831b11de262e1968325061231ba4c4cafd19fe20b24c1c37b1abd25f61d282c30332024c03c497582e624fc0df847a92df0bd45b0496b800e09dc0228e7092cf02040bf496592322d8411389428007000c7ad4129800604a21cbc003072d0496001812482e7000c0b9495f80062d8a3d1c0030f45256e0018f4892a7000c7a949478006284249fc0031ec524f60018f409247000c78349218006370a468c00311a1202600188089083000c420491980063872400c00310011fb600187ec9227000c629486180062a0227bc00309ed210e0018d1a8fb7000c4fa4081800602023c1c00319ad19f60018cfc8bcf000c2f344f98006270a23dc00313790ed600183b48777000c1dd44278006109a227c00314bd10a600184288773000c1dc44418006210a20ec0030839103e00189468817000c4b743e5800625aa1b2c00312cd08de0018ab6844f000c4ad4079800601e20c5c003132902161b88bbe80e70d6c2dc85c280e308bc12b40698ad2062c2bc40298d1e1b12013c2e10cd5009629780cf06f600941908765133a1c0c4088b2f0d7d009633b867d1655008e29085d90786188c27c86750cf22c6a001c00310c201cc0148027068a001630c873d0b09000e1f2886100d200a40118005000601c401287c309be10e42074025804a0214002800300e221843e389b107b90096002800310c2009437187f6804b01c4113800500061f1c11b83e710c20f9400680250052009c234869d0aca113c22083db0c46359428889eb0c9e095c164868f142d089e002800307ca132c0064071800a000c3e3807300e201a450a822706ca1f0c430800500061b8c3fb869d000a000c1f2800d0a42134423f8dfb08810d96002800310c202141b284eb07bb0d2c3fa4365804a0f94034847b10c200a4011840f0bda3b4a113c00500061e0c3fa87c708820014001806900e601c450a83dd0f860d9411387da86cb0d1c0424227800a000c23f83c307ca00342688317044e1f5c291836487bb218401284eb1436102c2f683dc8f07001400189130109102e1f2802500d200a4011847b08150f964308085000a000c3c184e90fea0f94489c34b0f8d1e0e5e2886080df1e0c037490b9cde01ba284c50900dd17ae2f5806e870b0e1403748f39d3e01ba475cf2100dd236658a806e919b2c3c03748bf924601ba458ca7500dd2286765806e91073a94037486597f201ba12ec25d00dd2176740806e90b739dc037485994e601ba42bccc100dd2156736806e90972fdc03748499b1601ba423cd3b00dd2106511806e90772dd403748379162) (q (ReplayFast.packedGroup 6 0x1612118c9d504610c6e138831b00190e2e22b845508a6116c4ac839112c2283c45084c307150e460c6845b12b21adc138800d0a421a745d88ddf10390e2e006852108fe182a18fc78d13c636da18dc45708b2114c290869d140d09c637389688463207c5d8422d8be628620c7c62f1701028628386c50c06195a012cf4d00f2024c0bf401f82e606f4040847b071e0e8a006c97f004a22ec00f88ef068e241c1a6887f001a071448c889d014225c40c7891d047a2daa050c4ef12fe007c477802511760d3443f800d038a22741bd852f019e02844bd81fb0c46176c018cb370061028601288bb12fe007c4778347120e0d3443f800d039a102c40085fa801b003405083a0831f25fc00f88ef004a22ec1a6887f13e616bc2eb84ef003e23bc1b782fd0d46009445d818f0516257449a885303f6188c6c382b116a6202c4088439019602f43b989e30fc2253c15d88e515ba318c0008d21028209c2050c4ef12fe009445d801f11de0d1c483834d10fe063c207891d06de0bf4351893510a60e04205807b014227cc2eb822d12f607ec6c3880b102210e43b989e30fc2253c15d8b5111ca2b741e086aa845b009445d897f003e23bc1a6887f0b7227ca050c025117625fc00f88ef069a21fc4b880a10dfa25ea0f3c84b1baa17ea050c025117625fc00f88ef068e241c1ca839309de0d3443f818f081e24741b786a303f6188c6468805129e02dc6fb84eb026d00364bf80251176007c4778347120e0d3443f818f08f60bcc1758105072a041c1a1833f03ce0032012c97f0142009443f818f09de007c1cd8dbb129e0bbc6a2897b063625c41a288330cbe06ee38386f70c3102864bf802510fe007c11a8dba804b009444e818f09de02840dd897f038a0e8418f8b850d3a08b40068c1304620b3c03c819f16ee3bdc22d873102fa130c4a7897112f614441c5423189de009444e818f1bba23bc05081c507420c7c48e836f12fe1a746a2897b08b60d144b8825b169607b41c8422d831e02844bf8207045e0d1412d41bb804a22740c781bb046202840e283a1081600341168ba88463040c06a81c300f20e4c11841bb8142009444e81bb15150286177818e804b25fc3c0818f05de116c4b8873112f6007c47780cf09de14bc1bd87811322188c01281ed1b2a253c1e185d9014120f63d78673107926f60678b9a8f0321fc4de87811b7526f6093897e932325fc261875c893b0f0c24e86791d1506660cc8bac93170e3418688cc851f054c1474967862234a20c7c18f11de1e0600f897e879b10c41e6878108e124ce11785ea91e7073476848d585862ba2126c30514a6327448c840b049a04b20c7c18f12fd20de51580410fd9063e0c7883712f621ee57b85fb1baa138c425483791aa063c485894f0bb20804277862b06f21a745578c8d1022204c4b887e10f3e27cc22d8acf11762e0412783eb1379125621c8696831f25fc0c7887f069a1d7445d418f92fe12540c745af8b7225ea24ac68f1321063e46a818f12fe241c24a897b0b5e253c277862b10fe0de45c08d730bb20804277862b0b5616441a68585046a22ea24ac97f0b5e063c43f8907170222fc79c418f831e25fc24a83471175125646a849512f61cc622d86fd8bf63754275884a892b0804277837908b625c4277875d09d61a741c8cc8d129d0c7e44e822703920e441c78045063e2dec006431f913a01141c6890718de304c477818f869221fa0a4c35b0d1903fe0828d8881eb0dbc4cd40a19646365a018c6fd0641007e00f88f30649007e00f887f004e25c474a88bb144e13bc0f688f3001a34fc1938c7b1476227405b897b11aa14bc1be863100620f0c2ee85b10fca1f84381881101fe1272018c90b129d009e51380e509c60c9c3458309076a12ca00fc02712f60d6c2dc801f0bf620dc1228c7b006201cc600808d07ee17a2018c01f12e200c427780270d3a259c62d4031804e25ec63d889d17b20032013c4ef0d3a13bc00f89710c4620dc2ed810f10a624d44ae89f5131607b45dc847f063e0f2c1e480270f7e1edc3dd89d50f7a1c143ef879f103e0a14631846115ba146424a867b134203d405080310ada063c5a8403192ba24d43ce873110a624cc0a4866b0ce230d466380310106047a013c01f12e213bc31189f5131607b418d810f17720c7c1e483cb08fe20dc2ed8853126a257401387e118c611846c6856b13ed009e00f897109de188c4fa889d131607b418d894f021e2ee418f83c9079611fc21c88370bb6214c49a895d10221fcc35c851913ee21ec63785a11476077446a80270b3127de2c98b5e863f007c4b8847f09de188c41b85db10a6257464b88e510221f9435c8ee30e061464657831f018e02ec59a49f5803e25c43a284ee906f007c4b884ef1176379c44e869d106e25ec4cac6230e8920de277801f12e222ec34e875d0986379c44e8217106e01cc1de8f5c92cf18ac3a2483d934a3a2a3a2c52f1546360215ec52f1b4d007e00f89f711a9007e3a2875d1176007c1828994803f1d143ae88bb0d2e0b844b3897b03f210e44a7803709de188c2eb895d1412075c4fa8f4b0e861fc440e8249049e19ac34e8a6f107a0d2c112846d057a202c33d890716d6007c3b98f55001d27d6277837d162e22723a2c4df17021d1442e89f48e8b1d144fbc9f7147628223a2c8bb11aa) (ReplayFast.packedGroup 6 0xdb414cc3210eca1c0c4db40ed848a1abc35686b10d0a1adc6988a3109ea03b42f3805702bd03b63588685053203b4051876a82bf01ac0e480b102fe03540af44f5869a13d444240c98d5a1a1405b80c9019e221445185e7038a34c470944f58bce071470944e5805e23d47038364887b15c42c5440d800e086a1b2c3650ab90fb65c088be86cb23042da802f11ea1ac40888413042a236c1b582fd072225dc229806303da1a042de8447088610f41b2890d1e3622141f6840d06410fb605b80cf09c90d961b28eb51109018e37280628423074c205402f87da182c2db84130432084410b81ed0d62044472b855d1182236c513842f110a116403088c1144e221401b84d50132217c4a085d70d361a1454c80b701462f7c19f834106e20e04205822500f60b8412487410e861d243b989a3005e0c0c253867b09ea268413786510c361c821f6c3ed0b6d182e1c889768b6f104c108821708a60e4435786ad0d621a1434086b70b7a0ed40048a2708861b4c058839d064e028c19f850d918213be442845986962432229c6ad0d5e104c2db863d0012114c60e8b0d1cad114e20986af0d5a18f4005863f0d860c5c10d8d831a05104e35786ad0826114c31e800900160ed403944538722104c37186810b8a16fc36985ed08860f62209c6b1022211641c1890d0702114c27784128a170cfc0818efc89df23043428efd067e040c53344598aba1a043578d030b8a0f4c4aa8443077a2c04209839112ee1ac408886d30dca116405b80c9019e2214272cae5114511662688a3308af20643d444538d5e105c6818508882f1b8c6c144138d5e2c0c60e85e111e90d96374868506c90fce03a8a5c87231abc35686850d022fec1f984130b8a0e441928c1c88271ab43578bfb0d06105c2a584b50826114c22ac21101bf037c20e445387e60e4447a4413882e152c77c84130b6e1a3c36944178d5a1abc20985b707e61a141c88be5082e1b4c4958327095a1a5220bc6e30ab9104e35686af17f61a042de86c30d26340a1f9c6ad0d5e2fec34085b50b7a170c31e86c7125200241db877087231ab43578bfb062e0e442dc83f30825105666788848827230435686af17f61a0c4428e0712563be425a812310923bfa206c75f13c637821f9c34d11810fb62cf895487231abc35686810b7a170c31e863f063f002c10d42e981c221ac269816118da235c37188dd0c46176c64d42718a1614343464231842e287a030c06112d1029610b8e9680c308c44a480a512b2131c052895900c225b434e8ed6846302944ac806112da115c22c845304620e44290869d098a281a118c439014a256423f806112da115c22c845507da130c34e8c04814b10344a4896905d201844b6827110f20294349831f0462139445a423190f225a4030823112d90296138887905d210344a484cb12d201844b6845908aa114c2eb8345116a00dc1f985b90f2225843f980a484e30ba42068949099625a413888e908ae115422984e301ca27cc3d185d7082611f45a48ac70c15104e07284e3182910364b4840989be1252174c2e907231b9c4b442e980c225b4174896112d2136c1f685d70c4601841c8896c87db1a644b4431b83a204c2174c2e912d1097e117825e8087167c02142e989b61732021c4d90e2e0f542e788d1081a102410b80e5008501962cf835b153d018e2a286d280c3018427788e908ae116422989690dc60c9450e8b0d0d0a245c2eb86cd0d5218544f5406180c222ec4a4845708aa114c0f689690dc6063434a8b0d116a130c2eb806300ca25644d88879006e315c6cf8f0880cb116422a845307860ba41f6861515ce1e3c2888aea80c7130c22b845508a6136c18d40619176105c030806508261054031862517021dea42dc6e305a91dee45d84ef11d231ec477885b15321dec06f884b12d1216e42d896891df0d6c53885b5147e0c2c21486c4917725a4450c439161916be2d7889d8a821b3a115cc690455129e1b884a6850b188c142487f8d46274215dc6a9057521ee0c4873690a71aa47aa45ad89de16b2416c3791e3120060e28f668f73189c79b419983360662374c1cd12dd16be26c85ae8b1b150459c45738ae61ba2276c57309d907562b981d48ab315cc2ac45558ae615522a9c5730aa513c62b984f088ef15cc23b45578ae6155a006c58d0019161e2c3800c8b17162c00645898b1200322c7c58f0019073e0e7800c83a7074c00641c18382003229bc537001914d629a800c8a6714cc00645838b0600320e8c1d1001911d623a800c8a7f14fc00645478a8e00322a2c545001911ce239800c8a87150c00641c7838e00322a4c549001916062c0800c89bb137400645418a820032274c4e900191b9e373800c89b7136c00641cb83960032370c6e100191b96372800c89b3136400647818c6e2a7a37bc63d0bc916be34186ad0d5e27ba277c27112d10c7e22b8459063d139622a882c89831394006427184e222d4260834d10f1130622b845508a613044b68b0d0bae10e42dc86e31a0225244b089b109860c6e18d8958898309c445a887b12c2188c2ed839188ae1164229869d13d50e2e57b89f303cd0c6e23f87b884e30d141388b0d12d909c61c58879031a08c635b8271001a08c44ac84d3063508c6138834508ae115454d865f1e2608c426080f101f2240411a83410d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98419e840b072600fc5c085850e7a095a500c06f118127fe31e8637001127de5c082c893eb08d43d249ef828204ec2db49e18dca1b2c4e8c5450a6a00224e7c19311490ffe34e83fe91070e54501484183a2137409b4837903a2f423f6c2fd139d1f662148427083a156421644a18dce1a52126c193130d02161818084824b3bfc4bb406f846a2104037888304b200ec090c9fd0bcd01be037803b04aa20cc2f3406f846a0484036806f049a08241f1406f8242073403687d903da08d40928341020620dc10385a100de196421586030c1a274425080030fda0d143ec898b0ae6137409b80b7108f23d4088898d059a2012250c84709421b424e8c48f13c920de11a81250682040c090806d07c520c606782d887c710a41dd86590f49049618783110d12048403682350f4a10a432c4121908208d42f3840b0d121a2c188830f10620ed43d2864f07421fb41a2898b106e07440e28121024a12cc6fc88a312aa04444bb86a90aca148c2348a06812312dc1f18091026d073e0e78475001926ae24583b88b1b1ac42c686ce934313742a089cc890f139c5cb40fb890e03ec25e46d581061bec2bc45fd93c617f41f08bcf0f0a1a9427a45fd8daa17f43844879808a21e23c3c87110ce3d6477945fd8bfa0f843c3823893372ad42908886915b22b44448493117126461768918931f16d40388426931313844c74083810615e24bfc35b0b7d25ee15a86fb0ed925c602084e1026d25be06c848b0a9e07145268801096a05f4270844702aa1e741ed496d84de099c2db4083810615da22fca3b12d10706372800308be070443083a292d327a43eb496191be25761fe888e92b302dc6c7494f84662e0412b4159862a275c0ac80789293246409b49298be229a248dcb8503a9245e4d187df1979093606b8103049921662a086ca879b1e7c4d285b1079a19c23ecc7d90206216236bcc7b1d0d158643d84c10ac1022604482d512ed15be54c8c7b190508de113836083c7066c0ea412b86e6266a044c089122e22e411b8325043a04ac43e834b10762412095c977046e0c940448917043a078c0ee812b070215bc48d89731172176c46982e10c4e242c5c082c90c9e1aa461042378256245c45c86d712f225dc04486890d0a0c1418486950d9a367448286490c060d2c43e8dd51a260b22095c9171172022436b897912ee0e8c1d283f30352024c11b82f7058604ac34486850d2a1b3c3668d9d0a22160c324842b0aaa0b243c981c507be25344c4887c825725dc1d18089122e0e9404982f7058622e419386950e8e04ac308c611120915be36b897912ee02241838ee90d6215bc6ce8b9f0c9124762f984c10d31245e0c689768daf25dc4b9808911a6213c498891712360464405881710221d6c3f08eb10a3b278c3b983730d3a189c0fc82e10bb632e46658dbf190a318c21b85b119a619ec33c807d186a004c4298cc70c4a02141f2851d0dae13fa48bc977031a0224469897312ee1a4c21c894d0bae1a5450e869d0c4e22e410e81dd16d6241448b846909d2184248bc2e1164a0df444d8ba10c230d2c43e456f811225e43588e3b022e1b3a22fc40b03a6000a1f2c13d02821c4219dc3a3074a070443042cb8c9210ac2aa4089811225da0cccb810a0d02260448a3b123a3a1c641819912f23d145e9830b01d5066651d891d1906226c743887d011218540cc891b0da61b3435686af0a221a140fb86950a8a06cc4a48803120a028c27c856f05e60cea044c917011222e41098b4705de0b2c1d4408992ee28ec743887d123a245c0cc834b120a0c1434984f9100602a405189e106820cec1f2839308be02243d182af0c2226d248eca3b123a0c9a165c2b305560224165456f88420e8c1c9856f08150b2e0cd82ca923b0c2c4014917922e25e448e89290c8618ec0fb86af0d9e140c29a8b2d033228ec401830b064a0c9c15180a307520e8c0cd81d5170a0d0422f868c9293130c3548935870637ba494c69312ed247651d8e86922f25dc16a8a3b100625dc4b981991236213c04c830b17b20c9444d81ed04260a8c1ba88b90746176c1c08d8710221a4c3f0843911ca16ac56e8c63129a19ec374814110fd06664ba887d033224146158907869622e20ccc38d02e60e8c0cc847a920307040e9807891df0d6c10b85b514162eca474cd750a0d23461a688b885970b2c03c48bb8d460dac3138201100a35ac523801108ca11b431248b582e60e8c0e9822690f713045c04879970e01140be8153100503fe03580fe90331224299898e8f470c14346479d894e2fa475b80088f3318ec60b477d8de2057a3bdc47f098e12623b8cb8110951d06371854517961cde27486948e430bf438cc36d0533033c14c44a790b600ba030c061094d16a603085a8856b018415a471580c221ea042c0610109188603086208e2301844d0470180c22cd237dc0610e6d1ba60308d208d8f01845ff46c380c236a2312c0611ab1186e0308b888c17018463245b780c227fa0b5c06102d51066030841889eb01843be44e580c21e72229c0610e31104e030871487230184388406780c2019a1b2c0610e0108e6030879882bf018437d40ed80c226aa031c23912ed00be017806311e9015e2f381c500ae03260af818280c7114c2ae806309ca0d941c8802f082607b4358811112ee0bf406480ed1146) (ReplayFast.packedGroup 6 0x3d82012c54f0dc627e436986ad0d5e002c22686850d020e540f4818d04461f3414383f303d60b0c01247cd87520e8c63f80808f8b00fc48647a5840216c22c6c0e7096a21d4245884313910f8e2a781610dca072c1f1858d0d061ab435787a50016002421684db0fd51e962a786d3161224b4226858b01ba06840bf435d8d020d743668d9d0c9104a64c881288f2308cc5a5473d89ce074409b47058a5229aa37ec6e50a821ab436746a7891604322d7c6e50b5d186e072803d1291167626c88188a032b845ec83b484a3227436986830d5a39e4257422190c20944110430186023aba1cac4a70d9d05262538148839f074427383a507520e542058095039e14042c7451d92fa0e8a26bc3a3074a0b0404043ed8bee06621f1c6e5113908c62ce8928823f158c3538c59057e020c03486fa80af236c28e811f118e0fb446e83e300ae043c1a588a70736233c26b852903662bf43e489e3035e08c450e8de11191135e08f88c700ae0d2c45387a50a390ba61ad85070d8a215c30185e0823f0fb446e83e300ae135c30d88d3023e231466e81110b4e03c46e4411f87da237408f88db0c36234c34e83e3060a0c9454c86fd05d22f6476146fd80ae043c30d84d715320fb446e888b01d60dd405185a70221186e26b83ed11ba14741828325162e1cf444581dd06ea240a28ec3e30072015a26bc3e300ae147446984d715a200e226bc8db0a3a234c1f688dd07c6015c44585290366186c46784d708d23d0c57e8b2111ae1f3430a8791024e16e432b88a7077a177c678461b8812236a28ec3ed11ba064c1f142dd8d3a1d1208fc11f119e236c16e862f11a50b761f688dd07c62cf402b411f91b6147446d886b07ce047c16a8e5c823f1bf443588db0bbe015c01b83e309ae0fb446e88cb10661f543e587cf0e0a1f7c3cf82d511ae188c63183c716ba0b5c16e82e50c36343408f46fd8f8a015c05b86fc90d71f142ef8057006e0f8c23484d707da23741fa878f0f22268c3e688330046373446b80b7196520ce3e283ed11ba0f8c46988330a2214a444580e717b22c5c78281e1076a21d2419ce7d07c51f1602b834d118919162dc865687db1adc32288db07da147239ec9e90f891bf654c883283c70e8c1d48b8503c50fb612283ed118a1cf402b810f0df920ce1a588c68f4b28fc65843ed80ae0fb41a688a68e7b236c35b864505a90f8e46d86e705aa236c37383e3114e015c087834d118a1bf61a588c707e30c141f846db89b61a5228ec18d114d133e373818c85f3136c348405791b6015c373851d10d6236c17c86fd11ad0be602b864511b621ac28e88d30046242c467405780ae20cc46d87a50a3a21ac26782d511a61b6c46382f911a6159416588c91bc2359c39e42cb83d23ba422482ca85f3235c262847f114e07141d283a9058a22ec36786cd0bb60fcc1cc8117118a0be468e48bb838a0e941d482c50d622ab236dc5110a4607a444581c51561015e41988db0f4a1adc28e88d310d6133c34a84c31baa13ac467847f05aa397423485651a5a144429181e911161b3c36d86850d5a1abc02b8648906721ac46d84e91a021e9643588db0e6e236c3d282d511ad1e9646e851d11a621ac46d80230e7b2c4446746d98a722af228ec86b0a3a26c446d451d90d6191428e88db099e1b6401388c48db31b9c27188a70bf627cc46b84390c46233c23486d9068e231a384c7dd1016090c56386b88db327cc21c88cf09c617ec46b869d0aca132c6b28511096212dc345847d077a0fbc3ee8ace8c8b3d3c46e451d81c6222c07288c506f602dc46d84e3099e1b9c2948d5f102e1d9c4f985d70bf6235c55f862313cd133e46d84cf0e62235a267c8db099e2be446744fd88fe13142b285f4899f236c22d88d3068a133c1f6802311b9133e46d84e90dce1a621f6cf4f07c7063446d431b8982236217ccb111362397446942ad86e6361c405881710221d6c3f0851c8513137418d4261809e0134042c2ff0109096646089e9147e13f431a832c84ab129c3688e4f1255042608880c586de064a05cc4c90c62369201fc8c1017200fc4aa40b9846a28ac12a8395081621845aa403f9182280411a80c5007e0c1460c8caa807f00fc46d83e707da22144c288f50402262c08882fd017103164608a0107ce0fb401f88db131608d444281ed018a1d1c46682f90173044447a836b130a189c084898d1ac6278c3b9811111ea0dac4c285d90c4e217c4c680b90562363c15d885305c6030445d40c583da230450083e707da261412c803f11b6221478e898b0222102c03d89850bb2189c47a836b021202e64c288f502220bf442f8941131a0ab455788470b2a202c06280b90ee6278c37882bb10a6057a12cca01110a25dc460803f11b6262c088825904c2030c79d426191ea1b646068bdc84b325dc17e820106d6018c4d387b8807f00fc205825593fa2332084c039038100fe4c5823513fa0cf41c0834100d601b401f85b51456175c1778885145a0f8c60c80af170623d412a825902122ae43d2410983da044417e8955099e1aa42c8868106ba0a2413082ad13c224f436885651146144408442ad930a263416685ab0fc603d2130c1ed130a18542d587dd0e1211fc4bb892f07b62f04561864484ab01b41778255010e09843d2835d05120aa2130c2ad0cb100fe17782351066)) (q (ReplayFast.packedGroup 6 0x1a3c2618565012602044a68adf08fe07141d483a507022a4440e882313461ef424c8aab016e03c4096808f008d024e290894d0f16020627188770d1e2e042b28927108a154c4078db70702193c16a83a3074a135c4a8809301020b0c17582c900ae1a0434482ad046e04422a9c245103a26cc2a98111092626a22a9c34b023223fc4af8056880f129c51243fd842a015a18cc4c508fe19743d683191662303c43643198a421a741fe84c508fe064c1bc8057042a19743d68499092e0c641de867f0b222c7a1fec88100460e6c43b41ef847a01e20cfc28b1476067c37381ef004e27a41fe8ec3083a10a421387f50ab22b441a58d7687fb27a4248832d1e0a154a0f7ca3b07fa155a0cfc19f03de101c2ab85830d29101e51d81cb07fb2f6420341ef833e28ec1458491004e27a40f787db07fa3c14150c3dd1d8507be4f48a3b083a109c2ac86da833f0ea41d2847b033e07bc01382a10db627a451d828b0aa61b7e19683271d861fd434cc34b18d5154e25687d88543039c1504407883a109c2a941ef89f2101c0448a3b07520bbc175823f02e6003c18b85110bfa07bc5ec83bb08520edc16382c885430cb4150817883df14440f7834b111107be33b81ef0d2519de00780c31b0a272a2fec90f12c233b41ba8dca880f0e941d4847b034a0bbc0b983a70f9a17f42ab800d080e21ba2fec47b14762f6462e8e3f05420cb2203c3a5075211ec0d282ef02e60e9c3e68a3b001a101c29b854717b210a40c3440782e61f341d383a905de0e9423d81a5001a221c044847f001e1a8c17f8a3b05d608fc288899f10ce0b1c1ba87fd0b220c6c4fb400d89d204d46c4800d080e1a6225dc56513c61ed45e78d470dbe19dc33a85fd097514ae05d88f484570bfc1c18aa881ef0afc0418390818f0e0454840bb90661b9c16a80c710661b9c0c688a90bbe238c41a88f11002210c436869d0c4600dc41e84c309b623b44108745078602ec288852b0a3222343db878f0fe220740e583f508c611b42c5855f155603dc11548c989f2015a419c8c9007221b406383e7119620cc27188ed03ce008c47848cb919200e443680c705aa26c4478802311d9232601c886d018e11a447b8a0d099615940c682d5136222a447888ed078637cc23f80571a5a144476c8dd0918f257c01248c5871a169c28e8b6a8947128c347835b0052141c3c1860d126d20ce2fd883281430d6c05048bb8d8a229e301850685d316e4174489d842a1c32445c5210d7121d60618aec8de70e6c6f540c79442239c26086f311ce13ac51040bb878611fc4d187df15da125c6398e8b018e02ec295870090d7188c5ae480189d22002421ca0d0bb223dc42184c309b623b423f83c310d6144429a8545092e319c5f287af13a621444d285b100ae06340fc88a890d7210c26d88ed08fe13a443684c3141a23dc4358ba50f5e06344d288a913862f9c02b486b816e030c44681cb03061b3c369844d18cd210e5068694907b1a54419c6e70de62006478880114421a5450686e7004623b423486230d2e175c1f3869d1702132c2b28d6513d61444294864f139a22340718a8d1cb20b22410c4c7103311fc1e18497107a37ea400c6950dce28844788695141a008c47684690c460f9c34e84cb0aca35942888529111a071468380e3146e3bd425b47d587020e8a3cec8df144e31ac58c8325120a39946e987e9121222ac51d80571be61e7447f47cd874a0ea45c281a3058a01e23cec90b121916ee0e886e50749163637386da89ef28fc4b443e3833a22921e8c98d0eba230a1acc3710d5231e418183e485831d9c3ef8ba684ab0b8c55941818d061ab43578bb70969055626f8f26804b0954012815511ea329c58b41559a02137c0c0402584aa05541608359048a13c4371862f00490d66223831706b221dc459834909ee23fa1acc39b10d200e42d742c184aa09f412a80e30a9e05544aa880114260f446f6805e84ab055435b894d12ee371404488ed0446284c34a422390fa0e6c468415582aa015c11185490dca072c04483a9074a095445c81c110c236f40d2887d0b1213a44bb42558dca0224476834d12ee1cdc43e422387ce1adc11188b912ee371404488ed08d2177c170834d068e21f448281c5074a2e041c0838d001e2f44425882112e61e7c5d7422392ee1adc0f5cdc5031905561f383e302aa088c012c3170dc607ac06e89f90d5a153c1ca86d30c92009420e4223844613c4071854f038a05f409c8801009625bc02b88c11c0e07d417082c102220dac17e86a90a02209441087770eb61e7c1ac82971a46099430a86270c9e09544c242c18d620a341cf808b05820bda280cbd107023bf2278c3170829088e1f382450446111e01f8287862e091e1df88848447153c40081c501c601bc0be8a37193a017c2238223096a1a0c4ec41558a9e0f9c0c0850107ce0f8c0c0854f050e055456184b510ea12dc3418b1713b213c460e8246850f039c0718ccf10d905561f3818102aa2c5c47a415587ce0f8c0c0868513b2088c47a815507b5091e1f380e30a9e20047738875163223d20c0c6e303d6039c06e8025048d055625389d90a9e2fa475b80e7050e06045fd85bb02aa272418488088a0323d4280858c87730e641d042878a9e2fa456184b50f3a002c1dc42238a9e111422684b7100213c20f5c54f072a) (ReplayFast.packedGroup 6 0x1e663cc805691bb3a6c02b48b5916a015a22fc45f00ad0fce14583f291b725d402b48d992d6015a46bc96500ad0fc614583f0851f0a3c02b431f85160c7a206c28b081917062e0805684bb097402b44a98952015a08bc28b022d21464288056872f0e5c02b417382e6015a2e3c5c700ad234e14589ac91a33bc402b441b8836015a13cc27900ad233e6b4805691972a1402b46398c72015a463cf0100ad22c67648056915322c402b48a19cce015a022c04500ad056e0ad80568ec31d8402b41138516044a446c99900ad19f633e805690e32f4c02b486d938a015a421c93b00ad20f64a1805688f711ec02b440f881e015a41acb5900ad20865ca8056874f0e9c02b480f952a015a400ca7700ad1ff61458a4080ab015402b429f853e015a14dc29b00ad0a96152805685d70bac02b427b84f6015a325c28b0c950a9e153805685470a8c02b463b8c76015a324c28b0c9109de13b805685df0bbc02b421d8516087210dc28b0435017e145805e85ef0a2c17b428385160a0a0c5c28b03151f6e4da8056855f0abc02b405b80b6015a02cc05900ad190632080568c87190c02b42ab8556015a159c2b300ad18fe31f8056840f081c02b420d841a015a109c21300ad0bce17980568f67268c3ef84990cf2306a2d1c23d120109e62d182788f571abc6a847a1844e0e82397c0bf0e5d101e6158056840b101c02b41f38fce1ecc0678aee8103148c2b28080825304a449f400183e6081400042a98552015a352c6a518e11e3636b8a2718f60ed43024725826a028c09b46fb811223b2024c04900ad18160728b3b12b612ca14ec6fb0afd061e14e81870e490a7631786050a721e3414e47258c5e18163c686ce830f13e4317878d1b3a1b340c386030c0a221468081e309be1c94256832d17020b2457488d512291e363718884853b22140f1c72710ee18bc36686cf036e21f40f18ea117ae18dc4288e2d10d1078e39388770d2618bc0db887d0882078c76d829c8e4f10e434941e389f221bc4388383036e3404261862f0d9a374442d88811a560f0c0f184571d1d078e27c862f1aa21b340db82a303c511063678d9d0aa90a7650e82cb1dd207a4321829d08821552392ca3f13d2311475c832c8c5f2214356878d10fa38a425388810e4e015c31381b70f42219c27c886f0d6221c41c18bcb085e1a6c341882710e61b8c0c688690bb607e439285b10c5e0ef443b84af098615940dc47a18e4e00943c6c4a711021c9c02b81b7110a1b8c0c688691be6228443b47278f1a1c9c43b478d836e2f2c32186b110e21ab434084f910de3784442882315ce1ef4714887d087235241ef86c48e4f13e443781b71796190c35888711bc222144118ae70fa23a4227cc1b7110a1e3443486e31a021a4c42d84c308722204393887709f21a6c35686b1179621c456f842f0dc61a4c2eb81b7104e21cc2488e29118e219c2b281b915f6015a0dcc4690c4e0dc420989eb0fde1fec3fc86510ca61dcc4f1875b0fa23c8c16f81b889f306dc44286e31a021a4c21c887708d21e3442d87271102175c2618869104e21cc4e984f910fa231c4338c270aca21c435489eb0ca2194c3d0805705c20dc420987ef0ff61fc43fc877313c61d6c3ef87d11e460b7c21b81b88f4321447ab44f9836e11a43718af51be61f9402b87d112be13e443381a91b551e360ce88848e730b8468a472783da2e44600886c8827189c5dd41b988d2104c52485b70e721db439381b88e83102c1d1472586e20bfc3ee87e70ee6278c3ad8c7910a60aec13081411cea0b8c14b41b7910a1b8439281b711011c9637087250e82015c5738e1b0d9d1d063928d0109b621f426088770dc21b3c3428bcb0e8221b41938325016e07b416c474184020b6405b80cf10ce28c40e58ad68e4b340426d887d098221dc1e1847f09861b8428887250e82125c42887af00ae26944e1818d10d106de1ca81b70e4b14d42a281868433086402b45f19476015a2e6cc4f00ad08c624589ab17021c9411842b78ce20adc33442158be208546c9443d88fe10f455545618ac2173217cc6e705f11a3e75088668cff176c4c2455787063de22a9c69d036615942668d568847352407d842289af14d42a28bc08863072c64541c3883e070c21885c288df177c4a6420f841e015a21ecb270f6d10c610c864a87a3002c00483b6877731ec5138e3d0587395c19641c399263ca20d2c41f06b625dc509806514d2122432589f1041e0492093c5a10775024e4ab8469170221742b284cb024e243c122849108fe212c4c385d9078634b42888523114a024c4d18aed016e070c0e28ce10349070e2488adf07a106960e284cb038604b401583f50fee1e344f18de10222089c72a40938a46229426587b70f1e2aac4cd83f501e207147198e2a81031eac4db401f929a14844ab400d8f16091434785d7001a015c0498111003e0ea41d2851107e6089c045809502fe055c040843c8127024c2dc89508127249c42282ac801b1e2c122868f12be05cc1d388ff0f9a0ea41d2847b034a02040068877069202ec5ec8a3b0f85007e122869d124e2114261801f00ae0b8431586b910162044409881513c61f843cf87d10cd6093c329865105aa25440fc88e50862024c0d481cb0af211bc5244093924e21141d483a5058a0bdc1c0807b0f4102063c582450d3a))) (q (q (ReplayFast.packedGroup 6 0xbbc131869d00ae100c43385c70c2a32d21eec5ef05ca197c1a7c35b0bf60b5401488a70bc10cde35b89ce85cb0b9475443359dd2044c4ff42e5842e02ec1a4873110cd0ade4c383dd12e508a631187290fc611820c4c5ab08c203fe2ec88b2802b188c34a86970dce175c54c883301fe205c40887670fc216ac00a867b100a363c2f6811081ff1a5437380f502220c345b585a70bce08ec0828103039a04dc20781891eca1f5a00ac6970bae188c03785ab0b2219cc00a81c5026204dc07f81031702062419a830d066e003c16482a30c9e334416b8228831307142f3808f010e0a344a540158d2e175c31185ab0b2a239400a85a512720cbc34a86e7153220cc037810f031220bc44480bd0dda1dbc1a741898d2e175c31185ab0b2a16444728015077a169449c8add065e1a5437386b70bfa2b2c310880b1026205429480bd019e278c3cf87d1085e11a443583c10cd20adc172864f083a213c37886e91806057c6a081890af5107634a86e7096e12cc5c0848909160b242ac823b083910be1de8845129a1bac271842f096612dc24485588c430d1c2fe86b707de273c44d45fd86f60de45c6888f0bdb2dac207823d1231160e485889687df07ec24883471146390c44789b10dce1b8c452862307de02dc06c88050fb222440f2c38d03c90fbe4518347111e26c437188a50d3a188c2ed86e70922390c38485ed0a2233d4258847d07de132c2c145ed83f60a143e884091cfa225a2c1c409112d012610780488af326ac25a4147828e1cb41c8454588a6188222fc37d0aa502e61be80b88107148434e856503262a442bc8083057e0df438a43dd83260a8e1b78373001a02ea0f1c0470e49055627c886e81471fac006c2a30be2078c06b845f02aa028c04482a3016e00340f180d70be20f7462e87d70a46131423f8e8d0931078e2a283dd02aa028c044800d0b0621dc0f18023110d160e05187268a8b0f740aa80a3001a1a543498545110217b456f4545814615141518323061617c40aa8b110e1a1f4a2a2c3dd0be20a8c438888101ae1f4a1eec0a30e4e0034087815501462b7c34a419f8a46065e0d98ad31945028e2a28155032e003405189051b8a33341828c011196226c43881ed117206cc294869912e5028e3718545032e003418b80a3121e2584290819f143a17f4088419f8d3a08644ca890881471b8c0aa85f1033e15141ee82a3001a0c1446588710b061fdc05185a70ed602c22c1c0b70b061f4c6eb80a30b4e1b7a2c1c5210c461ec42908ca28a8b0f740aa8197001a21bc43e86e3110e0c1443883190d3a220443486230046176c43b8c9b098612521eec6e3032e0a8c06b83dd121e34cc60043dd832e0a8c63580d702aa003443885f10a8a3a1a0cbc2a302aa00341ee81970222101c4508a1d0be207b462e86e30b06289c74387f70a8b15143e9458390fa209c439888710d222042c1869d0bb6188c01182850d721ef440887e103fa318c26285650845065e1ee82a3016e055400686e30be231740cb8e87144e1aa43fb86470fad065e15185f118ba02dc0aa800d10fa221c0cb886687bb19dc1ee46df82220dd42a9467782aa0c2c33b83250426241a33bc00d167a0c2c371832504260d2c46144418dc6255a1eec10f0546055400680eb0be2320c3718b3d0fed0a8e193830b10023aec3e38c6b07ba20041968cb3064e0c2c3e984270d0a055400686770dc6110436681c505460ea233bc8030fee1516011845f92161f0a0aac545004e1b8c2f889e902aa1a5425686de82ab151400686e310a217c44f4802715ce1b3c40486430d0a1a0c34d862f0d5e039c19281550aca133422f82a31cc206cc1d18d0b0ed91516006867703da0864106819f004e27a42a28d331d861f4c213841d08521fd458b8899036614a434cc9db0fa20a1233bca1d092200340888a3d033e0c9478289e9004e0cb422f868b188a06cc49087f718d6130c35485291269168e10689aa8b07373c443454586160c8c40442a1935612c2006c4a109b613a426085a30542151437386930b46130427482a1001a17c44ab87c30dce214427484db17b2274434c42a18be20cb4193830b0541003634e86e709b6022427484c10b06151443b8995112e072c00645a38dce1a5426d84c109d2168c47f854518d60c9a2d1c5a31531160e2f88583064e32cc18587d28b071b9c18d86e70cee22d445e89510e6e1b6c2c18694916b1b9c16a454589861b9c2c18545177a19de109833b05de0ea44808b451b4515163738677031a1b9c4288a7b0d3214d42a2871290a31ab4428469995ce1b3c07586430c763cca33bc6e70112063453d8889118614bc40c45838be2130c3738089016e160c0db888718ba219c297877b0f5a204433b88811142272c0884677903202222c1c5a30d321b9c34985d7064a07b443882450be221ec04480b70b060ea446a834b12121fa447180a90b221a34164860d058d160e37386930bae0c940f6887110f602240e5858312020bac45a83a3059e0b4c16485910d021b3c471889f130e14bc33b48e38786307a2d1c6e7060a23242d18c18895f08341da4445888a1124257489d91a63a5a10ac3a9170a0b1417b4057842a015a0cfc19f00ad0a2e44e805684430a2c11042518516094246fc28b1a550b2e14582ca86bb0a2c1ae40258516009243cc87900ad) (ReplayFast.packedGroup 6 0x159436a40e3806213a40638245002a02ec27584c3092225444c382b708d20934071811106f2103c6f440c7802a02ec01884e909d6130c0228951117a11a42b28345161a261c126869d0a42038c1bc8d67018e20f2022c01509d612440f34031921600c4250403b80761c9441f4031802a00c4290849103ce1d744a8846909a205a430a862b001a02ec071844b14c6260c0888057008a05ec10f886c82f701140f187d282d3134423485210d3a32420a6cba100ad038e0d481c5150e015c3e589b3130500c668080150922079c4c34015837205340dc828d048a101420d85a5006200541f384e302f6341c071851101e2305423e85650996277473e4015802a062420281b9051a00c420d805702d204443548469128a218c2ee81fb0b4a0f9c2718b810aca132c22d83470fda243c05b846f026203c460a847d097a1eec3da89d50f3e1f2440f82b488df15940d48919039a15f411e85e70f921a244f1853a82d3015c20281b9051a00540c48031083605a41a385ed121d116e265827d8ebe1d943b189e30fa21e7c15a416988d217740fd82450c4e0ddc0b48412831309f40dc41698996159423483e70ff61fc43fc87670fbe1f440c48e7d0afa19ec0b48320883706e42718d010372138c00a85fb130d10160dc80151362102422040ad946e0d9c1af81a3015906e600a8979037210e450c41b9802a371437d8979051a043c4a6846f03ce1a544b984c309d207ec2b281b90cb6236c131851102222414151ce7d140a37820dcc9731262213c0128a4300ae0b2c1e081110d5206e2146c015051a3714758428f85de0ea2146c01504fa116c461414d804e02ea00ac69d002a130c27584e31baa13a44a684690aca079c4b98f450bb235944f585110a52193c02b81c5051a22e4037834510ba18642838b870466164474480bb105a106c43c817d07320534093428d802a13a4261869d09c613ac4a681e70aca11a47a28d650a52015c4b98931109e0a3405d800d01c20ab4735428d802a138c27484c30d3a13ac4a681e70aca11a47a28d650a52015c0e2851112e624c442786b7051a34d41bc8878851b0a346c34015802a1282018c6e7136100563ae8031002a044445c828f1262213c2fd89731e8a0a8c146849512990a8e34e872913061ae41bc80570a22071443c428d88d2176c0fd880b1022204c40a89e30fc21e7c3e88add048621ac1e082d718062d441c083a103520714146857a851f02ec006878d174225cc02b8e890a521a7c45c881312160b842ed879f10d6253200ac0311262213c00a80bb001a3a2445c82ad051d00563ae803111720054147c5fb12e5005615180310c46176c0fd82b1068e2d4c48280b712160052018c28f08b6101434e86230d72102440a89f30fa2175c01380bb0c5a0cbc30d81fb002a02dc07185fd006118b622d802701761a7420286230d7220543e884091cfa382c459461b9cfa22ca29dcd7505910a3e22d8405051e14ea0bdc0e302f612da202c5110c5a05ec146c52900ad05ee07181c51a0e04dc2588a3913e61014023806b011e021c353817b051a1bfa29dc69d0a761ae2147c45b0c56003405d86470a76260c14780568a7720543e88e7d05d210244a8428f8c56038c0e28d07026e186c29d8677008a0a3c4d584291c1e1f4a33bc6ff02f2015420480468c8f1444294805701c60714683861b99ea28e44d7817d0c36236437f462d8a2214a425b862181c6015a30dc9ab1245185e25385cc8c0b0f544a380d9091633ba2f7c377004a015a2e3c9190e4908c645f8235046220a22a1c54300ad01fe03f858a8a1f0b84315850e8b070dec29780cf0061156617081f50c5913de0e58056894718ac1be8b2080af015c451442f8dca216211bc61704ee0c4c787823705e60aaa20ec3d509c203945368604880701b430d43ef92262c121c5c2f307410dfe4d987df199218c46bc42e586b6129c6008a990f4602a44ad42d586fe1de42724263919224641c982eb0745015e1c582d5113e0fbc44d86930872225c02b888904c602ec0068df30e6e219c1f8834b111d098e17288a507161a4c21c889705aa227c1f7889b0786175c34a84c300ae22241a6886709d211a423f8565148634b428882631a390fbe1c5805711120fbc4d8840301750fbe1c589b110ce003418b82d500ae0fbc444438b85ca1b8c45242e58716227c2fd84170b720d6c17280bb001a18ac02b869d05d2226c1eec88b09fa202a174c2d50bf616e432f83dd05d1105e26084db10f6212a1c5c2e50176105c433890b112e0e2c3738023004e226a20bc10f00ae22242d282e5017600341f7c34b12c20c1419288d310761f5a1c5c05711120b9405d800d112620ac3498439112e0e2c433834b12c22314156800e87171a5439b80231c850b961c5889f00ae2224426869d05ca105c19785fd07de226c6468582882f015c4448347111d100e1a6886687c713a4250438b8b720e2c17243dd89460282172c2e510cd0cde373831a85cb015c1a6888884c71abc573863b0c86226202bc4cf07c6098c44b8057113e008c44d82e51d26219a172c05704c6225c44f8023113613dc01c426384c6102444d8af9167a219a131c5f3161a229202bc4cf00ae105c452405785ca0f7444d83370546224450e80bb06f217ec14585ef05ca0f7444d83370546224450e80bb06f2)) (q (ReplayFast.packedGroup 6 0xa3412684d90bae27f42f38475007a10441ea867e834b30bc2f340e995a2015a012c28d004a263412685d7048a176c4c283d50b9e01940f6861501d21a0c30381a5110a070c20f86b50a0a192c08884b5043202dc0f941c3978224b422a8cce834b019424884e1034a11145e040e9851a09342ed89850bae019430a85cf004a263434e824501d238540e18885083a14ac2068379155e202c4f18bcf068e193c48682b78baa1faa0e1c5cf06b609140e1868d0916256c66741c3994e2c2a053c1e11b8e029a074c35b07aa124421581a503861052012c28d049a12442eb85db130a0f541ad85cf00ca129c3c0863f1a0624ac01284891586262434680a7814e0c8c074428d849a175c54d424d9be208fc12282e8847f177c4aa423386e6044210fc297052201444b641f3900a14aa023c4e1008d079e29e805683c712bc2d184b283ab0c34788415b90b218f431b815a838f14fc562410b800e042c32a41b984d609bc388419b970201c20c4c5930c3e16aa0b8c35518f2099c4f7415b8a821374216413b85da0e82091c75b0f7d039e0738056804f230401388b9001a04ec08886a902460c2463d8325117a07b40ad88c306e605c20adc0271172048c63d88bd06120c9c05b832503da00340ad8b0c8247048c46186e3031206e40cd86928373062410e800c8337129c731418997c60c920b8cc8d1166125471a84c08247009c45c800d02760444354801510d2048c3e38bd90e8a015a09dc01510d2009c45c800d0246287409d87c7043a2f6419a805705ba230a09dc02711722a4c05b8a1d03da31ec45e813b001a1a4c0adc2d90f1504ee00a88690dc61b9c59e88c2804f00340918491004e21a409d8351115a056c37186e711860df459084091165056e09d830713d2124c19287c703be056c4618eb30d6239ea0adc49102760d44456802710d200341be85530db504ee0138869001a044409d82d705b60b8c4f4818903720e8c1d4817101ce015c3e38309064a07740cd88c30db63d94399815a8337066c0e381d509b6150412841c798322e120b8c00d022204ec16b81b9075206a41d1819b031222f44f4802710d21244091832d064e2a640f6868b06121b6c3498695076a175c26f84b5116614440b888c3004a246a0b8c37315aa05c20dcc00d0276062445e89e905c60b6c01388690dc61b9c46183731b0e205c39a815b1532155c455415b905e22bc05b80e700ae1f1c0d9852903ae03b209dc00d024604ec461837302b61b9c0c488bd1b0e204c204879f116626fc5ae418993d231ec3e3415b8276230c00683730d52102417488b3117a1a546b5846909b504ee01388690922003401286e300ae0ba468086db07e2130c26f8565036622ac4598ebf1bc1048e30a862b0c4e230c45e84a708a1038e3158a890aca1632024c01510d1011e18284030bcd01161ea859d009100d6351877510220d541ab86bf04ce050409d854480630f0c1908a5b0eca19e43818ba4802b00d43718015006200d407185a509222c4402380bb031a00340228695161a189c08884c30bae048c3ce8189124e056a0c4c6270786325c6f1412395320c1460081231d0a08720adc56508fe1aa46f0881d1046207c64087bd192e301c1e183cb0845011e01a8b11002a00c407185a5092206345c0815b008e249c0dc81890c9e071c35882cb06ba1eac0e282c9074a0b3c1c6823f06260bc20e3c015006200d40718b11008e056c49381b90312193c0fd8b81031a169408886a906d60bf414c8057038a0e941d4835d07020b141f982c915220bdc1cc8825011e0ce43b3891e8373098c70540478062005401a815b03f62c4424880e31bf237cc46d8111008e015c06781f30ece1fb2023c015006200d40ad80e31be6236c0888263162206340e283a7074a1f341c08457008e3b7c096415b962212440718df9161a06342d2878b08d20f0c23f85651a5a144429181e900ae0444064815b0f562b9c321871281c713a43708694808b00345d082ca806b0f8c01880350c46005434e888b102a1f4440887e10f5a202c4f187b50046148402280bb0922038c34b85d708721e2c76a88451bf207f4631856517da01a437680f681c7043c2618c0700d215944db82bf0da900d61f180150062038c01a4189898a15942ed8df30e721fbc3fc84bb0fa2314201ac3e3002a00d404982ef068a13ac0208b4b04ba08cc2e387f6806b242c46180150062011405d8b5707c6005401880450176218c4a288c312ae16b43c785db0786134440e87f10f9611a41fa8035021e17b40888c35187a15944bd417b858e096a0a6c1c700ad01161f1800d008a038e48589571be6031e04988c2808b00340c9837306fa05340884031802a124401884c309d613a4063800d008a079c4a8898708d2159434e85210c563592022c03109d20054063800d09d6130c371804512a211a423f8565031a22f44df82e102f6044407187c90fde2df439d867081c7159418b87b513c612f46f08bd101e2310c3ce4045808a00c2063c0c7048a005405d803109d213ac26180e30dc601144a88df108d215940bd81110192098c6f440c985fa1aa42b286b709222d9c1b5829900ae07143d583a9074a0fcc1c082c50dba01e46b3808b0a2203220bdc6e31dd207a446d86150a220b843388c110aed038e00a803109d612440f380e282d3) (ReplayFast.packedGroup 6 0x4bc45e88810dc6037c367825315320d2c48440df801a05dc097832511be22f444086850d5a0c9c1a58e11121220ec06f43258dc6003436686d30d0a0c9c0758253895a3402104c6cf1b3a05820bbc17706160c243e941dd946e015a0bbc6e3001a0c9c19280e101b6375c10481dd04a6079c167817502ee38441d283a91bca0fcc1628c190731094e192832701b6082445e86e301ce038444086b71d6634240de81c900f20d2c4848393030502c637186b7001a005422e8477082a13dc18786cf1d661a1458680b104a60c9223bc6e3001a117400a8477031a03aa23bc01511020c14586890906961f02237c30501d511762a084db04a1082610487d288b7259c22e823d1bed115e02e82ae88ab12943c18e0088a30384196444b930a17644aa44498a0e180c0144445802a263221fc7911231108e211827688630b74367442d8c4234e446844239dce028a20ec22f07d1106e1c18170882b13dc1d44101826204044a7807888270d6c3d14233846626321b5c11106d614aa202c7830bcd03ae192832711a603aa201c5651ca6345a1fcc5a1171d0a0e11e828287c708040678af106ee29f21eec1e704990f4e0e283a8877f0b3c36943a789ba18842a184b0872b16e4453864486cf185431583fd0b7d09de3108543096d09c613b827102ae0d9a1b1c1191eca0d3e0738e6a867f183432c433991a226aa0ddc305046a06ea19ac68d1c960d8a191c3e11a910b4657c839a82f30d6c2dc85850a0e17a416886590c062a720b0c1610aa903ae0b080ea81df0584077405d82c201720aec16102b9015e0bc805682ff05fc02b430f8a92015a178c54700ad0ba629b8056837b06f402b405580aa015a0bac17500ad05de0bb80568393072402b41c5838a015a16ec54f00ad035606a805681bb037402b40db81b6015a070c0e100ad016e02d805685b3153402b42cf8aa2015a0abc15700ad05460a88056829f053c02b415382a6015a10fc371043d05c61b8817081c70dcc071403586e600d207bc06901ed0b2e7208d8c810b0dc404242c7861e126a130c37104c10afe067872e80030804000422184420bba128c39504a10af61be82bc81370bbc46b401d803a026a15dc3b3174502062628080857313246d241258a4604920adc4a702b508de107823685530ddc2ac42938b720d3a146c5db082509fe2ed873881eb084c07a427186262362125c6f3077d08fe2cd8780843701bc52541cb8d5a072a0bec53502f9086600688b083b30ae40ec41f3849623520f0c0df125907561ad804313ed072e31b8e4e838719bc33584690c56255a0d3c54b11b9069606580bd0e21060e18287470a3a0cfa0bec6e517e5049606181b302dd029e0f08491024a029a0a3c43f08ed051667586ba825f00544c2412b8576051c1ab410b85fe09840a2806081eb0bbc15440b5825603d405a852a820f122426e85330961035e6a98056816b17c471e89de8147060c02b40259c0e2302003c007004a19fa03aca270be2028a012c007002a01d401280a1869a14aa012c015000e009403ac5db1101009600680071be200942eb8337161a176c4c389730d3a18ac65a4007804a001c3b88007047d018e043812c800f070c00384ef0386001c32681c3077500be23a8410800f070c01285d7000e018c32b89fd076a1ffc2ea802f0cb210ac306838480c7070c00385d7056e175c1ad88bb0386001c30186590fd600be1c9807500da069408540078622001c0e1802512ee0d6c031848d04e207543468111005e14144c681f3014202d444285e703a2139c01e8724816b11fc12284c916522f7c66740a1862211fc05a8103110a13245948057039605f2031c1c3000e175c012897706b6091403186f707a617942268449131a170c30a8e150d3a07cc10d843100ae1d1444281d109ce035c7a340638386028400385d7004a25dc1ad8009025e041c01786b30c0e2634088897f0cae07cc0f683bd07ee0fe448081a70e4a25dc44280630992323c5ef852a834f1cf413f806392ee22140318293195d041e2eb835b001204bc18881c3004a09143468e4b015202bc0838a991a06195c4bf83bd051a10344b185cd05361dac37281790aa904be11e85c90b31041e1ad81c30bae00944bb898d03e60c4434680af015202841228901020e32ac2e1852b07ee0fe409784f0820f070c1ad802506221a34725810681430c440e185d7004a0d6c12285070b0a08f405086c5077a0f4c21586030c1e18344bf868d1c9602a41468107834e15c40358106834f00944bb898d03e62404188868d015e086423a840b034e01e2146c97708fe0d6c54c840d040a17341cf86e50a2204442628565092e1aa42fa87a884330c4434680a9004a25dc122898d03e6240410c858709ce13c413fca990a5509360be805684330c4401282450ab62a64295840d069a05e444280550bcd070e00a80250bae0cdc0e1887d0aca13345868979043200e4006856f00ae3d9440689c08433009400a861083870cdc00a835b038607cc42d888683e7148434e85d7098a159427e87c9101615dc331888a83870cdc00a85d7069a02ec58681c30696243c41d87f717b2338c02b41c3801a0d6c2eb869d0c560f720acc27f02b10096146824d0bae091401284d9038622142ed89851e4a1c5c66741c3851a070c12685db130a107432641c3804a)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c12282ad02220c2418e895d16d60e342d3823b047a0e845ef82f7011632dc02b431d92ee014c18e831392ee3bac02942d187d21962029c85f1282038427b80710d3a000c313852b04020de439488171022204c3b3875b0fc21e7c16882e10bb607f46318c85049e09fc1568a47052210dc329807d00a609cc3a5870a85a314ac46087c508f20bec4ac848681c3038420480e100e2000c1688245002a0c4c295849509860da42288931109e0ab40888a1d043a20ec1e944518006176c34e862719360f4e1a5895c86d3000c413887310fa0ab4290865d08fe39ac3d68b0686270de40c9822285a30384024c049002a0e6c0134221822239ac50e80db16d104ae2b1812a80930b4401c804881c301c4001894110be0384248822104a70ab4088831304a614aa189c245062613c2110c0e10246096401c40e180e21adc2b9885f12821a74001862712ee1484445880b1022204c40a89e30fc21e7c3e880e103f2176c1278cc918c60da413f818908ce19e43298a4916a20e04110888509a622dc61880f6844307141d240e188e6000c31380710d3a25dc44588150fa220443d6880b0f6a1adc2b980e1198a2212070c8c1038a038422883d304423bb2239c071080325dc1efcd910a5501c6038833700e213dc4c686e5061e08443678eb30aba11cc0d5c44d00fd01c60388409035601c40738a9912ba3bac18ec24506122fba0d5c071081214ac03881ab048a13c424883138982381a0d5c0390247230444281c508ed01c603881ab002a048c01382f508722c341a5895d153220ec62342f5830e221a091c5f3147e2c3409141ab80e23bac1228309110a0d2c4ae8a9910762f7a091cc4717b60c9a038c03900e1047e0ce88b880e314ac0388049023e221c27c83fa823f01c4001811f00920b8429582010c4e00540e2898d12ee15947298347121a06ac175812d0206048c1b5838d1df9048e0e2812d01e22aac3df875b02461ac475e839e85d700542594123838a04b419280f100962aac0918296835714ac10080b71c120794424836b01e206aa08fc5db009301244604071862614ac1f3824505ea28ac001820100de00540e2804110be26344bb87c51ca611fc17d856500e2047c19082eb06d5047e2b280030402189c05b80bf01a204b40788a37155609343db87b513aa14443ef84010f92207c08f84a085eb0bd4189c885033a221a17ac0030bae0914295820107ce189c0378015038a01044c689770f8a0bec2b284c508fe01c41ef836b063a0bae35882eb025a03c451b8aab049a1edc2888cf285d707145508e090ffa0c4c17a82ea87bf131419080b7025a03c451b8aab049a015c3df87b50a22012c3ad87c90aee199c14b4071898a15944a081c50ebe1d943da87d11a922aac62883df01e212ec096864f00e23822271c531078238e435f435986e20bfc1c1822b06b231d20dcc371037208aa26fcb6b152608ec31a44d99bc204421acc5ff06b10e8e1d183a90392102a200c51f0c661002266c631019e28bc4dc8d8e898325dc31081c5142604dc259c03d0241023e056808e84330cb44f48218896326cc3ef8f3e840f081c77f44af801a009c653888c895b28ac6c944a585de0f4a250c7010b5507de0f381f686130384193832d0612087224dc8b900de241224bc09d09fd124e0208a2b142625c43368861087d122e06d842888fb3b8443b4479807e091a01dc06f039a00ea23bc62112e106560ca8567155510061e4891682eb190c0ba4391834e1b34688817486871b3458e86ce867b26940b5409780f237dc04b41d3867a36841a1407f861e028c03f817e835706dc55541638d9a36743018648823b38ec6ce864881e7074c26e803a81db08bc31a40358c620bfc35180c30a5e00d435f87ad1016205c40a877301e61cd41aa8357035609ac137826701da05c41c8816307921bb424f8203023a1be2097c12f10ee02e46c0867318450e660fd85db0c46160a16ac20910dd0b060068075110906de3df82c10f6d06861008830825f14bc1be82bd0cea04ba0bac63b0e2504be31883c308f2369a07fc1b7110d03064d986c113661f7c6bd86b90c3a0f2435086a305a902c60018df101fd000e4c280030732261c05888f101820dec00a8553110103064c28337130a000c05888f1025e05d40378881018225441cc89870d3a0dec37386db173625ca098c6e71239000e058812f02ea000c0378130800705d4097898509ee1b9c001412f816223c44848349025d04c601c8880825f04bc44040ab8a8613743108277084604dc098824d080202ac0d085868847150c26e862108450e661cc86e313090a761c0840b00f60a7473a4271862609c21ccc175031a26120bac8bd016223c4097834d1101023e0e2893f074a0b1417b808f025a03540ba8de50851084618786d2822f1ac475981171c7505de464821102ed0c960e280a3025a015c0f386fe810f0744205838d010e015c05182e90b022e62058c0b113090b6616c805b01450bae4eb814f00f1094e0738a92841323240de81c908f61d020bbc3a3074a0bac48040df83a6349a058c00d0162005406f8c011076234c3e940df802a220448480b1069622f2058ca3f0fa604bc440800d0162261c315830b13d20c9c4b980db06fa36b2058c6e3031a04bc0bb80b10dc6003419288df01be03ac342820881bf) (ReplayFast.packedGroup 6 0x6aa01ac01b12aa1f14016898d0922112c42f89410006189c29582010bde00e401a80530b6216ac56e83c1078e19cc33c85950aca132c03385170e0206940db80fa80cf132c2b280491cfa1f243da83310979014e4aa844b10be25043ee87e50fc2278c3e887f309960ad2024ca91140a39f201ac02d131a0b7401f88c1003622140e28621049a028c51b8ee7193a12d43418bc900bd00b600d89550896217c4a080030c4e25dc016869d004600cc2958035048a07e417089c3055a17dc64687dd0fc204441be89e310221fcc27b86290d72093c13f88070a221464236864f198e13d40c2856d009224345b5838d0baa08f41d08bdf00f2022c05140498c162d4201ac003003625544bb802d0d3a112c01a84c7057900d60168003003625544bb869d1e7600ce1008379191900b64bb801b12aa000c4c6802d048a37cc2fb86e5006614ac01a890d1802060c46980f9056d00d6001801b12aa37cc122832f17de1b9407581170b7500ce00d8955000625dc0168df3131a0d3407f81a10006006c4aa8df303a21b941a3890d078a0e941d4840b012a022c03f402d931a000c00d895512ee0f0c225885f1282189c46087c5005a1b9401a83171dd63a0c06f833b09aa089c1c08c9702221dd435482ff06e209841aa826f0092106c0d882e3006611b438740498a5a119421d40358dca00fc3e288c112ee006c4aa80030a5608043dc82fb0fba1f9c3b98767048e0744094811106d61aa41c1832106ae02dc0678139061e0932016c97700362554001802d062e3bac64c8e82805b25dc00d895509a211a43e280030786112c313852b00721ee417d88850fca1f841f181c50f2a1fcc1fa867100560b5c1d084ed007e1c9409a81a30219006e00d84090059006e01680530006189c01a869d06fa1ca440588171022204c40a89e30eb61d243f0879f0fa210e402481f905c2176c65c82df1992318c642827f052224e421b85b108c616443278653077a1e4c28382250492006c01582ad082209cc261887b0e9a14a452480f6809300b419b80490059013622f887c806b00b401a8336808f37140444035805a014c21c8015161a25e46718886805b014c1f380030c4e250442f80470d3a0df439488171022204c3ad87e10f3e00b4248803503f20b842ed82ad18c609fc6df8291190a16c421b8653009e1d4a01ac02d04b2011c46087c5007e00b4248869d0006014c1be8729102e1d9c295824705f62564249402d808e1a74001805306fa1ca4409879f10221f8440b875b1016217c4a083e70c4e25dc01681f905c2176c1568cb905be07f4631827f052210dc0c4865304e61d3c3a886f10f2e019c20c8143189a11c2016c053008e25dc34e800311821f1402680710a56021405c8884802f030c297869d00060df439488170e6a202c3b988110706042c01a826104060f2c0168016810b28ac0e884e700821c943f58cbb04bd01c617d84cc809b25dc0238e3100a5011e026808500e2243454c8047107618d2066c30716322fba038c07117de01340428071048a22746528b18810b26340268071048a014c04286e502fa033408886b1060e3acc71d811d12a63c7c035872302ba234c19540cd931a0214026807100a60914066890d06a203ac5f740f982c60b4c356865881d71b940e882150b7503363728305039e03aa042c04d00e20914029808502220c1c066890d153203ac0f28e3c819b01340428111060e2634358800300e207e4313897700a6148c2ed894107ce0d2c4428a1d152602dc71e8e5308fe100c0ef87b309320f841b0881d0f5e1e141c08d410679021600180710c4e25dc0298523009a176c1228085121a300454c88d3016e3bf41c08e5301f22f42042c6a900e225dc029852310be25041c185651ca637840998ce5104a03340da8777010904ce00185db0c4e394c6f080f98f662072026c98d01f216bc1f3805310be01c429580f909220d1c48683770006176c17081f9131a189c02681110d620e7c13282910eae1d543f080990fe2318c12180cb017a0a3423386ea809b14ac12284f100a6250442f8347121a1384175804d00a302dc09b81cd024101362b282fd0d520ddc00185db05c207e431380990fda28a43ba87f30eae207c3b3804f00a201347918061100e0a4461a85b706a6145c242871a81f3014c295837700e20b8400181f9131a189c4bb80cf01321d5c1488265068e243407c80531282217c06780030c4e07e41bb82e101321d5c14b804f05220b7c15487750d520bf43f6826704de09ac030876707ca0e1c2db84810a3615ac38d40f982221ac41cf4099933a3d42038c07104b201c44c685af0a561f141a488c10f8a14ac029837714560bec0018201092200fc44284e10082124c05b80d91dfe0c843fe822f0ebe218417685eb13c606fc0c58de1026a044451b81a306bd01c63e288c1131a217c4a0805307ce000c4bb8071062e3a0c0618ce30dca0cec1c0811702221aa417f837108fe132407c81330f52328c65784350a360f2c71780990e0239240dc41338ed21dcc3da8d9904560c0c25f8267026501c601f88c100a601c412381d101c3139c02084870e4a03ba038c0030a56014c1bb87c505f6080414c897680a7038419b80710006250442f80530922094c029803f0246043c12c824680a7217c4a080e109ee01c4001897700a6)) (q (ReplayFast.packedGroup 6 0xd642283cd08e202fc3d3401f80621a7400180170bb6007c01a805308d232e41be895d00621a7400180170bb6014c2348cb906e6044401a8245008d014e01a801f002e000c01882450036211449388ff055a0444023ca1d16d608ec10e403580621a7400180170bb600b400d852b06f200e465c8469002a21da00fc031002e00b400d83470a56007c00a836310261e7c2878066803f000c00b85db00620d1c295869d048a007c2348023069632e443e837d0611007e00180170bb600c41a3852b0d3a1adc17081f9048a006c3138845124e253400f82ad11160a141bf81111016204438187f1103a2a4c3f08255038602dc66481fd18c6194c33c86c3192a05ac3768877189a04fc18440318006005c2ed82e103f2091401680350dce00c4038852b002a1a5407f84db008e02e401b89c30fce1d24124822500a6243c1828c190e0e234c6554053805a01c429580350dce005c34a84db008e000c05c89c30fca1c0c00a80ff10ea014a05cc02d006a006c3738017048a01c4295869509b60054018895711fe11bc029408f869a13e203fc3470a5501c601a8017005a0d3404740358006005c2ed82e103f200b40188035002a01c4234828d0fde1fec4f1874900fe221c4878037049208943a38b6b07022f44088407f8006005c234828d0ff61d243f789e3005a00542ed82e103f2006c3718b8106ba061c01b8249044a0b2432781630d362f3a038c02d002a00d40188017048a006c1f888fe806b00c40168015006a01a601c8886806b00e40aa4031802e00b4018852b002a00d2033c34b10ed00d61a582f480630d1c00bc02d0062009c26780350062009c016801b002e00541b1880b102a278c3e8806700d211a43ae83450986197c0dd886f0e0a2572034c8ff060a206c4664067800600d4018802d002e0d8c409879f10221f84013801b0c4e2e0403385d908d219a41a2885d0c9e141c2c886810d120fbc2d54067802a21dc071845f069d005e01a8031004e00b400d8003002e008c033849b15be1d72033c003006a005c011884f126211a42ec8031004e189c033887d035e14a428a852504421a741b98a89164a30ec2b482e3198d019e0188027000600d400b80231d11005e01a869d0d6e00c4013801b0006189c4a6801f1116202c40888150f6a1eb43e8801711fe01bc6628876802f000c31380350d3a222c40a87d110221eb440589e30036249c4228031004e00b43ae84c300d2019c43b8ca11ae2005c0888a1d152607b405b8d3716623a9c79a83cb198e2e4c03886790c0101c6134826d0ef9005e00186270d3a222c40a87d11942202c4f1877306e62a2417f8017070604aa033c4c3021e020a01ac02d0062009c2678031004e00b401a818d0dc63c2a01ac031005a011c0188027005a006c019c18d0dc6024a018c02d0036000c29580310d3a00d437386db0dce01c40198eb0806b00b400180310d3a14ac1bc801b0c4e005401a80670bb211a44168c3b00721644327886f13ea21a2033c03910ed00d600186270a5608041bc8aaf10221f8449c801b065e00e423e88270bb2019a018c02d006200d426d86e708ba00b447588c2806b00b4018801b00fe00d4461890f01230d14002c2350cbe086c002407f805a0054295832f1b6200d601680150dc606340424031805a14ac01886e71d5a00b4373801b0006014c01a818d034222e2018c0910a5600b400d80030dc600c401a818d11721ee452a8af2806b1b8c0384031805a1b8c018801b0a5600d4001862700fe11a40c688b911561ee43f087f30ce20b5c1d140318a5600c40168349011f005407f4053805a1b9c27b830f042207a436786ad00a61922018c52b05f6000c016803100fe02441f1811e806300b4048819d011e20bc0184091803600b40638978811f00b419786e30d623ba40f4819d023a18240478085807221a2018c02d006225140ce88ae806314ac1b5807f02220e0c35482fb003600b401a8003040200e404289790f7213443ee80310ee6278c05f80d110a60c0c1ab8d410ddd021601681110dc6067445c80c910d101fe016801b088201c60c688b2806b000c2ec8575016100b6001894110be00b401a8071055a044403f852b010a137c4864085800600d4038885f12820ab4088807f0a560334016407f806a000c03882e1048a006c2258379105a376c2c8864f07d901c6016825900e200d446087c5007e000c016801b12aa112c42f89410c4e14ac123820106f20bec26e82b1155e363c4058811016e1dcc4f187e1108216c41de83c1078e09dc25b889506b214cc29f8111178223cc1138f0d1dde1fac345828080e300d43e2802d00362554225885f1282019c12c852a80cf11a434e80030c4e08041bc882d05f62abc1588d6b0cf2164c2ca880b1022363c16d82e313c61f8436185b107820f1c52484f50dda145424b4035805a006c4c6803500ce1b942a080710dfa1b3c36982510c921a143418f5f09ba0784442834b121a3cac6004071805a263403385410dca00d41228ccf01fe137412840678006189c00d895508d2112c01a82e10ce21fc43ef87ef048a17dc0fc84610b2219cc33c8565099617d201ac02d131a006c00188c10f8a00fc12c852b006a080412385410dca0bec24885ef03a21374094858f0b1204442af8067064202dc04840678ebe278c12040539612) (ReplayFast.packedGroup 6 0x1c442f8941004a26344428e07072e04441a38c35187a268c3548003000211fc2b28c8109321b5400e8db4804b12440008e530002009428f851300462634442801109220b0429580711c0e0e5c088881d187a30d43f887cb0e86000c2ed81c5154a217c4a0829d07420b5c23d8807110616dc1128e9904910096011801109220b04295800100e2381c24880011ca6008c4c6888500220e5c0888001103a30f461a87cb10be05a2011c011006a009400680bb069a000c01a8011004a003405d81fb00021a7402380230c4621dc445880b10221f8423084390b2213f2023c015004b00944428b3d000100d6248801f0001009600086b7002201d4295802506f60dbc0e2857302e60442012c1930003009400089770dce3ac4000802512ee00d443e8011001a0d3405d403580020094019c01512ed00960088025006600d407f84cf001a022c6f5403580660044012800d0176000c34e80350c46011c067852f06f628bc40887ad0fc2127402d8131057221da02dc025006a004401980470a5e000c00680bb019e188c34e8a2f10221eb43f0849d0dce0c6c45940478dce003427b8209051e37ac434403580660044012800d01761b9c0018347069a0e6416a4033802a00960088025006600d44c684f103820a1a019c02500221a7402387c5118200fc177824700663aec10980b700b60254297811106ea1afc40588170ee61cd4115826501ea0aac025844d02de01740d4806d00d60ee202dc047004a00fc7758246808f1a7435b8025110a0b343a28025110a0d2c4868245199e02ac04c40258022074403a852b008e263437288c901360092023c01100ea14ac023837b0a5e033c05c88c105de1f1417d869d00061ca440b88110ece1eb43f08321093a07b42568954808f004403a852b0172230435b8003059a016c08880b51022011c7678954808f0104273804680b70744460883d05de00fc02d82271c1201540ee8c9c8173004403a852b03a2381c207811106de2a9434e86b70006211c64680b712aa0bac39e40999282221434e86b70022000c18b82cd0bb61ae406088110f6e026417882e9178217e426480030f5a1f8405c85db18c607f442f89411ae2325c37a83c909ca12042b582ca8173135465f40ab8022144404cc30509ee20ec5ef80a3049a01542058bea812b00444608095080e14aa04ac3491109022e3738176806b14ac006898d0dca214426b8bf08067188c001401785de12b2000c011006a13740e880010a86188400b80aa800300d400a81d109ba000400880330d3a0044045852b06f6005442f8941154a000c3118d870452202c408867b0b2a381c3b989e30132103c06580bd022204843788c3510a601ec0af408b81ca289c0f1832c806b000400880350a5600341608459010b003454c85f10c6900d600082450b1a13c2018cae71a221e62000c001006200d2037c0d902060a2200bc9af04e2005a01ac00110d200444608085011202ec1a488aa800300040458041002a00440e88487006a3bfa019c0951319005e25b824d02a60ed2000c08b002a112c26e801100060744019801701360b344a0885f0f8a25544c6852b05f61a741bd8d87101620443b989e30fc201bc0888383045630d443f86a5027a0504000884709c616ac065870080df00440e8806f107a03cc113409b8dca0a3a04ac6e50db615045f8408b8022021404484cf048d0226006825880b709c441a86b50d66016c5e040858b1a00fa03bc0dd0fd100ce0a68422803f007c0198027010900ce038801f002200cc006807700fb00e443e40778022003401c831880e3007c00880711182009c46188b910d214ac371806710a20d0c3578175077e1c4a038c033033a25e404980330022003400f86650a55019e0d9808080a70b3c0fb4033802200cc257852a8067007c223402d869214aa00fc031002a007c00882ef0d6e01d42958573094a00ae3ea8e72803f004403a852b0006007c016802b118220bc46188b90dc60f0c46d8263022223e445586a9070611fc2b28de100922f8440e851313461e6c2d48aec805700ac0f58976805700b41f38033000600b400f801100ea14ac01585231d1a2bca015c46907ce112c008800307860bbc0e283a10702014c08886a909da2a440238823005635ba029c1c50952089c1c78e0900aa026c0a380a2808f071409b8e09006b08bc407402d805a00c600a88c0805b00b42ba8954805b004403a852b005a0bbc00f8041145600545a5825d087e1f1411287eb05f615941d08381006203c407e812d01aa02044db8d19036a1ea401089e31a9500c603b8332805b25dc4bc822d1299007e6fc84c512ee25e411688b8803711044aa4017897203943458c148023000c313801b005a005c12281f90bb600c434e801f0dce004429580150d2a1b6c2618089025e13dc20a83a507e60b1417b808b012a00d4646881906e61444088817f0b16055c2b84035805a0044295801f0dce000c00a801700621b6c044801b03f2189c2ed8695098604bc27b83a5070210545c0869d05c2211449382ad022239ac6108a1d118a036c32781f3024e0b22008c02d003e1b9c00b800300621a742ed82e103f2006c313882d06f20d1c33d83b30b2a2abc6df8cb91e960ac436d83211022204c219807d0e8600443f087a5006a1ee41f5884f120a092415682251205))) (q (q (ReplayFast.packedGroup 6 0x27ec000409597f60002048c7610001023e1738000811731ec00040899a060002042cbe9000101fe001871e80ef000c2cb407580061c72038c5d300010176538800080a7170c000405184160002023c003079d00ce320800080630f5c000402d8b7a0002012c5c50001008e10b8000803f0f54000401d980200044f484828037196416440058a56001444280e50002289c1614017800218141d389ab170208bc08a400588b20012008c62b06fa2aba002c001021e14ac46085b5042e329c2e7832901da271a001c5a50003004400e80011262250400186e300363444428800b00a5000e000801d1262250400a88730022003405d802d00610006008801d000625dc00680bb0002007c1a680328007005c0118011010a14ac0288015011e005c0288005081200540018011010a14ac01181fb004a000402e8877008e188c29484b104e901460018011002e0214295802303f60914012800110be017444285ed02220db417e85db0aca01444aa84cb00e20c8403a88230fa2393203acb810bee1aa40008011179e2f44327838107da095c344823d0bce24641c540718002132c13e802480a30044042852b000600942f6811105fa0db401181fb003a284c1758071104a1d9c028832080e300441758925000217b4280811080bb005c00880850a5600b61a68023807e005400880850a5601d420488691166008c46186e300363444428871280470094000800306f63d0a00bc01d002e00444bb800d017624140008347003d006e00886431ad9005e02e8001002e00e4011401780ba14ac1a3805d0a5601c400b80150692011c0ce8868802f0174295802500ee04441c1836d0d5201c417d8001118200b444285651bc2209441187770fa20d5c00b801b0092132c0b2876c802f00740088493040e005a03bc05d0a5601c403b801500fe0d24443407f80221b8c358819d072101de008805d0a5601c4012801d1182263417784a90d62069c01688851dfe124c1ed8ac3119e2f0413d80ad193a115a016c05d005901c601280010d3a14a44c1880b102a278c3e88347069201c444288c109b20044177801d000212a477f849312aa132c4cb4071800200542048e7d10ed0176008800d121a0b0402dc34b04b1014e00483aa8063004400680bb11f60bec439800107660ec41d789450d3a1e6c3db8992804b004402d802500e2014a012c05b004a004402982dd00ba0d2c48686e30061006e00d88b3031a255203acd55012101c604280250072000202dc02500b6000400e801112ee003401c405b80ba016c0128011010a028202ec0250002007c00880890071001620485d7000a02c202dc025021e004402d8071011214ac6d8802500b601c403a890d1156000c31180010d3a10243ae834511fe130c32f84690bb221742b2807713d6193c28385910d0e017203ac0250022016c0388089005901c6012805b002201c429580e7043101c61a6802480b7007400089050696007a012c02500b613e4038805280b7009402d8075110e2214204807f012221a203fc0030c460044160852b03f601fc05b88050f0d01fe442840910ee0044104807f037a07241ce81ef03a501fe00084690006188c34e85651076132c6b2851101463b9c2bc40758022000410480150ae5016e00e8033806621f2012c05b004901c616e8011038a188405180711dce2b0c25a8683067101c631082dd09c2060421682a080b7008c029805b110a1b8c317843080b7014c16e8011058214ac0e28621002a028c16c855d0da2233c14f82a7054a2b0c46383470245014e35b801d002225dc6e2865b10a2014a012c0250002000c00f80470d3a016c4428869068a1024311875d0cbe21dc261885d08d217642b289eb0c9e141c2c8868700ba03743fa405d8006188c000869d08d2359428884b5077a3b9c74580a30b661f9202dc0110002005446080358ae61292012c01100460b0403f4023921a0054437401d8002004400e800d017600d429180cf032e00740088023004a1b8c13184f88047004400e800d017600d40008491004601c400181fb00b6044447c871880b7124400e80250dc6004400680bb0002008c03888db07f500d60008491004601c4008801d001a02ec1a68011003a00d410486e30049011e2228886806b0004248802300e2004400e800d01760d340008491004601c400185db0022007400680bb03f6009401a8351008e0eb41d989111685011e02380110922007401280350dc6000400680bb004601c4001886f1072071458883a511fe0e042d68836808f004400e800d017612440008023068e01c201ac6e310a204445e388db0d1d009600e8023002a221a00ec01d004a030c0cf8000804b00740008491004601c41228011004a333c6008a99041a2f7a012c0010922008c0388459003b0044160852b003a0004248802300e22a94442898d004a0e5c3908110804b008c00882c10a5600042488e0700e10076442849100220b042958001004601c4552898d10be25040018e07072e04442ed80250fbe16b456e8e53003a144c363816b0f0a00d441187bd0646000201ac88510be000461a8c3d08a601ec090401d80220b0429580010922008c0388941004a22144c68e07072e04441a3803510461ef43e8819513461aa4001800108fe15945558c81003a126201ac011058214ac00084910046) (ReplayFast.packedGroup 6 0x86021890d0a560bec000897707ce0084088836b0d520e0c23f8de1104a207441187770f361ef411583031a9209bc1f0878900ed00861f380430a560044486800112ee091c1a388c1098a15940158081136e34640d681b50f5200844f183891a9500ae020812901d603dc06e800112ee0714550802b0a221b24072808f1c120ef409680f1087900ae0428bc1022600ac08a811a808714ac008890d027a00e200ec00101d6039c22180b0802300440008977131a00744c68193167a08cc0b58884806b143c31589ec803b00044bb8b3d05810046330800112ee263429080eb048a03cc01a815d0046004477580530222007430a83bd0d460dd444286bf09a6030c40887ad1b9900ee12680a30272012c56d40358a5600044bb898d0d3a091c01a80cf06f62cfa01ac98d000225dc6c88034806f31ac08f4033876e215a018c033017d00b602e8a3f00460c2c1da80c08057017c03c815102fd007e14d8168803b000407580fd014a008c11783b500a5004601180ec801701fc11c400782a610a2002c001028e0bbc0958f31056500060088015000a042c003802d011210bc002800700622554005810b170200b40448469099603ac2b2801d02221aa400f8511000224ac5038049004a193c1c08e9d006d007e002810b000e00b404486d0803b001c008838d002d001e0088005003a001c00f852b13422434372815b170200ac01c401d825e0042003c52b121a001c01c80050112010c00f852b05f625544a0885f001603cc07380950bf200742b284cb02221aa41c18de10092209441185270eee1f442358170800f14ac486800700730d1c4604007803e2e0421580df1376001a01bc61305060b22016c10b091227940868311084d007e0088155003d00ae079842b084e03fc117805102f5007e00580050022007c27080dd019a03dc07c86d9063d007607580f30216004407286d1005a14e425583b5012a00ec18a81588017001400e89fd0016043200ec005027e01940858123085e14444868955003a0a8c088401d800a048c2a58539027e042c099801102c61fac06c88fd1086002423d8227073a09ec15780ad00c5005e4fe850a800f03cc008815501d60662002c0170022043c248885f1282263401f80050d3a00741bc81f5000e01bc77e87eb07020e340eb811105fa18ac170887f100a291c04e816701a5001e01f80070d3a004465c846308d2255400f84e101ba0bac208401d8022005c075801d00de27f409087eb00da011400dc23b024e09e45c0801a803b263400b80110d3a001400e85731016205410489e30fa214a473e895509c2037417582c7124a113a00ec57313060822008c011021600ac06380eb033a00743718691031e215c2f4858501320fe2008c02b002202ec00e803910de00dc048805b868e21a201bc02b002200e4443869d0176031c17c80eb006e18ac1bc8aaf1016197c4f188e8806f00ac06580c7003a03ac02d8036803b031c07586930cbe1a5c2838029003a10ac301817701721e0c05e4091818e03ac0c6865f08921a5a01cc02b018e004401c82f880b7031c0a3865f029100de32f88568023031c00886970cbe03ec00e8174801712244d580910476049c13c800a805700ac01b810b09f2055c0a68cce8087042c16e86d0806f00ac197800514ce1f12018c01f00ca033404484891586029c086402b910a243402d8246802f263401b800501d6243401584dd03a2381c46080f302f2005c1bd8aaf1016278c02180b50c9e31d4088803100a2045477f89ab11fa041c479817300f217245e0403181e603ac07680530c0600c432540b582aa03cc0cd87eb1dfe23cc0804043828e03ac07982ef0086096c083822f1dfd00ae34e8037000a03ac70388c101e605e4015814706f22abc40589e31aea02d2015c0eb01e615cc0768053006200ac3258603016b03ac0798155033100ae25282ef0055010e02980b5012900de143800581d6001405d80c700221a5c18280fb0cbe00743464011818e197c0a4802302dd00164c680050a560c1458c8885107618d465581ed0021007607585850a0e08f419f4011803a0c1408f82e10c56001c074837d0022334c0c088170c9e010c3a4816512aa089401b824883030c1408f845f01d1000622a800082f30d9c0004177872a00020bac413000105ce0e3800082b7056c000416f82f200020b5cec5000105a60e5800082cb07540004163846e00020afc4170001057678b800082af08c400041558c0a00020a6c2e50001000e00182ba82930a4c0004045808a00020a3c3fd0001050e1458000828319f4000413f8c7e000209ec8a9000104ce102800082633854000412f87760002095c5c10001049e10780008247185c000411f90e2000208ec5610001045e4ff8000822b385c000410d82920002032c0650001042e253800082071b5c00040ff931e0002052c0a5000103f6477800081f7260400040f9847e0002021c043000103de37b800081eb216c00040f38b6a0002076c509000103ae1ad800081cf195c000408d811a0002072c5d10001038e2f1800081bf045400040dd8b3e0002066c5cf0001032e2f080008193215400040c78b720002060c865000101ce0398000817f179400040bd9c02000205cccd9000102d631c80008163356c00040ab9cae0002050cbb30001026e67c80008133)) (q (ReplayFast.packedGroup 6 0x31c003869702be001448580090a46002c66f88868017000c718800c8013000c003890b018e1a5c0af800d000a00040268978800f000c063800101d61a4c34b8009001e000c06386970986057c05d800500022f0c00580690a46000c4c18007102207b43d68073077a3732005c00100f9002600180c70d2e130c0af80bb000a000400a8011178607b40048523000e019c443400786f60ffa002c00b000a000c06386930d2e03ac54c808b002e122c00c40058006031c00080eb0d261a5c0028007001f375428380290842180c0584007800a000c06386930dce000456f8696800b000c06386930dce02ec00a80050012364403440058006002c00a80c70d261b9c05d8031000e001400780c500d1001600180c70d2e1a4c075838d000a20841e88028800f000c00a80068023000c06380108017002c00d8003018e0004075808b011a005c01180328037002c00180c701d61c9c0458697002e10a400cc3b70051005e18580db064d002e0018001002e002c373818d0239005e00a80028017000c05d800b002e00641ef888700360d34461401b8126000a00cc001000602ec482834910f9005e00580030002050c064400b800602ec005839b0005001e00380ba802301cc0a483f70d2d002e125805b10dd002600180078002088a001c003001205340088111131a00240018305023e002c1be800712aa00fc4a0885f0d3a0064090801700f60e0431582e10bbe2abc65c8cd11016119432986510ee6278c0b886ab154d001e0018009001626340038019931a1a740048003060a047c005837d000225dc442862b057100460048003071a169c7818efc8017300454c80db01550026004801b0016000c01f800100a225dc29580cf06ee0b840fa810b1282217c372802102220bf43f6875f0ec61dcc3ac80110d9618540448a2905be13cc0278061070e087a008c52b000600fc00481f50002006c005801112aa01444bb80cf004204443f687650e0614443bd4011800600fc005852b069a00bc442400b8a56000c01f800903ea006c0008977004204441b582fd0532006c2958009000600fc0fa82e100560084088836b038a1aa400589550bbe11a4008851100720e04024401185fa042c36886150ce21fbc3fd87730ece1d6c470803a8017000c00d802b00420444354852b05fa00241b5803f03ea0004122897701d6037400584fd0ebe0c8405b89fd0039002600d8045003604fc0018001024600ac2f6800913fa0484086806d05e6004421080590fb5002609180030032386416780090282007a00dc98d0a56006c1bc803712aa00044bb8e370a56263401b801b06f2000c01f81f512aa00044bb885f004a0e041c6840b022201ec34e82fd0c56177c1708aaf197230844028a471016119432980d10ee6278c4298624804b14ac01c8024803700b401b8955131a14ac000800312ee00ac2f6811106de006c06780030bda04443518001173625da00dc00301d6082401c840b0726015401e8e0913fa006a01ec1d1010e028c2c081368073005c00140378056263401b8039005f000c17584e703a204d4082872501ba00f434285e700da00bc1da833f0ba900f6273800305d60744392873d000203bc00182eb0e7a03740008e0913fa04842ea838500da327a01cc001080100be2738df7005e01e201bc02b005a000c4fe84e700020bac2f381d1026e1c94036806b05e611d40778055012d00b6015898d0a5600044bb80030bda0422015c52b004b2214001834d007d0086085800101d60c341c68334803f04fc00080eb07b2009200ec1c5000204342478e4b07b9006606e813f072e039c0718405024e0ed402a803d01aa0c92004c123059e079c09f801d02660004188800907b2043404d80af016602a41a0876b00ae172c00f400b8622103408680e3091a045a003c32f006e0df434e83050bce0734035810f01ba00f422d80070a5e1af4405881513c61f44163844f0032130c04184e6800f00040814005861a0e3406b40038016000c372810b02fa02243664003800604bc286802d0007243429580390a56263434e890d000225dc4a0885f00a60084001811106de01041c1836f048a0bec34e80430c560464544887f1016205c27d81910ed21dcc4f1876704560c0c35282bf064207fc377809f0602366403a873f03b1000e4aa890d0a560bec34e800112ee217c005824703a2001431583790d76205c408875b0f5a0104015851105e22f042fc805d08fe131c3bd814517da034400181d703e2076c14a804b000e015a02ec0d51c12045420e404192aa00044de89768057002c0e880f3008200ac06a8e09022a08bc168819a80570744015400582620012029c0f3000203ac20f842b0042010c32580b0804314ac000890d00160d2444281d101c20082028c6e502160c3c36740458dca04ca021c0f3000203ac0a380a080830e3c09d402b849a053c51b8861193a1e82010c4f701e6139c0208725089e014449940118a060582005c90d001604bc016888506962302005c90d0a5600e4079802b02221aa4486838300860dac01089550a560bec000801112ee250400e808909e611fc2b28de117c2209440e87770f3608ac181826f001500ae0108043121a14ac0088247005600e200ec10b003a1b42015c10b000203ac079812900561b440448113022a0282015c6c90039) (q (ReplayFast.packedGroup 2 0x221c4ab80c3036611a457e87cb0f9e268c24f83bd00e6008c01382e10bbe01c2008c523001a1a747b2837d0c56202c40b881513c61cd43e8801110ee0c6401a80268023148c212869d018606cc6ec8f5d164204944e0857f02da004c02388450ad21dfc3958365186a052a005c979129a128c43e40098006) (ReplayFast.packedGroup 1 0x180f50006031c00080eb0d261a5c004800f0012000c06380070d2e130c0af8001001a001400585230022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375948 : (runProg 6 (evenMask 217) (s2375948,get4 s2375948 0) p2375948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h51 h56 h58 h60 h63 h64 h66 h92 h94 h96 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375948 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1857,Z2722⟩,⟨⟨(R u7 Z341 7),Z3954,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨Z520,Z4039,Z520,Z520⟩,(R u57 Z1251 57),(R u101 Z2304 101),Z3336⟩,⟨⟨(R Z703 u94 94),Z4151,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1553,Z2473,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z915 u66 66),(R u101 Z1892 101),Z2762⟩,⟨⟨Z410,(R Z3975 u51 51),Z410,Z410⟩,Z1114,Z2144,(R u57 Z3111 57)⟩,⟨⟨Z573,(R Z4060 u51 51),Z573,Z573⟩,(R Z1313 u58 58),Z2341,Z3410⟩,⟨(R u71 Z746 71),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u121 Z2529 121),Z3689⟩⟩,⟨⟨⟨Z187,Z3913,Z187,Z187⟩,Z966,(R u101 Z1934 101),Z2798⟩,⟨⟨Z452,(R Z3996 u60 60),Z452,Z452⟩,(R u71 Z1158 71),(R (R u43 Z2195 43) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z609,(R Z4097 u60 60),Z609,Z609⟩,(R (R Z1391 u92 92) u123 123),Z2367,Z3508⟩,⟨(R u96 Z794 96),Z1724,Z2590,Z3733⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3934 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1021 u92 92),(R u101 (R u71 Z2000 71) 101),(R u56 Z2869 56)⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,(R u56 Z1195 56),Z2264,Z3302⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,(R Z1495 u94 94),(R u43 Z2383 43),Z3566⟩,⟨(R u65 Z845 65),(R Z1788 u51 51),Z2675,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,Z1865,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z362 71),Z3960,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z540,Z4044,Z540,Z540⟩,(R u121 Z1270 121),(R u101 Z2317 101),Z3351⟩,⟨⟨(R u7 Z713 7),(R (R Z4159 u51 51) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u63 Z1571 63),Z2484,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z943 u51 51),(R u101 Z1899 101),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z422 65),Z3981,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1123 u94 94),Z2152,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z583,Z4080,Z583,Z583⟩,(R (R Z1338 u92 92) u122 122),Z2345,Z3439⟩,⟨Z758,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z2562 u58 58),Z3707⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3918,(R Z191 u66 66),(R Z191 u66 66)⟩,Z993,(R u101 Z1939 101),(R Z2802 u120 120)⟩,⟨⟨Z456,Z4001,Z456,Z456⟩,(R u71 Z1167 71),(R u43 Z2227 43),Z3198⟩,⟨⟨(R Z623 u5 5),Z4103,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u28 Z1397 28),Z2371,Z3515⟩,⟨(R u96 Z798 96),Z1729,Z2624,Z3758⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3940,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1027,(R u56 Z2028 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z487 u66 66),Z4023,(R Z487 u66 66),(R Z487 u66 66)⟩,Z1209,Z2268,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z665,(R Z4126 u60 60),Z665,Z665⟩,Z1499,(R u63 Z2392 63),Z3572⟩,⟨(R u65 Z853 65),Z1819,Z2682,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,Z1870,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z367 71),Z3964,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1098,Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,(R u121 Z1277 121),Z2329,Z3384⟩,⟨(R u7 Z720 7),(R u96 Z1582 96),Z2488,Z3654⟩⟩,⟨⟨⟨Z158,Z3900,Z158,Z158⟩,Z948,(R u37 Z1906 37),Z2771⟩,⟨⟨(R u65 Z430 65),Z3986,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1127 u94 94),(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z595 u92 92),Z4085,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1347 28),Z2349,Z3449⟩,⟨Z769,(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3713⟩⟩,⟨⟨⟨Z267,Z3922,Z267,Z267⟩,Z1008,Z1958,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z460,Z4007,Z460,Z460⟩,(R u71 Z1174 71),Z2234,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z629,Z4108,Z629,Z629⟩,Z1447,Z2375,Z3524⟩,⟨(R u96 Z803 96),Z1749,(R Z2644 u123 123),Z3762⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3944,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),Z2033,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,Z1220,(R Z2274 u107 107),Z3322⟩,⟨⟨Z679,Z4133,Z679,Z679⟩,Z1508,(R (R Z2434 u107 107) u127 127),Z3583⟩,⟨Z869,Z1842,Z2689,Z3827⟩⟩⟩,⟨⟨⟨⟨Z88,Z3880,Z88,Z88⟩,Z908,(R u37 (R Z1888 u5 5) 37),(R u56 Z2755 56)⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,Z1103,(R Z2140 u58 58),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u28 Z560 28),Z4055,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1294,Z2335,Z3390⟩,⟨(R u71 Z736 71),(R Z1605 u127 127),(R u121 Z2516 121),Z3665⟩⟩,⟨⟨⟨Z164,Z3905,Z164,Z164⟩,Z956,(R u37 Z1913 37),Z2786⟩,⟨⟨Z443,Z3990,Z443,Z443⟩,(R u7 Z1141 7),(R u43 Z2188 43),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1384,Z2361,Z3472⟩,⟨(R Z779 u32 32),(R u101 (R u65 Z1703 65) 101),Z2583,Z3719⟩⟩,⟨⟨⟨Z289,Z3928,Z289,Z289⟩,(R Z1017 u92 92),(R u37 (R u7 Z1974 7) 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z470,(R Z4012 u51 51),Z470,Z470⟩,Z1183,Z2260,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z637,Z4114,Z637,Z637⟩,Z1472,Z2379,Z3531⟩,⟨(R u1 Z823 1),(R Z1760 u66 66),(R u56 Z2659 56),Z3773⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1056,(R Z2060 u120 120),(R u57 Z2926 57)⟩,⟨⟨(R u43 Z503 43),Z4034,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1235,(R u37 Z2285 37),Z3330⟩,⟨⟨(R Z699 u94 94),Z4138,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1518,(R Z2458 u64 64),Z3604⟩,⟨Z877,Z1848,Z2700,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1859,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),(R Z3955 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1070 u69 69),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,(R u57 Z1253 57),(R u101 Z2307 101),Z3337⟩,⟨⟨(R Z704 u94 94),(R Z4153 u51 51),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u63 Z1566 63),Z2474,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z916 u66 66),(R u101 Z1895 101),(R u56 Z2764 56)⟩,⟨⟨(R u65 Z415 65),(R Z3977 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1115,Z2145,(R u57 Z3112 57)⟩,⟨⟨Z576,(R Z4062 u60 60),Z576,Z576⟩,Z1322,Z2342,Z3412⟩,⟨(R u71 Z748 71),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u121 Z2532 121),Z3691⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3914,(R Z188 u66 66),(R Z188 u66 66)⟩,Z969,(R u101 Z1936 101),Z2799⟩,⟨⟨Z453,Z3997,Z453,Z453⟩,(R u71 Z1161 71),Z2223,Z3186⟩,⟨⟨Z612,(R Z4098 u60 60),Z612,Z612⟩,(R (R Z1392 u92 92) u123 123),Z2368,Z3509⟩,⟨Z795,Z1726,(R Z2591 u122 122),Z3739⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3935,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1022 u92 92),Z2011,(R u56 Z2871 56)⟩,⟨⟨Z479,Z4020,Z479,Z479⟩,(R u56 Z1198 56),Z2265,(R u96 Z3303 96)⟩,⟨⟨Z654,Z4121,Z654,Z654⟩,(R Z1496 u94 94),(R u63 Z2385 63),Z3568⟩,⟨(R u65 Z847 65),(R Z1813 u107 107),Z2676,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,Z1866,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z363 71),Z3961,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1076,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨(R Z541 u107 107),(R Z4045 u51 51),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1271 121),(R u101 Z2320 101),Z3372⟩,⟨⟨(R u7 Z714 7),(R Z4160 u51 51),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u63 Z1572 63),Z2485,Z3651⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,Z944,(R u101 Z1901 101),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z424 65),Z3982,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1124 u94 94),Z2154,(R u57 Z3124 57)⟩,⟨⟨Z585,Z4082,Z585,Z585⟩,(R (R Z1339 u94 94) u122 122),Z2346,Z3441⟩,⟨Z759,Z1659,(R Z2563 u58 58),Z3708⟩⟩,⟨⟨⟨Z247,Z3919,Z247,Z247⟩,Z997,(R u101 Z1940 101),(R Z2803 u120 120)⟩,⟨⟨Z457,Z4003,Z457,Z457⟩,(R u71 Z1169 71),(R u43 Z2228 43),(R Z3205 u122 122)⟩,⟨⟨(R Z625 u5 5),Z4104,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u28 Z1402 28),Z2372,Z3517⟩,⟨(R u96 Z800 96),Z1732,Z2627,Z3759⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3941,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,Z2029,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z488 u66 66),Z4024,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u96 Z1210 96),Z2269,Z3317⟩,⟨⟨Z670,(R Z4127 u60 60),Z670,Z670⟩,Z1505,(R u63 (R u43 Z2394 43) 63),Z3575⟩,⟨Z859,Z1831,Z2683,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,Z901,(R u37 Z1873 37),Z2748⟩,⟨⟨(R u71 Z368 71),Z3966,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1099,Z2126,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u28 Z549 28),Z4052,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u121 Z1279 121),Z2330,Z3385⟩,⟨(R u7 Z722 7),(R u96 Z1584 96),(R u57 Z2493 57),Z3656⟩⟩,⟨⟨⟨Z159,Z3902,Z159,Z159⟩,Z950,(R u37 Z1909 37),Z2772⟩,⟨⟨(R u65 Z431 65),Z3987,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1128 u94 94),(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R Z596 u92 92),Z4086,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1367 u59 59),Z2356,Z3456⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),Z2568,Z3715⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3925,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1009,(R u37 (R u7 Z1962 7) 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z462,Z4008,Z462,Z462⟩,(R u71 Z1175 71),Z2236,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z631,(R Z4109 u51 51),Z631,Z631⟩,Z1461,Z2376,Z3525⟩,⟨(R u96 Z804 96),Z1750,(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3946,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1049 u5 5),Z2048,(R u57 Z2923 57)⟩,⟨⟨Z496,(R Z4029 u51 51),Z496,Z496⟩,(R u96 Z1222 96),Z2276,Z3325⟩,⟨⟨Z683,Z4134,Z683,Z683⟩,Z1509,Z2435,Z3589⟩,⟨Z873,Z1843,Z2693,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z911 u66 66),(R u101 Z1889 101),(R u56 Z2757 56)⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1108,(R Z2141 u58 58),Z3105⟩,⟨⟨(R u28 Z563 28),Z4056,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 Z1299 28),Z2336,Z3394⟩,⟨(R u71 Z739 71),(R u96 Z1641 96),(R u121 Z2519 121),Z3668⟩⟩,⟨⟨⟨Z184,Z3906,Z184,Z184⟩,Z958,Z1931,Z2788⟩,⟨⟨Z444,Z3992,Z444,Z444⟩,(R u7 Z1145 7),(R (R u43 Z2191 43) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z602,Z4092,Z602,Z602⟩,(R Z1388 u92 92),Z2362,Z3501⟩,⟨Z785,(R u101 (R u65 Z1704 65) 101),Z2586,Z3721⟩⟩,⟨⟨⟨Z293,(R Z3929 u51 51),Z293,Z293⟩,(R Z1018 u92 92),(R u101 (R u71 Z1988 71) 101),(R u56 Z2860 56)⟩,⟨⟨Z472,(R Z4014 u60 60),Z472,Z472⟩,(R u56 Z1186 56),Z2261,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z644,Z4115,Z644,Z644⟩,Z1487,Z2380,Z3534⟩,⟨(R u1 Z830 1),(R Z1761 u66 66),(R u56 Z2660 56),Z3774⟩⟩,⟨⟨⟨Z334,Z3950,Z334,Z334⟩,Z1058,(R Z2061 u120 120),(R u57 Z2927 57)⟩,⟨⟨(R u43 Z509 43),Z4036,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u57 Z1239 57),(R u37 Z2291 37),Z3332⟩,⟨⟨Z700,Z4147,Z700,Z700⟩,Z1519,(R Z2459 u64 64),Z3613⟩,⟨Z879,Z1850,(R u37 Z2710 37),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,Z1860,(R u101 Z2732 101)⟩,⟨⟨Z360,(R Z3957 u60 60),Z360,Z360⟩,(R Z1072 u69 69),(R u57 (R u43 Z2076 43) 57),(R u121 Z2941 121)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,(R u121 Z1265 121),(R u101 Z2310 101),Z3339⟩,⟨⟨Z705,(R Z4155 u60 60),Z705,Z705⟩,(R u63 Z1568 63),Z2482,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u101 Z1896 101),(R u56 Z2765 56)⟩,⟨⟨(R u65 Z418 65),Z3978,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1118,Z2148,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z579,Z4063,Z579,Z579⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2343,Z3424⟩,⟨(R u71 Z751 71),(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2541,Z3694⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3915,(R Z189 u66 66),(R Z189 u66 66)⟩,Z970,(R u101 Z1937 101),(R Z2800 u120 120)⟩,⟨⟨Z454,Z3999,Z454,Z454⟩,(R u71 Z1163 71),(R u43 Z2224 43),Z3187⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,(R Z1393 u123 123),Z2369,Z3510⟩,⟨(R u96 Z796 96),Z1727,(R Z2592 u122 122),Z3741⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3936,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R u56 Z2023 56),(R u56 Z2875 56)⟩,⟨⟨Z482,Z4021,Z482,Z482⟩,(R u56 Z1201 56),Z2266,(R u96 Z3306 96)⟩,⟨⟨Z656,(R Z4122 u51 51),Z656,Z656⟩,(R Z1497 u94 94),(R u63 (R u43 Z2388 43) 63),Z3569⟩,⟨(R u65 Z849 65),(R Z1817 u107 107),Z2677,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3874,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z895,Z1868,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z365 71),Z3962,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1077,(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z545 u107 107),(R Z4047 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1274 121),(R u101 Z2322 101),Z3373⟩,⟨⟨(R u7 Z716 7),(R Z4165 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 Z1580 96),Z2486,Z3652⟩⟩,⟨⟨⟨Z152,Z3898,Z152,Z152⟩,Z945,(R u101 (R Z1904 u69 69) 101),(R u56 Z2769 56)⟩,⟨⟨(R u65 Z427 65),Z3983,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1125,Z2156,(R u121 Z3136 121)⟩,⟨⟨(R Z593 u92 92),Z4083,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2347,Z3443⟩,⟨Z762,(R u37 (R u1 Z1666 1) 37),(R Z2565 u58 58),Z3710⟩⟩,⟨⟨⟨Z261,Z3920,Z261,Z261⟩,Z999,(R u101 Z1941 101),(R Z2805 u120 120)⟩,⟨⟨Z458,Z4004,Z458,Z458⟩,(R u71 Z1171 71),(R u43 Z2230 43),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z626,Z4105,Z626,Z626⟩,(R u28 Z1408 28),Z2373,Z3519⟩,⟨(R u96 Z801 96),Z1734,(R Z2641 u123 123),Z3760⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3942,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1030,(R u56 Z2030 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z490 u66 66),Z4025,(R Z490 u66 66),(R Z490 u66 66)⟩,(R u96 Z1213 96),(R Z2270 u107 107),Z3319⟩,⟨⟨Z675,Z4128,Z675,Z675⟩,Z1506,(R u63 (R u43 Z2401 43) 63),Z3578⟩,⟨Z864,Z1839,Z2687,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,(R u37 Z1879 37),Z2753⟩,⟨⟨(R u71 Z370 71),Z3967,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1101,Z2135,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u28 Z552 28),Z4053,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u121 Z1280 121),Z2332,Z3386⟩,⟨(R u7 Z723 7),(R u96 Z1585 96),(R u57 Z2497 57),Z3658⟩⟩,⟨⟨⟨Z160,Z3903,Z160,Z160⟩,Z952,(R u37 Z1910 37),Z2773⟩,⟨⟨Z436,Z3988,Z436,Z436⟩,(R u7 Z1137 7),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R Z597 u92 92),Z4089,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1379,Z2358,Z3458⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),Z2574,Z3716⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,Z1012,(R u37 (R u7 Z1971 7) 37),Z2845⟩,⟨⟨Z467,Z4010,Z467,Z467⟩,Z1177,Z2238,(R u63 Z3226 63)⟩,⟨⟨Z632,(R Z4111 u60 60),Z632,Z632⟩,Z1469,Z2377,Z3528⟩,⟨Z806,Z1752,(R Z2646 u123 123),Z3764⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,Z2055,(R u57 Z2924 57)⟩,⟨⟨(R u43 Z497 43),(R Z4031 u60 60),(R u43 Z497 43),(R u43 Z497 43)⟩,(R u96 Z1225 96),(R u37 Z2278 37),Z3327⟩,⟨⟨Z685,(R Z4135 u51 51),Z685,Z685⟩,Z1510,Z2450,Z3593⟩,⟨Z875,Z1844,(R Z2696 u120 120),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z913 u66 66),(R u101 Z1890 101),Z2758⟩,⟨⟨(R u1 Z392 1),Z3973,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1109,(R Z2142 u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,(R u28 Z1300 28),Z2339,Z3399⟩,⟨(R u71 Z742 71),(R u96 Z1642 96),(R u121 Z2523 121),Z3670⟩⟩,⟨⟨⟨Z185,Z3908,Z185,Z185⟩,Z961,(R u101 Z1932 101),Z2796⟩,⟨⟨Z446,Z3993,Z446,Z446⟩,(R u7 Z1148 7),(R (R u43 Z2193 43) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z605,(R Z4093 u51 51),Z605,Z605⟩,(R (R Z1389 u92 92) u123 123),Z2365,Z3505⟩,⟨(R u96 Z787 96),Z1712,(R Z2588 u122 122),Z3722⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z3930 u51 51),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56)⟩,⟨⟨Z473,Z4015,Z473,Z473⟩,(R u56 Z1189 56),Z2262,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4118,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1489,Z2381,Z3546⟩,⟨(R u65 Z840 65),(R Z1763 u66 66),Z2663,Z3775⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3951,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1060,Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u43 Z512 43),Z4037,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u57 Z1242 57),(R u37 Z2294 37),Z3333⟩,⟨⟨(R Z701 u94 94),(R Z4148 u51 51),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1520,(R Z2460 u64 64),Z3620⟩,⟨Z880,Z1852,(R u37 Z2712 37),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,Z1863,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z361 71),Z3958,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1073 u69 69),(R u57 (R u43 Z2080 43) 57),(R u121 Z2942 121)⟩,⟨⟨Z531,Z4043,Z531,Z531⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3341⟩,⟨⟨(R u7 Z710 7),Z4156,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u63 Z1569 63),Z2483,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z940 u51 51),(R u101 Z1898 101),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z421 65),Z3980,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1121,Z2150,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z581,Z4079,Z581,Z581⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2344,Z3433⟩,⟨Z754,(R u96 (R Z1657 u92 92) 96),Z2560,Z3696⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3916,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u28 Z981 28),(R u101 Z1938 101),(R Z2801 u120 120)⟩,⟨⟨Z455,Z4000,Z455,Z455⟩,(R u71 Z1165 71),(R u43 Z2225 43),Z3192⟩,⟨⟨(R Z621 u5 5),Z4100,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1396 28),Z2370,Z3514⟩,⟨Z797,Z1728,(R Z2593 u122 122),Z3756⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3939,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,(R u56 Z2025 56),(R u56 Z2878 56)⟩,⟨⟨Z485,Z4022,Z485,Z485⟩,(R Z1203 u32 32),Z2267,(R u96 Z3309 96)⟩,⟨⟨Z657,(R Z4123 u51 51),Z657,Z657⟩,(R Z1498 u94 94),(R u43 Z2389 43),Z3570⟩,⟨(R u65 Z851 65),Z1818,Z2681,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,Z1869,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z366 71),Z3963,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1082,(R Z2112 u107 107),Z3095⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,(R u121 Z1276 121),Z2325,Z3382⟩,⟨(R u7 Z719 7),(R u96 Z1581 96),Z2487,Z3653⟩⟩,⟨⟨⟨Z157,Z3899,Z157,Z157⟩,Z947,Z1905,Z2770⟩,⟨⟨(R u65 Z428 65),Z3985,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1126 u94 94),(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z594,Z4084,Z594,Z594⟩,Z1341,Z2348,Z3445⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3712⟩⟩,⟨⟨⟨Z264,Z3921,Z264,Z264⟩,Z1000,Z1957,Z2806⟩,⟨⟨Z459,Z4005,Z459,Z459⟩,(R u71 Z1172 71),(R u43 Z2232 43),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z628,Z4107,Z628,Z628⟩,(R (R (R u28 Z1419 28) u32 32) u60 60),Z2374,Z3521⟩,⟨Z802,Z1735,(R Z2642 u123 123),Z3761⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3943,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1032,(R u56 Z2031 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z491 u66 66),Z4027,(R Z491 u66 66),(R Z491 u66 66)⟩,(R u96 Z1219 96),(R Z2271 u107 107),Z3321⟩,⟨⟨Z678,Z4129,Z678,Z678⟩,Z1507,(R (R Z2433 u107 107) u127 127),Z3582⟩,⟨Z868,Z1841,Z2688,Z3826⟩⟩⟩,⟨⟨⟨⟨Z61,Z3879,Z61,Z61⟩,Z905,(R u37 Z1880 37),(R u56 Z2754 56)⟩,⟨⟨Z386,Z3968,Z386,Z386⟩,Z1102,(R Z2138 u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u28 Z558 28),Z4054,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1288,Z2333,Z3388⟩,⟨(R u71 Z733 71),Z1590,(R Z2511 u51 51),Z3663⟩⟩,⟨⟨⟨Z161,Z3904,Z161,Z161⟩,Z954,(R u37 Z1912 37),Z2784⟩,⟨⟨Z440,Z3989,Z440,Z440⟩,(R u7 Z1139 7),(R Z2169 u122 122),Z3158⟩,⟨⟨(R Z598 u92 92),Z4090,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1381,Z2359,Z3469⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z2580,Z3718⟩⟩,⟨⟨⟨Z288,Z3927,Z288,Z288⟩,Z1015,(R u37 (R u7 Z1973 7) 37),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z469,Z4011,Z469,Z469⟩,Z1182,Z2241,(R u63 Z3231 63)⟩,⟨⟨Z635,Z4112,Z635,Z635⟩,Z1470,Z2378,Z3530⟩,⟨Z811,Z1755,Z2647,Z3769⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3948,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1054,(R Z2058 u120 120),(R u57 Z2925 57)⟩,⟨⟨(R u43 Z500 43),Z4032,(R u43 Z500 43),(R u43 Z500 43)⟩,(R Z1231 u120 120),(R u37 Z2281 37),Z3328⟩,⟨⟨Z691,(R Z4137 u60 60),Z691,Z691⟩,Z1517,(R Z2456 u64 64),Z3596⟩,⟨Z876,Z1846,(R Z2699 u120 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z914 u66 66),(R u101 Z1891 101),Z2760⟩,⟨⟨(R u1 Z398 1),Z3974,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1112,(R Z2143 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z568,Z4059,Z568,Z568⟩,(R u28 Z1302 28),Z2340,Z3401⟩,⟨(R u71 Z745 71),(R u96 Z1652 96),(R u121 Z2525 121),Z3674⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,Z964,(R u101 Z1933 101),Z2797⟩,⟨⟨Z450,(R Z3994 u51 51),Z450,Z450⟩,(R u7 Z1149 7),(R (R u43 Z2194 43) u59 59),(R Z3183 u58 58)⟩,⟨⟨Z606,(R Z4094 u51 51),Z606,Z606⟩,(R (R Z1390 u92 92) u123 123),Z2366,Z3506⟩,⟨(R u96 Z790 96),Z1723,(R Z2589 u122 122),Z3724⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z3933 u60 60),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1020 u92 92),(R u101 (R u71 Z1999 71) 101),(R u56 Z2863 56)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,Z1194,Z2263,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4119,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1494 u94 94),Z2382,Z3563⟩,⟨(R u65 Z843 65),Z1765,(R u56 Z2666 56),Z3776⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3953,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1064,(R u57 (R u43 Z2067 43) 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z514,Z4038,Z514,Z514⟩,(R u57 Z1248 57),Z2299,Z3335⟩,⟨⟨(R Z702 u94 94),(R Z4150 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1521 u32 32),(R Z2461 u64 64),Z3632⟩,⟨Z881,Z1853,(R u37 Z2716 37),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375948 ok2375948)
