import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2486344 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2031856) (lf 286725) (lf 286725)) (lf 450611) (lf 123709890928845) (lf 3350935)) (node (lf 14295441555) (lf 35738356211743) (lf 4353900032388126785574) (lf 12483354682)) (node (lf 12819112095) (lf 1695949) (lf 140203907735783) (lf 13892911144)) (node (lf 57727649128487) (lf 4353854988144777773078) (lf 9187586568371679461560) (lf 14227767363))) (node (node (lf 1237127) (lf 531458844581478422) (lf 105785658223678075989245982) (lf 3326235)) (node (lf 84023517546408279781031942) (lf 140200551833759) (lf 7047258153) (lf 1966215)) (node (lf 35736342700049) (lf 8707854109071898083468) (lf 811059) (lf 125355869110316)) (node (lf 129205167038635) (lf 53332287348761) (lf 9372081034554964132026) (lf 14227767375))) (node (node (lf 253969) (lf 136901614297257) (lf 436899747296051232) (lf 3260747)) (node (lf 48380189523976) (lf 1728707) (lf 8255283307) (lf 13892780056)) (node (lf 6644097059) (lf 123709085556881) (lf 9224480056518695862450) (lf 16107618358)) (node (lf 7449485359) (lf 1117015867454570708) (lf 4686022498755334094910) (lf 17046683727))) (node (node (lf 5436219409) (lf 12550774941) (lf 15504007331) (lf 3211631)) (node (lf 17594132414476) (lf 963883583311200390) (lf 13429720636300764741676) (lf 13087506460)) (node (lf 15302230184) (lf 14698569875) (lf 16712130791) (lf 138550948364346)) (node (lf 35737416605737) (lf 68725987057755) (lf 16980582625) (lf 139652339056726)))) (node (node (node (node (lf 1204359) (lf 17047683198) (lf 1204359) (lf 1204359)) (lf 3959873587) (lf 139103053717661) (lf 3162383)) (node (lf 14228357266) (lf 34638576148527) (lf 127008828350631) (lf 1695751)) (node (lf 14966579351) (lf 1794255) (lf 9372026984762365821102) (lf 125355600674856)) (node (lf 57177826205704) (lf 122609976533143) (lf 8389615675) (lf 15033172035))) (node (node (lf 22541666164741) (lf 105015642841255) (lf 8265145767599913156766) (lf 3309867)) (node (lf 118208171548823) (lf 4362584112) (lf 136905372803303) (lf 16912539772)) (node (lf 87046200935750735069642768) (lf 778319) (lf 2007251) (lf 139649520484396)) (node (lf 59926672416781) (lf 5973385241) (lf 8389607532) (lf 15033172047))) (node (node (lf 1695889) (lf 136902151184537) (lf 8302034753247350751392) (lf 3195219)) (node (lf 12416393367) (lf 6778626117) (lf 16040960235) (lf 125354526933016)) (node (lf 1859747) (lf 1728595) (lf 16980549861) (lf 105565599039546)) (node (lf 7449468967) (lf 6241869907) (lf 9408965512754617893054) (lf 125358553464916))) (node (node (lf 7674638256168252833928) (lf 16980123821) (lf 59380608049250) (lf 3252619)) (node (lf 1286299) (lf 5436383241) (lf 139104396091621) (lf 125354795368476)) (node (lf 56628003282983) (lf 50583441154130) (lf 17114783959) (lf 12885549120)) (node (lf 11215908654132681342992) (lf 53332555767885) (lf 16980385985) (lf 16644833376)))) (node (node (node (lf 1597603) (lf 12550824099) (lf 53332690034719) (lf 3293455)) (node (lf 47830433718291) (lf 96114251522628260181950494) (lf 8781695141208057757862) (lf 14362001415)) (node (lf 35736342749209) (lf 1925339) (lf 1007735) (lf 138549740404776)) (node (lf 128104447402121) (lf 9076770979996205891734) (lf 16980599019) (lf 1966147))) (node (node (lf 2751602697) (lf 9076653869361651925142) (lf 53332690051105) (lf 3277119)) (node (lf 118209782210711) (lf 1581247) (lf 132506789388457) (lf 92369177608216)) (node (lf 88521223381137) (lf 1827023) (lf 2023635) (lf 13087719478)) (node (lf 11879686315) (lf 119311441764505) (lf 2072827) (lf 15435874383))) (node (node (lf 1695919) (lf 1531963) (lf 6778806307) (lf 3342685)) (node (lf 1269787) (lf 55531042086981) (lf 1941613) (lf 138548666662936)) (node (lf 15235113123) (lf 6107619411) (lf 2023543) (lf 13893058618)) (node (lf 11745452199) (lf 14967087323) (lf 17114833089) (lf 138552693194836))) (node (node (lf 1237139) (lf 138550948757660) (lf 15638241477) (lf 10201653272)) (node (lf 4228128799) (lf 468422745127436356) (lf 139104127590605) (lf 138548935098396)) (node (lf 100617059377319) (lf 119311307530437) (lf 16577650871) (lf 123158187999296)) (node (lf 132503030833321) (lf 68725987057693) (lf 16175079617) (lf 16107995236)))) (node (node (node (lf 188423) (lf 279253416822489110) (lf 69825364451415) (lf 3277079)) (node (lf 47832446984211) (lf 140200686117047) (lf 1908841) (lf 15301640199)) (node (lf 53328528777241) (lf 7315497029) (lf 1007715) (lf 13892943916)) (node (lf 58827831877675) (lf 53332287348821) (lf 17114816731) (lf 16912449603))) (node (node (lf 9887797112474236461060) (lf 106115288719529) (lf 436900847076180048) (lf 3342663)) (node (lf 18143619768329) (lf 680003) (lf 1080992019110461608) (lf 105563317338136)) (node (lf 123705863905425) (lf 53331750395921) (lf 2056371) (lf 117659958689846)) (node (lf 1433647) (lf 136904298930389) (lf 572024230805094462) (lf 2031695))) (node (node (lf 3288473613) (lf 9224227823600260169882) (lf 15504023779) (lf 3342687)) (node (lf 120409073885339) (lf 125358017388738) (lf 68726792429645) (lf 100066027552796)) (node (lf 15369347241) (lf 14698586323) (lf 7986798679) (lf 125356808634426)) (node (lf 16040583343) (lf 16846151899) (lf 17114734817) (lf 126458199326806))) (node (node (lf 10403111059) (lf 35738356244527) (lf 61029808365607) (lf 11543085063)) (node (lf 6375596059) (lf 630851) (lf 69826438291503) (lf 102265856147496)) (node (lf 6715398561535624495238) (lf 1761367) (lf 16712016089) (lf 16644571200)) (node (lf 132504104607913) (lf 105180088500219139439820828) (lf 3227907) (lf 16108011622))))) (node (node (node (node (node (lf 548869) (lf 16913399932) (lf 548869) (lf 548869)) (lf 483379) (lf 139103322218709) (lf 3178765)) (node (lf 14295474323) (lf 69823350956087) (lf 4353927053985891008550) (lf 12885426183)) (node (lf 10671579287) (lf 1679555) (lf 132507192058031) (lf 116559507521576)) (node (lf 26391030841352) (lf 4353827965996922093590) (lf 8523849851) (lf 14228676692))) (node (node (lf 1368199) (lf 101717107957911) (lf 123710025195735) (lf 3178785)) (node (lf 100615582834835) (lf 9371810785588751483038) (lf 132506789404901) (lf 2031623)) (node (lf 53328528744465) (lf 1695823) (lf 549504032302579762) (lf 16107536428)) (node (lf 837765199746654370) (lf 5973401625) (lf 2072701) (lf 14228774996))) (node (node (lf 9961593105864873607174) (lf 136901614297241) (lf 15101321437) (lf 3293515)) (node (lf 396334361072549896) (lf 1859779) (lf 7315742763) (lf 116558433779736)) (node (lf 1368227) (lf 132506252353681) (lf 16980582645) (lf 16644489270)) (node (lf 4228243499) (lf 1008925627905638552) (lf 17114816735) (lf 17047347326))) (node (node (lf 14026940553) (lf 16980074669) (lf 8634112179769926238370) (lf 3285391)) (node (lf 50579682598938) (lf 1035941177349128326) (lf 132507057873125) (lf 116558702215196)) (node (lf 1368103) (lf 1744981) (lf 16712130775) (lf 139650460008506)) (node (lf 35737416605713) (lf 53332555816989) (lf 16980582593) (lf 125359358771296)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 12550856883) (lf 1826911) (lf 3211535)) (node (lf 14228357272) (lf 69823216705591) (lf 131407143297191) (lf 1695879)) (node (lf 14966841503) (lf 1925327) (lf 16175194349) (lf 126455112319016)) (node (lf 11342766217) (lf 9076798002144061571270) (lf 8523833451) (lf 15033983072))) (node (node (lf 1677795333) (lf 105015642742935) (lf 9371954918371161129118) (lf 3178801)) (node (lf 118209782161559) (lf 4362584096) (lf 132506789404841) (lf 17046683655)) (node (lf 87046201075363972919820304) (lf 909391) (lf 2007219) (lf 102266795671606)) (node (lf 26391299309580) (lf 6510288921) (lf 8389607516) (lf 15034081376))) (node (node (lf 1302663) (lf 136901614182553) (lf 1859683) (lf 3227987)) (node (lf 14563877015) (lf 6778691653) (lf 16846282987) (lf 126454038577176)) (node (lf 11476983971) (lf 5839167571) (lf 16980549845) (lf 12482797626)) (node (lf 7449600047) (lf 6241869851) (lf 17114833145) (lf 126458065109076))) (node (node (lf 1204243) (lf 16980123805) (lf 57181383442500) (lf 3187075)) (node (lf 14832345243) (lf 7046995977) (lf 132507057823949) (lf 126454307012636)) (node (lf 56628540153895) (lf 48384216547396) (lf 17114783927) (lf 13893107776)) (node (lf 132503030849709) (lf 68725987057749) (lf 16712081633) (lf 138553498501216)))) (node (node (node (lf 106663500726406) (lf 12550824083) (lf 69825498701911) (lf 3326223)) (node (lf 30238650343447) (lf 106115691405495) (lf 9076843046387410583718) (lf 14362402902)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 974947) (lf 139649252048936)) (node (lf 15637749897) (lf 9076798002144061472918) (lf 16980599003) (lf 1966275))) (node (node (lf 2751668233) (lf 9076626847213796245654) (lf 53332690018337) (lf 3326271)) (node (lf 6715326495144419672198) (lf 1581241) (lf 136904835899561) (lf 94568200896536)) (node (lf 123705863938201) (lf 1958095) (lf 2023603) (lf 12214460470)) (node (lf 11611234445) (lf 136904298930391) (lf 2089087) (lf 15436734566))) (node (node (lf 927837191354318982) (lf 549473243359494186) (lf 7181492323) (lf 3211615)) (node (lf 32437673631771) (lf 55531042021381) (lf 68726792478821) (lf 139648178307096)) (node (lf 11611218083) (lf 5839151123) (lf 8523800679) (lf 116560715481146)) (node (lf 16040452267) (lf 14832853203) (lf 17114800369) (lf 139652204838996))) (node (node (lf 1269907) (lf 138551351410844) (lf 9003074085041039229124) (lf 10469212167)) (node (lf 6375612447) (lf 396360752371892232) (lf 139104127590573) (lf 139648446742556)) (node (lf 127005875314855) (lf 14564368581) (lf 16712130777) (lf 125357211287616)) (node (lf 132504104607917) (lf 68725718556749) (lf 1144052859925168320) (lf 16644866148)))) (node (node (node (lf 319495) (lf 531458844581576742) (lf 52232909938719) (lf 3326231)) (node (lf 47832447049751) (lf 105015911309487) (lf 7047274597) (lf 15435874311)) (node (lf 35736342732817) (lf 7315628109) (lf 1007699) (lf 116559775957036)) (node (lf 10994736874783114616866) (lf 5973401685) (lf 17114816699) (lf 16913031292))) (node (node (lf 9887797121270329483268) (lf 106115288719513) (lf 436900847076180000) (lf 3162443)) (node (lf 17593863946248) (lf 811075) (lf 1925227) (lf 10201096216)) (node (lf 8265006124671624773784) (lf 6510223377) (lf 1859795) (lf 123157516910646)) (node (lf 3288719403) (lf 123709622493337) (lf 572024230804963390) (lf 2031823))) (node (node (lf 2214731785) (lf 12953542829) (lf 15772459235) (lf 3309923)) (node (lf 981871590655615122) (lf 1630279) (lf 68726792429613) (lf 102265050841116)) (node (lf 11544101026) (lf 14295916691) (lf 7986798647) (lf 126456320278586)) (node (lf 1450033) (lf 14967070875) (lf 17114734785) (lf 16107880534))) (node (node (lf 14161207443) (lf 35738356244511) (lf 61029808136231) (lf 12214255623)) (node (lf 4228112407) (lf 876611) (lf 13503516619794991923246) (lf 105564391079976)) (node (lf 8486285992611741450374) (lf 52232641470535) (lf 16712016057) (lf 138551351017536)) (node (lf 132503030800529) (lf 123709890978005) (lf 3252619) (lf 16644882534))))) (node (node (node (node (node (lf 548899) (lf 17047617662) (lf 548899) (lf 548899)) (lf 417827) (lf 123709890928797) (lf 3195149)) (node (lf 14295474329) (lf 69823350956079) (lf 128108608413863) (lf 12886007872)) (node (lf 14966579355) (lf 1794253) (lf 140203773485287) (lf 117659019165736)) (node (lf 57177826205734) (lf 4353854988144777674774) (lf 8389615723) (lf 14362001475))) (node (node (lf 1630343) (lf 105015777091751) (lf 123710025162911) (lf 3211553)) (node (lf 118207768879251) (lf 1581121) (lf 136904835916005) (lf 2031751)) (node (lf 53330676293657) (lf 663631) (lf 2023669) (lf 16644407340)) (node (lf 1053937981860438178) (lf 6510288981) (lf 68727732019293) (lf 14362001487))) (node (node (lf 1302673) (lf 106115288604825) (lf 15101321425) (lf 3342667)) (node (lf 48380659310600) (lf 1613893) (lf 7449960547) (lf 117657945423896)) (node (lf 1400995) (lf 1080987069898670284) (lf 16712114405) (lf 138550679928886)) (node (lf 7449468971) (lf 1794139) (lf 17114718399) (lf 117661971955796))) (node (node (lf 14027071633) (lf 16980074653) (lf 1876069) (lf 3309935)) (node (lf 414348759850500108) (lf 8486466157489704943750) (lf 132507057873069) (lf 117658213859356)) (node (lf 56627600613411) (lf 51132995625029) (lf 16712130743) (lf 12885450816)) (node (lf 35737416572945) (lf 68725718605909) (lf 16980517089) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 12282388643) (lf 53332690034775) (lf 3244303)) (node (lf 1237015) (lf 69823216705583) (lf 9076870068535266394310) (lf 14227767303)) (node (lf 1318945) (lf 1794243) (lf 16175194289) (lf 16107503656)) (node (lf 15637749927) (lf 8191327264458147414166) (lf 8523833435) (lf 15301640259))) (node (node (lf 22541666230281) (lf 7010591510958326464662) (lf 1843297) (lf 3309873)) (node (lf 100615985488019) (lf 35738289045536) (lf 136904835915945) (lf 17046757502)) (node (lf 106113677910169) (lf 1712335) (lf 2056439) (lf 105565330604086)) (node (lf 59376849494058) (lf 123709622509781) (lf 68727664902236) (lf 15301640271))) (node (node (lf 1433735) (lf 864792845495894168) (lf 6913040483) (lf 3244381)) (node (lf 119307280507017) (lf 5704818693) (lf 16040943787) (lf 16107372568)) (node (lf 12013854883) (lf 6107603027) (lf 16443547861) (lf 13087752250)) (node (lf 11879702695) (lf 6376087635) (lf 17114833137) (lf 16107864148))) (node (node (lf 1812127763) (lf 16979959965) (lf 59380608049220) (lf 3219847)) (node (lf 2214846491) (lf 7047094281) (lf 132507057823917) (lf 16107405340)) (node (lf 100616656707747) (lf 50583239802948) (lf 16577781975) (lf 116561118134336)) (node (lf 106114751783081) (lf 53332555767837) (lf 16712081601) (lf 139653010145376)))) (node (node (node (lf 872488965) (lf 1499191) (lf 53332690001951) (lf 3211543)) (node (lf 47830836387863) (lf 106115691372719) (lf 9076870068535266164902) (lf 15033171975)) (node (lf 53330676293663) (lf 6241787981) (lf 974931) (lf 100067101294636)) (node (lf 8560118009301034123400) (lf 9076798001593970114710) (lf 16980598971) (lf 2031683))) (node (node (lf 92919001391241) (lf 9076653869361651826838) (lf 53332689952801) (lf 3350935)) (node (lf 7895918115861830975622) (lf 565315) (lf 136905372803241) (lf 100065759117336)) (node (lf 123705863938193) (lf 1712209) (lf 2056419) (lf 13893025846)) (node (lf 1450157) (lf 123709622509721) (lf 69826438225983) (lf 1966159))) (node (node (lf 1187857) (lf 549473243359494170) (lf 6913024035) (lf 3277151)) (node (lf 10404368998033204142098) (lf 125908377247941) (lf 59930565189677) (lf 92369446043676)) (node (lf 15369314467) (lf 102157552558725185994768402) (lf 8523800663) (lf 117660227125306)) (node (lf 12819226791) (lf 14832853147) (lf 17114800353) (lf 123159664394326))) (node (node (lf 1466515) (lf 1564735) (lf 1892455) (lf 10470088732)) (node (lf 2080595991) (lf 468422744456331272) (lf 1957999) (lf 94569274638376)) (node (lf 127005875298467) (lf 14832804037) (lf 16712114393) (lf 126456722931776)) (node (lf 132503030833297) (lf 68725718556701) (lf 1135043461647171776) (lf 138553766936676)))) (node (node (node (lf 581639) (lf 531458844581576726) (lf 69825364418591) (lf 3195163)) (node (lf 84022336846697872777953286) (lf 140200551866551) (lf 57731273498665) (lf 15436144742)) (node (lf 53328528777233) (lf 7315496973) (lf 1007667) (lf 117659287601196)) (node (lf 10994736881380318601250) (lf 48934106603545) (lf 16846250171) (lf 17046683715))) (node (node (lf 112711552966797) (lf 136902151184567) (lf 436900847076114464) (lf 3195211)) (node (lf 396334361072549896) (lf 1614019) (lf 7449976939) (lf 13087473688)) (node (lf 8265006124671490523280) (lf 12396644407632502292496) (lf 1859763) (lf 125356540198966)) (node (lf 3288719399) (lf 136903762026649) (lf 572024230268092478) (lf 16912449615))) (node (node (lf 3288473609) (lf 12953542813) (lf 15369789603) (lf 3309933)) (node (lf 1286173) (lf 6912925767) (lf 59930162339885) (lf 105563585773596)) (node (lf 15302197410) (lf 14698602707) (lf 7986667575) (lf 16107651130)) (node (lf 35737416622125) (lf 9224371956933029675162) (lf 17114603713) (lf 16644751446))) (node (node (lf 14161240211) (lf 69823350956091) (lf 4353927054535982596166) (lf 12214919222)) (node (lf 6375596055) (lf 876635) (lf 13503584176538449985582) (lf 11274838056)) (node (lf 1384489) (lf 52232641470487) (lf 16711884985) (lf 139650862661696)) (node (lf 7084346957107568115856) (lf 139103053766869) (lf 3260675) (lf 138553901154406))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913465468) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417811) (lf 121510330736797) (lf 3326221)) (node (lf 10470228114) (lf 69823350956063) (lf 131407143526599) (lf 1597575)) (node (lf 12819095703) (lf 1925325) (lf 8855513644349823500462) (lf 123156577386536)) (node (lf 57177356419080) (lf 119311441649815) (lf 8389615707) (lf 14362894422))) (node (node (lf 1122313) (lf 101717107859607) (lf 140202699612375) (lf 3195179)) (node (lf 100615985504407) (lf 35738356162593) (lf 128108608659625) (lf 16912449543)) (node (lf 53330676293649) (lf 647239) (lf 2007267) (lf 138550008840236)) (node (lf 1417261) (lf 53332287332377) (lf 68727664902236) (lf 14362992726))) (node (node (lf 1433745) (lf 136902151184553) (lf 15101321377) (lf 3178833)) (node (lf 10268893321) (lf 5704884293) (lf 7449960491) (lf 123155503644696)) (node (lf 1466531) (lf 1008921229322190992) (lf 16712114389) (lf 139650191573046)) (node (lf 4228243495) (lf 6376104027) (lf 17114587327) (lf 123159530176596))) (node (node (lf 14027202705) (lf 12953428125) (lf 486445941139456068) (lf 3342703)) (node (lf 50579682598924) (lf 5436399685) (lf 139104127639781) (lf 123155772080156)) (node (lf 30239724216359) (lf 414379549934633028) (lf 17114783975) (lf 13087801408)) (node (lf 11215841098488869093392) (lf 68725718605853) (lf 16980517057) (lf 16107962464)))) (node (node (node (lf 1597587) (lf 12282388627) (lf 69825498701915) (lf 3260687)) (node (lf 30238247673875) (lf 69823216705567) (lf 9076870068535266394278) (lf 14228185172)) (node (lf 35736342749213) (lf 1925315) (lf 8892402629997261095088) (lf 16644374568)) (node (lf 101716168335497) (lf 9076798002144061571222) (lf 8523833403) (lf 15436636262))) (node (node (lf 1677860873) (lf 9076653869361651925158) (lf 53332690051153) (lf 3326257)) (node (lf 118209782145171) (lf 4362469408) (lf 136905372803301) (lf 85772107743256)) (node (lf 123705863954585) (lf 1695943) (lf 2023651) (lf 12214362166)) (node (lf 59376849494028) (lf 136903762043093) (lf 8389492828) (lf 15302516836))) (node (node (lf 1433759) (lf 1116998273120665752) (lf 7181475939) (lf 3277149)) (node (lf 7969822190145161576584) (lf 6778560517) (lf 9224444023324234498218) (lf 16644243480)) (node (lf 15235080355) (lf 5704933395) (lf 1135043461982748884) (lf 12482895930)) (node (lf 16040468655) (lf 6376087579) (lf 17114833121) (lf 16644735060))) (node (node (lf 5570256915) (lf 105565599924380) (lf 128108474425541) (lf 10200743943)) (node (lf 2214846487) (lf 7047159817) (lf 139104396091565) (lf 16644276252)) (node (lf 127004935774371) (lf 50583441154116) (lf 16577781943) (lf 117660629778496)) (node (lf 132503030849705) (lf 68725987057741) (lf 16711950529) (lf 126459138850916)))) (node (node (node (lf 73735) (lf 65425170161687) (lf 69825498701855) (lf 3227927)) (node (lf 47832447000599) (lf 106115691372703) (lf 9076870067985174806694) (lf 15033491552)) (node (lf 35736342732825) (lf 7315529805) (lf 974899) (lf 105564659515436)) (node (lf 32438747504683) (lf 1777753) (lf 17114816747) (lf 2031811))) (node (node (lf 83572548509830) (lf 9076653868811560468630) (lf 53332555735073) (lf 3227975)) (node (lf 1253401) (lf 581699) (lf 1117024664621465828) (lf 102264782405656)) (node (lf 106113677861009) (lf 6510223437) (lf 2056403) (lf 116560447045686)) (node (lf 1417357) (lf 136903762043033) (lf 572024230805094494) (lf 1966287))) (node (node (lf 2214731789) (lf 549471593488007194) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 10404369013426501148690) (lf 116561924366530) (lf 68726792478765) (lf 94568469331996)) (node (lf 15369347235) (lf 14430150867) (lf 8523800631) (lf 123157785346106)) (node (lf 16040452263) (lf 14967070931) (lf 17114800321) (lf 125358687682646))) (node (node (lf 1728659) (lf 35738356244535) (lf 61029942616103) (lf 11274616839)) (node (lf 4228112411) (lf 468422745127436296) (lf 69826438324327) (lf 100066832859176)) (node (lf 127005875364007) (lf 9003002018649834406084) (lf 16712114361) (lf 16107700288)) (node (lf 106114751733905) (lf 68725718491165) (lf 3187075) (lf 139653278580836)))) (node (node (node (lf 1122439) (lf 531454995955236886) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 84023517438318590189256710) (lf 140200551833775) (lf 7047274537) (lf 1966087)) (node (lf 53330676293661) (lf 14027432133) (lf 811091) (lf 123156845821996)) (node (lf 102815948431523) (lf 6510288983) (lf 16846119099) (lf 17047249022))) (node (node (lf 112161730035853) (lf 101717107875993) (lf 436900846807679008) (lf 3244363)) (node (lf 48380659310614) (lf 1630403) (lf 7315742819) (lf 10201194520)) (node (lf 1335331) (lf 132506252353741) (lf 1728691) (lf 126456051843126)) (node (lf 4228259887) (lf 136904298930329) (lf 572022031244836926) (lf 16913129596))) (node (node (lf 3288604689) (lf 16980123835) (lf 15772475619) (lf 3342701)) (node (lf 51129505521691) (lf 98531217821735768159698950) (lf 68726792233005) (lf 10469531676)) (node (lf 15302230178) (lf 14430134419) (lf 17114800375) (lf 16644522042)) (node (lf 35737416622121) (lf 1810525) (lf 16980582641) (lf 138552827412566))) (node (node (lf 10537345171) (lf 35738356211759) (lf 4353927054535982596134) (lf 12482723847)) (node (lf 6375858207) (lf 12175328519692063703106) (lf 132507192090855) (lf 11274936360)) (node (lf 26940786663433) (lf 4353854988144777773126) (lf 136904835801273) (lf 1695811)) (node (lf 1466419) (lf 121510733455517) (lf 3285391) (lf 139653412798566))))))
set_option maxRecDepth 524288 in
private def p2486344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e2342c201043914be100821a8923124429784948ce30cbc42940138d42004a336c6970cd919ae354866a8cd319c433446638d4a198a32dc67d0cb5195e34286568ceb1a3c3c1464b8d26192a324c69d0c91190e33a86428c6b1ab431a43138d160c4a15fc025057d0b8e19782e285c30cbc17041d3865e074a16fc327056e0b7a189c687062500460088312801f003c18940138f26004a336c78b002519ae3cd80128cd31af400946638f2e004a32dc7310025195e3b380128c971e1c00946498f1e004a321c6e1002518d63cf8012861b0c3400942bf857e004a160c2c100250c0e1818012857b0af400942c38586004a319c6350c6518be31a862e8c4318d431046078c6a181a17fc65705fd010e32b8042800f198c00343558cd20d5230bc6690c2d18de33486368c1b19b430646118cda21d2302c66d0c091826335860888af196c22b43558c960d52306c64906a90bfe32182fe8087184402146098c12010a2fec60d0085001e2fe800685cf0e7c1734867847e219a31ec32b0c79210616188409033127440c4853857e214a43dc20910f5027600c809c86ab0ae41aa44578576115a27ec32b09f913ee19584fa88430ca4210441f8652107a16fc01d05bd0cf6192833c81430064050409f8032027a284c29d123d0b5e15e82d6806f007c01b4347865a0d1a1a2c32d068902d601080b481670084059417b804605ea283c3330a0d05e6011817888570cc421542d9857a0b62231c3330a1110a6161846285cb0cc421442e3857e0b92170c2bf05c1074e15f82e281d7074c478407381d601ca082c3310209248630c860f8c1e010a48fc56b0b3617220fac0af046107ae0fa81eb00a518f617f84fb0c7a19b4330491d871e14ec247491b8ae202c4118491981560e3247bc8f700a6082c0108023045923de3a888f6922f0f7c42a4915883a106441d46238c46010a173c43905ce0dfa311c6090cd6188a1c9c3df11e90e361c685310725244e00480888c1f198c30749118eae1d8c2098754921f02941c7490d86660cbc24a45f78bee16aa433c231045e029c433490b82e208ba484c34b06d1241e27a85b887a70f4c1e8838a852b0a5c14a80529093008c0128494854307dc424429f853e0a840294905806a01a2481c4d10b5924061a5838291ff136c3f848fd88b2123247dc51506d123e62c185aa91d3116447448f78d02014a47ac5110b5523ce046840b071d23c626681a48c771494293863a91df0d44206837e91db160c2dd48eb811a0e0a474c5670a021232425c2391095239e1c8839306ba10aa472c7ff0ab61d1a471c7e10aba1d1a470c2cb10f9237e2f985430b0123762c488db87e216aa322c64505fd23661a588ce91af058c11b418f8462063c11b48d586760bda080c2330462075408048d384ea08da468c34b073622da467c3eb06d1119e1658466919b12d440248cb82da20e2464c2dd0901228e1d588a28c17182c02148c787562272462c0970aba0872461c51311830ddc162846a917f02143e948bd82e608ba45dc0af046518fe31f82fe9173045c1554467889a119a45bc2cb06d522d629b852d116702ac1c848b182c60612457c3a7024a02fa456c1e1055d22ae165846b0a3e0daa453c3ed074a229a454c2cb1089229e165836e914b049444e48a382322272450c71302b21ca244fc3a9113b00cc062489b859611aa327c16d045d190632785ff85fe17fc320489982ce0a2410d48978466225604680be912716b428c8468912302ac119488f8032006c10f488d88d214642d440db8a8209641ac810301b5222e0b5849f030d01ce03983d587aa036a318c0430522183c33186309113108c1ae838a910f029c0294885899615020f7c1ef00a511de23b85b89107138c22d84728c7705cc24945f78a360da21edc5f70c760bfa09ec5830b5104ee09d80450279041608283db085516fe1a583808b7b16fc28885bc9103163c129487f8a3211aa43ec3eb06d9073e0eb81cf032921ee2ab828b043921e627b85b690ef0d241c748758c7a0bfa30dc56b0461180630d82ff0c021912439c4130b7521c6132880681d303a412c486f853a08c20d7c1ab035e130c0ce486d889a11aa435c143032921a6149823090cf05c402948658aca1602431c0850ddd214e012885290c31164239485f82b21c8a42ec5450b01214e2a188530b01216e2cd825890b3160c42bc4db0b5121562c485aa86db0db428d85aa90a715842b182e490a305b41068232909705c44258295109f14cc11a484d82da083411641018202014a425c295045921260f68052908f0fc4073484188ba2102422c34b06d5210e30a861d8cda1872313c66d0c4d1e0e3c1801290830204009474d8e9a1a04009483f8f8e1f4c2ea87ce88f311e42dc483d851616ea41dc04305fe182c336863c907308bc1198107016920de14182a8906b0ef42c0483386ae0e42418c3ed023e10ea417c5950a8120b61ad854090571164253848e9053045c157482786b21502412c16b08fd208e1ab838a90430fd42d5481f8402206a40ec3490a4518e631c861380861804309481b8ab605ac10d45fb824a0aaa1b0c3610a8117e600385fb0bf120662268468902f001c17f85f90cd218fa40ac5890b51204e02181e70c1219ac3154811895605cc0ca480f85960d9a187c30f002520361f1840d0875) (q (ReplayFast.packedGroup 6 0xb2c43f89aa94370aa415789cd04fe049c41d41d78ac212940eb49fb8ac2129442e441583ca27ea206c415081a20ea50cc117018928460468900941f0fac2fb49ef8d0e148a241c16309051d4e0ed82ae8d031a042a387530f2e1d843ae85eb0ba6286a3adc3eb11f11b6e268813c8d0328443ad86db0d0124461b889c30a812296142828710751b6e3cb876107de1b6a3adc7970ec20f8436dca190eb91a06340842d141e0de436d86b713de1e5c3b0867f0e961d3c45286f902e61d6c2ac82dd0eba17b42e987490ec624440928583070a10fc09e88ed0b6e025419d84bd050a20ea513c4810a3e0dfa511c5d30eb9229651286db0d6e27bc4524681885a283c1bc86db0d6e1e5c3b0867f0e961d3c51186f90d0208f43a4875d0ba628643b1891107de0f842c185550b6e04f425e899a94331e5c3b085d314311a0650783790db61594513820f0d01289e36d86b70aca08bc13a85fb144b1d242f6875c9447283c1bc86db0d6e1594120875d0bda1d24340820f144308bc3a6c2750bf51a06340874d1071287e1178a1d84ea0aaa24ac4ad0929284e2e281d90545283e3cb87610eba174c3b185830bd61d5c3aa8a0f075e26ac3a94a0f941e1d742e985ed0e921b6c35b85eb0eae04943aa89ef0aca1d443408581142612d40e986f911ce00cc04680c2941f1d742f687490db61adc2f58757024a27bc120889d0df11b6e50786da94371d5c1f58a1991f21d8a50ac0ab11660e3429f85c70461284e254875c8db71d743ab87970ec2174c3b1858313561d4c47c83f10db527be3408a130eba17ac3ab8a1503a60e7c4f78754942f0e3c11981d502160a8a50ac3970aca12a42c08547074a1d4a443c30507a2221a509c2430d6e0eac508c757141f17ac3ae4a0d87be16aa505c413082a18c2504c20d0ade05d411b4a038722280c1c54a0787562292502c35707222724501c109016701c405948e7871a0e44473853f0216246a500c2d708e527fe3048603007127f61c3849293ef162c4fb49fb824e0aba4fcc35706ed27de2c6883a93eb08cc4f9c20f13e3083415f49ef872e0eac1d286b7138a1d4a3a6c20d0e9927b614185fa83af1164249814303ad27ae226849b113527a61a5837e93cf225441949e5812e02fa21ec11f08791b6e04286da93c70b7423e48c9889a23224f0c3ed1211277e13a868493bb025c34249db84020a0c40d49d9823e0aba4ebc16b043d148616e852093ab055c18749d388b2124a4e8c08d139f102c34b49cd8502272e08a82aa9393158c1d78822834b07440d246058aae1812413c547104d06960a581a483df07ec0f74869822e02fa302c20105060872071c20b10d100ee07180e701ee00ec302860a938f02fc479843a910f0b641bb45f984760a54117823102ee221a20dc35106a6205a1c1c383070a0d4c2fc841a938b15c405588329387083410782bc883718fc20d85fc8a43127c4e185211035270e2ad816b090126de0b58201136d27062c182830aae16ea4dfc555082616da4dec033111526ee26d846883af1584249848d03ae05e2310c25500da094c12a84c301aa188432249b987ca16aa4dbc55b136b025c10f4845873a21124d9c28b127d26c61d388ce935f14a423949ad87ea23e24d5c3eb0b5526363d4898c93530d3c1b5499b930e266a4d3c40b11d9269607780fd087503b613d80ed055507a60de81e881db03b412a49a3838218f24d0c4530a4522661048898933f058c117499d8c7e11442fc499b933220ec0888287055526660ef82850551265e313860a932b15bc2308175091d264e0f2883a932312f441d462d8412206a0f4c0430c5a07a232ec4e105fe19724c7c6ab0f3a20ea4c6c6950f1220ea4c3c1e5130d190632083f88c370a6430d498b81ea09524c4c5fb0e0d261e09082ae86430d742a0403d807a0c82279c7bf0022003c33544ef89de13ca4c2c72309d21c824c1c08d0461235e13a88d693030484062497f823e0aaa4bec27d0f1d25ee00c8017018513ce27987f092f30b04161854092ef0c94194843e92eb044413d82aa92e70284060497183be09e4154496f81e203cc2dd496d8c4604aa4b5c32b065216da4b4c2b90576148a4b1c58f082e258a4b3c4f5091d25964ac87ea92c70a3c2dd49618aaa1f724afc5df0f9922ae1d488aa92bb157c2b2874692b71f9c4acc27d0bf502c6058839092af04941574955850a0a1c2fe4953822e254613e82aa929f0b2c17a494d8b1e09f4439494b811a03024a4c22f0466041c4a3c0710169251609281170dcd250e39a8011001e196a058c0b108560e2a4a0c1d502f524fe2c78872927b123424981d708c524ee24681d71273050c0bc49378bbe1b3249ac33b066e24a2439c55510e524ce22684809263058c0c348ab894222aa497c3a9018124b62a487f2925709ac3774929881e105c41d4927805a048c06249258bbe1f9a491c5e3123f177c3bb48f1869e0da243ac5e30b961df242dc8030bd61faa429c5df0dd91e7e263879b8086199427d47978bbe1d723c9c0d51086027a3c7c1e105511e2e008800f0e991e1e22585228f07004400786628c730c9c31c82de8ecf15842b187d88e63155c10d46e187e2047c07146bd8c26196234ec59f07b91a5e1c6838f0ada074a349c54d08b61502347c20b053a216a345c21304220c32343c205040e) (ReplayFast.packedGroup 6 0x2f612080bc8f0715c445944958ac2125231cc01d0c71040e2b28102899b15c426647518ae22a52296ca6b14b113be2748a4889bb13bc4c244d58ea21e2a171c7bb0f05074e01282e282f700940e9414b829605ea04cc55f0132130640582898bbe201204cc55f0132158c3f087d307360a241c1cab90fd90a262af80990fa6158c46c87e081cb27ac3fb40998abe15843ff895d01ca1c4c0b585630fc215444da808501310396072895d0abe158c3f08099010a1b4c04b8551010618d40a289df098103962af87630abe026407280830c6903964ae82090abe026404286d30ac61f8409f81530e5223142af80e50fee25742b087ff0ac61f8404c85510512126c16e844d0f821aac3ce80850da6025c1d180c108d22ad401784d509ba0e0a260c52d0a6603a210fc2770d09039604c855f0106055431a40998abe25743798abb013220140be87ed0f821aac3ce8a5b0efa047c2ef880b108e0abc1558059050102662af8099101625742b087ff0e2605ac3798abb0fda15442978875023e09dc33f8263115a1ca206bc49f030902662af86f315761fb43898a6f07e2157c4ae85610ffe158c3f0816b04021f04355879d0aa2047c4e6862d0a5e09fc10f809901ae079415740d78c1e184c30f85af0b5628a426080d70c8a0c74072462d84ee18b255dc55f157317ac4024ab787f610040084ab5859e11aa4dac6d3040226d2559c3a3017d2ac63e783570fb911a6226849b08d127161cb83ab073e0e9436787dd138a1f3a557c231155b02bc3314aab81061bba554c1730ade274a553c17302aa13343314aa595321c92551c16d0cc52a86149820b045d2a7e1198a9b841a2a6a54ec571099a08cc10686629537083c3314a9982a6198a4cfc20b133d274e25389d294ab129c52a4a0188de270c41349118926124429e807b10732a1c41c43c388b2123449e830709922802170c45907860b84246893d09961324488847292370a5448d80528537082c0b8829b045d0b0e03882c2952f11840b7848e8c57158c3154933893624ca465c00d119520b64168978952b0d7c05783948c57151c3154a5782e6159452b848f0a4e1602549c33b024e1102548c33b087d2a3e04186689193126c464481785920b3c40b4a8d882621cc28d837e820f08cc083822e9517160c2db4a8987e2047c2204a878042008c11948cb841a232a327c20d0c9d02d6268847280f301e405a4a1382e6123c1178233020e284a542c1590e3d2a0e2a98285150313e42dc4a7f84ca19fa53ec9250fd529ee40185cb100929e627a849094ef257c3e84a7594e229ce2f685e3100529c63bb85df0ef529be52d877d0ba61dda536c20d041e2982535c5eb0bde1dda534c7730bda1fc2533c5ed0ee929963b785ed0fb5298e3b685e30fa1298632b85ed0025297e101852294bb09843594a5b8bae17b44024a598ee217b43f34a538eda27c62f687cc815b083c14a8053015a08c2081c56b0ae2202420987dc816b040c05a490d80560312424c20b04611a0610681750465073e006815c817b02f429584ad02e618ec11780250466150c0e78681052609cc0a982bf015e0b821c3c02504660e1c17041cf84a205cc05e852b045e12b4293848f0466041c1588a12817b05cc25681cf017a2124117853d041a294a424c4ad109205cc0ec801f0926221601282e0803f05cc256848714b2007c2868194909305cc256849510920b8205ec1cf02e6002405e82e1092902f60b9820f045e09d411980a3020e023400484ad0b020e5c48685c500f617ac2f685df03de20440138885017a1b1c50c8770817b02f436988bb0da102f608c80bc9177160c46d48858d5e1b9c2fd86dc80f7083c11781d90b8a08cc03d8a59110a118a0e7c173039e133610788ba839f12b42c08a5702e627c40ca81cf0a1a05cc52c84cd0925296629e845f045e17142314a5782e612b424a848f070e14f41194a5588b20554529c2bf092527c6256858102e6007c266c38713e208ca00fc01f02e612b424985350a7a11844bc407d8416158422c84a50a8a124c49e848d02ea1674266854104b201f4160484f8ac212b431d8580845b213c1164a5185ba1554209847d0a3216da278c2030b120952273c7bb09ce13c43c143218b3215a4190499d801e021a1f1c58509a616a211ac3e3081e10ea0fbc44f133907b612281f703da0a5402980a70469293e0558571076220ca514c3e7145117e62b785f88ebf19fc3af4a4d837e110421d806101fe17f223fc1c1037a11fa525c2ab011a234a524c4a3148f11642a48472948713fc22f848e91d3128c47440b981720aaa315c3af0b010a0613f82810c2618243158a4307c20fbc32281e7148b161426b85a89487182431585ab0b5e16142c3883b09be079a520c3eb074e17da51fc283147b155c4ee4a3b89ee20ea51ac5470ac60ebc51a4a39812e030a51bc28311d928d62c084ad03a62642519c2dd070928961f083ef0c21288e09180c294070d5c50141d583aa05e24c8c357075e158c501479785ba24023a7c5570926058c297474b8a8e20d233fca230ec62894340872b0f2e1d8433f874b0e9e0a0c15482ab00be160c2d5813d0636155c2c1852f11da16e44b781c9078e2642518c4b310b928be2d585a906360f8431f4a2d8556155c2c185ab086223b2515c3e11453161c2d5487f8942))) (q (ReplayFast.packedGroup 6 0x9342f587bb08b204f447c84d1063611cc16a87db0f6a1e4434f83570f7e004c106899502ae15042658723002229141e2899a8f7f01241ab869f0f221ed405b8009015e020c34b86ed084628a44ce84bb13351eee3b583b915a61dac2a384890aaa23e41ef87f10a2623041ab87da8f571dac2a38489140e155428985110faa0d5c1d787ab0fc612843dbca0d11811eae0248459054a16cc24485a30ed6151c2a88555140e1f541d785f306ae155c39d87a90f121a5409e88f909a20c6c23982d50f56266c25d84d70e3e055c3368009041e02bc007854107b21a5a3d5c04906ae15441e28a2901621b9c0128083057a05d452180108ed71224503876b0f561f1c45587bb0fc51eae3db87aa8f77151422c84a501691ede45587b38bd61f323d5c7ab0f5f17ac3f847ab8ed612242a28459094a17ac3e680b58a2a0ea41b5813d058a02d23b5ca070aa61f943a9c5eb0ff11226503848910b6201a244c489140e1784492459192a21d7a244c753140e0a940be85550aae154c2d980b70aa21fa43fd87dd049e1d0c3b584ef0f9e2ac42a583770b22002410780af099a1a5c419823102ee1224212882f054516462a58663010e083423085410b22164c17182d504da0582277c51509de0b141d4836a89df13bc3d3c8ab0fe513be2a984ef0ff51dae2aa87dd0aa61fec50387e90a2a0e5c1d687cf11561fcc1b582c509df13bc40047538ea61dac40387a38bd6200a3b5c3df0806178439a87ce8ea7281c53e87e88e6b14541d4836882a3020c32d82bf02a1137626e872709da200a204c7cf0dde1024403431588760c5421f4701841608ca161c02105851b063fd84b50ff10cce2568561049620d2198c24110c90cbe12e875e865b0f7c47c4309882620c212fc0970402275a0bcc25f0ebd0146131875e80931eec02883090d82092c12181790f661cd438080490ed61edc2e989db0f850c26024876b0f761edc2f587ab024a0c24196833300a215ec3a9850e8093014402487af0f760cbc198823d048e092439a81790e021b043d989b70f4501463dd87b700a217b43b547a38f4e272445587a28e330464062405180921ebc3dd83090f6e0cb41998051096a143c0f885df0ba61c643df88590f8501463dd87b700a22bea344c34b08260c0616e837e80a31c043dd87b700a21cd42e987c302f2276c3d941798f761edc254817880a31c043dd856506021eec3db85d30f8617ac3d580490f5e0cbc19884a110fe1e8c2a389c90f4e0e7c02886c1077a160425487b3089a0b74344477f811a0e12344c8f908261554191c3df11820d241bf405188261554250877f0d120c8c09288ed0b560a1414383e107de2a74446404980920c243db832d06661eec257850f00a217b456081fd034e1c042ef87bf0ba61f0c2c185eb0f5623f43d984650efe0cbc19183310eb61e8c4e487a7093e16a452885ab063612f41f0865c95831edc3dd8333065a0c2425785ed0ed6177c3df850f11fa1ecc2e987c30aa617ac3d581db065e0cc43ad87a313921e9c2098ac115fe090451b873495ff21741de89570d812b063db87bb06660cb418484af0bda1dac28785d30f86076c2b28ac095f3028c1194a0b84ee25fa26ac1e112ad0c2e093861286132be43dd4179865e01441998561091a282c230817886030c24185833106020ccc2c4858309aa14243e14afd83c620ea57cc7b715f22bee2ef87be91fb0cbc199856111f92be62e986db0f85063e2b2802714620e5c061808d031d1cc610082830e612bde30881dd03c6182a560c8370e6908261048ac095eb18ac4424af3820e0a6c0294af187662212577c0fb017d2bb63e686cd044329043f342198442145c10c4aeb8ade05d450480c9045d2ba62b2823d15412b9e30288f391e616ea572c56504862242571c40508912b863fc89db0e812b7e3898add940e1b4a56dc58310e5125e442849695b31c1c382871115af104c4764ad58e1a1fc424e87f895a712843f84ad1876e2212567c77d0baa1dc2566c7470baa1cea565c80915931fa4563c5d910012b163fb85d30fe12b0e01888d495830a2c3984abf87d621520e5c5bb039616da55ec0430cc92aee26d85ac9287101c1ff89428b5b16242d6490f86be243a54ec39f0826134c54aca911075183e307861901412a363fb82830e790546105857106ae20cc4e480b1004204142cf882704b205441614a5989b21d361f785ae8c47160c1f1813d0b5613641f0883a829305d42b0820d0f92294c2f587c70c461c0c0a48a09045e023412186c3024a0eac01980c2829317ac3e384a914a605d42b08149092608343a686c3048608cc05588848c4712a44ca8a770a021f4c0a988590e3513ce27584e309e504a6311812894af09843af496782c6259a526c9ed0e8913960d084e509fe133a524c2ed087d28d61f6869d86960e641b440d981b21a724d7c53b135d0f0e2b083c2916712b445940bd8ade02f2505c32f066612421e1c545078528164bb8a4c93bf158c502481784722a7215ac2b5102d24d61948934936b1554546407b8ade01ea4c7c329141526161238a34881b0ca42064915865224524aec5550b6d24a61948928815b002405648d98732236220dc2b90835232e3e0898e816315c40584101950e0402459c24114ad21d600588ca909f161c4dc44678936119a3c5c241109d) (q (ReplayFast.packedGroup 6 0xe5c01e85550a2a1c143838711075e233c38140ef80c615542a885a30a8603bc2ef87db14fa29d41c48487824a164222fc51504fa17ec45b87e2871305cc12084cd116612b4105829b003e12220a8c3af15ea2442077c03d0e0e00f403185550e0a0ebc38180ef0bc61bea077c03d024a13bc4a883ed09ca1be2031c55700c603bc09ac5eb0e8103be2ab80ef00c61cdc28a873b074e04d44678744826b155c07780630e6e1cec2f1872d024a13bc4a883ed0ebe099436c40638aa6018c3a9855300c61f9407787cb074e00f42a8815100cf145445b4063809203bc01e85550aa2117c033853904821e2c45984ad02e602f406085ef0bd6009424386710a56284c3e6880304662bcc1d48389026a018c2fb83df089114e6033803d0a1b17ac38640678aa2155401e845f01de019c29585430a8a14e4120878b02e608cc046850d04431f3411088028a1b09040b984cd095a22cc2868195004e0afc49781488a7300f407780670a8614e2033c0c10e1a1c0c38385df14821c42031c06300ce0652312c3a9116d02d622c80b48a731454381870713621c42277c3a711f5139613286d488bf1c1417ec8850f1503be01e85550aae154c05b854701de0bf433e87330e5e19ec37b87410bd6177c39d89850e8a1cb409283ab11ea0fc41f783e10db2020c06285fb0cb600bc142828702a620ec522871485fb151c01e855305fa1c2c360833085fb00f42a380c10dfe1bf433b870d0bd6177c2f687070e221bec09283ab11ea0fc41f783e10daa254406285fb0df200bc142828704c220ec52286f483d30eac4e341b5895a18aa0a8c70b0fde090451840ef8e0a1f6439c80c1895a0cc201ec1b505fa1de440085f102a206d43f982fd007a1a8c3dc87e9075612840198513124e03040628189030e26ec07781e888070f642a0403d836a05443f98555007a0d8c55887dd05fa1de440384030942152c46183ad04d61fa445186ee836b054401e82fd036a13942ab845f0bda1d0222fc55514ca08f43158a690932117a272c5550ede1dcc250845f865a102221bc45f0b3a1392204c3af06ae151c46141b585fa29d20a8c15105fa1de40da83418fd217c440041b582a2154c3fd839303690b7e5558662836b05441a081b50ebe0bf43bc840907560d0401981b50ebe154c0a887fb08b21e543dc803d0a9a1554288872510aa29142d48a2f09a218dc23982df058a0bcc21b80c48813237413386ee868305441a088068807100c20488a30fd10d060a882fd05271de40fec5e7100106d62a981510ff611642aa803d06c62ac42ab87430fba0bf43bc854d0a221544149820b0a8216542ce859f100e0b8c50682d50a9a0ddc1cb83ad0fd200cc38c86ef0106198c4a58a0882a30bf42a983410eea00f42aa876f06ae11642ab872d0a9a15440a88a6d0a8105461a082fd007a15543b783af09de15442a987750aae1cb422c84a50c56089c2f58771075629d42ef8033004a0d5c0be85b30a2214e44a5869707b2236c21586dd009e011408582371412122c0a8830709c60d1c28781b503f905461d781510b4113be1a082fd0eed089e419822709250d0601e854d0aaa154c2d980b70aa20d042f7823d0bda0b843ec8357075e18ac0bd8833139202c401083d907a228041bb42e18a9a116425289fb0c562bd417084e18046124a1a0c5530aae155401e873f0e7212940dcc2b30c5500f601e82fd03721db43bb85df0ef613bc29641b9807a154c0dc8557007a178c1a0823d09c21f3431289fb11561fc2312c5550fb6200c1d987e709df0fac39a44e18bda00f225dc3eb11f512264fe823286831d143a087370bd61d6c39d41b98bda1fe201ec7cf007a13bc403412b80da035442180a0807b1e9c02485530ff6116432f88f907ca0f7c09e831b09a2144441086ef0a2a26c43f485570e8615543ee82fd0ef21a8c3ca87b90aa200cc1d4889f01820dac077808d058a122423989af0a560e441c784e1004a1094211896d025606e431280530c2212ec26b82e30e4a0d0401e465f85fa1de428a89b10a22208437788f907ca04f418d84d10aae1d0c2a987fb0f2a1ee42a8839706d60b141658033113e1fcc06080ef08b2023424484730a56138409586250c22135c328c2670e491386024805500be060c0b182370926009414a44898ff60e4e251880085fb05f42aa8557016e0a9424483930f721e54351824f05fa1f3c4cc8987027a23e418d83e513360f8c26b84bd0fe61c9427083970066227c060811102ae17f4331861700d60282270c7f30aae1d0c2aa87dd0aa2055c3318009041e02bc11882750b7a0d7c4e742fd891223e4244813d063600cc2ab83930e8602dc0be82a5049e154417e8951055602ec3af8275011a212217ec98713320e4c50383630aae1d0c05b817d054a093c2a986a30f72154408881170c26194433383f905fa0f1c27d85bd04ea09f4153875f133e060a1c9c0490912281c2aa85570aa61544019876b0a8e1eac3d8869b0fb21cfc3f2817b07660d5c4448833011a008405787bf08ca0e4c4fc80bb05aa0af40908111138611740088541097616744cc813d11f21d7c309831b12fa197c2704393872612223dfc5550aa61f641ab85130fde12843ddc32d11811eae50387ab094a12a43dd87e68f5701243b5854709120a940be8555016e15443d583b90b02) (ReplayFast.packedGroup 6 0x19e03385110b2600f41ee82a102a206d441f85a909a214542a884ad0b020e5c1b582c510c2189456241b5959a156c2a881b508be17542c084ad0fc9164e033803d016e10b452085930fa6174c576459382a20a841ee803d036a174c2c987410c56156c2a7c4ad0d8113be07d80c282a3019c2d182a107ba13bc2eb86370a9e175c2e980b70aa205440bd8655075e272441985c7015e193c32b463789de17542e980b700ce2bb427785d505420f742e980b70aa205440bd87e70c6e04941d583af13cd13be01e84ef14dd1be637c87fe89df019c01e84ef0fa60e0e520838289df00f415083dd0aa2201425a85eb15ea18ac3f687e1024a15643ff817309dd06d63a3855b0aba1ffc0da87e082a30304256817302a11a5e254880485431a5c150872d8ba617543f346978d2e174c01e8a6f140e1c3238cc08d0dff058c13a822c8d2f00f434b87128df315643f04697807a0eac019865114dd019e01e80670ba629ea033c03d00ce202a33ec1e10311197e280848e8cab1dbc2ac87748ca3049406244098a22283420446378ff217e62ac87da8b271d042ae87da88bf0ebc1dc87d50aba1cea1eec03d14de0f742ea85d30fce164c22f824102fa0f742e987b50f221a7c10b87408b270f742e985cb1005153e01e8515159e1dec4d8876c88bf117c01e8a6e88bf0f7422f84bb8ba61c3222fc3dd0baa174c50387e688470f8c41d43dd807a0f7455c803d10160a841208747048e1df40be87c10f3a1aac3f68217875604944ab82ab042e0a0401780c287bb00f415082470efa17843f6812504821d1c1d580bf042e0aaa150c2a1007a296a1aec51111b50a8601e8713157200f43be8a070fd9012602482a0863f012455b41ed809207b2056c04901590a7e024891a852b012447341f1809217e20f7c04903dd003e024800e8023012400841eb80920a520ddc049053d046602488668203012447b40ef809207aa05ac0490201014e024805280cf00f4144406387d6203a01ec0ef00ce018c0dd803d0e1e02d42a987fb0aae1d0c2aa87dd02e613342a8811914aa153a08cc5550fba0eb408c40ef8aae018c3a185530ff600f438781730aa206ec2aa87dd099a03bc52a87f281df155c03187430aa206ec2a987fb007a1c3c0b987e903e21de4550875f01de1fa440388dd10b2194437741f18aa2018c2ab87430aa61fec01e870f02e606ec033852b144103be0318067075614542a5854901de1f3a0ddc063007a1c3c2a987fb0aaa1f742ab874300ce14ac29381730f2a1ee42a882390ef212ec21680b5100e06ec1b183a90bee153c1f983e5094e123c27a815914aa1c940578a45046e17fc13a8655055616f4088841e8377018c3e7806300ce15543ee84bb075a00f438780b5023315343f988070a5214ac29385570e86154c3fd81730aaa1f742a8885910021c942558153091e13d433180af07b902d603180670a2a152c2a487cf0c4a1fca033c063007a1c3c033811900c600f438785530ff6019c403851503760ea445b87f3094e02d20ddc06300ce201c01e870f0aae1d0c11c87790aaa1f741ae86a30f2a1ee428885170f9e2ac41d681f10ebe25444ba88f9027a09f4090831b04a6095415484c3079606ec41d41f18aae1d0c10588070aa61fec0b985550fba154447c813d07be13441bb80d10fe60b644008859063e12ac392815303e2198c28780af09ea0f761c78237081609d42de435d80c6019c01e870f097604662aa87dd0aae1d0c2a987fb02e61334403855114aa1fcc42c8aa481a3116416a85410b3a167c17140678aae018c3a185530ff600f438781730aaa1f7428a855102320ea403384cd08bd019e08c8063007a1c3c2a987fb0aaa1f742ab874300ce0ea428a85110a2e08e43bc86370ebe09f447d83df04aa0dac45b80d1058a1fcc2538a4709ce108c1ae859307b918de031803d0e1e155c3a181190aa2154c3fd85550fba0ea428a820b0b2a0dac45b82c50fe6129c22c8a470a820d74273445f94aa03be45b87f280cf155403187dd0aae1d0c2a987fb007a1c3c07781190fd20e9c2a88aa700ce1fca028c0510e4903be08c80630fd20e9c2ab8743007a1c3c077845f0ebd046603181190a73179440044e584c61c9208cc0630fd2155455884bb09ca1d7c4ac87790fba155c3a18553007a1c3c29c8119125514e61d587fb02e602fc046881689cb155403187dd0aae1d0c2a987fb007a1c3c0b984cd0aa2082c2ca854108c2198a25dc55700c61fa43a1803d0e1e12ec077875e8977018c2ab87430fd20eac22fc20b00c600f438785570e8608e43bc81250aa61fec0b985510bf609d444a823681df08e44ac877880c7155c077806308be1d12031c55701de018c2aa8739075e1cdc1d9873b072e12ea22fc0ef0aae0e1e2ef87408293098c38a40ef80c60e5c2aa855301de1f641d783b30f961f9425d87fd0aa603bc2ef87f881df018c01e8555016e154407783b315e21c1412084ad02e615d42f5891081df018c2a884e5048212b40b980ef0a560e1c31d40ef829213940b9824101de018c1cb85510a720e24266875f14aa117c2968a0f14e914e603183970aaa14543ea88cf0fbd052627281730482018c2a88539075e13343e68a55029219d229cc4e5048205cc25685550aa21f143ea8a6515ea0494277c4930a7a287a272c0ef00c6)))) (q (q (ReplayFast.packedGroup 6 0x5d42494515950e06ec08c4513807a174c36645038d260c4a245c0850da9122604286ec871b0e941cf87c481bf037c1c688090aae1d0a1c6c48915720e32244c557026a0e32242c8e50893154c2ab873e888f09b4394438d871a1fb401e8191088e177c405851106ba16ac37983eb117d111e1c68804888b09b438a438d8aae1cec01e8191071a177c3a288f907d60fc439b8409810a1b621c6c5570e810b5e47185570aaa1ce20c8c6d30aae1ad206fc03d0aa2037c0c888090d9e154c2aa823f0ff61f740b981db81562a7a0c8c1db05ae0efc2048425032214a442d4191877e10940558241066205ec3c1838d0a7e111c5728191019d10960b980c10a562b92204c3bf05fa195216bc86f03b7090401e855103b60b5c1db80ab052a0bbc198852b15ca0cfe0b9817a85df12b40bd42d7807a076c12085510af612b40b988b3099a0b5c2ba88350a06007c3d3848885af00f40ed82410af612b431586c30da61b1c0608543044f1d6c36841db8482154432a84ad02e6102417e8ad101df18ec24984910a7a08cc11780a303b2007a06fc03d0aa2089c40487950d4a1b3c3bc870f0aa615543fd87dd0156236c1da8539100e037c3f988f910020f7c09e83e310b2134426c87250a261f3c5588a4f05ae0e3c295840b084a0bbc07781db090a08dc04282750dde0aa42de8a2913450b5e1ab84a11185037e11388090ef2236c29c880701be21220edc4450a1d037e2a987fb0aaa1f7401e86cf01560ed425184590e1e1a942a8813d09a2037c29585290a9a1e0c1c787cf08161094177848f02c605dc02982d70686076c28742d7830a0b5c0c142ef89ea122c46985bc85d70aa446b818285af145417782ea81bf23e409e831b09a20f7c2a987fb0aaa1f7401e86cf01560ed425187950a22218454d80df0f9e0b5c41083e5067e1bbc0998449081623ec15485bd097a268a47dc27511ef282428bc07f0cc5037e2aa87dd0aa61fec01e86cf0a22145c2a8835701a202143af86ef04fa254406f82549093089c40045138a26212246dc22710121fa446d88f7100d239e1f588e70f9d23de47b875b0f9d23de01e86cf11eb23e4473c3f110c5236e11387e910121de446d870e91bb1d7c08f895091b722543778051823e0abc4a881e100a1233e0b182db14f12256132826d0ebe25f4392485b82f61e0a113c2270bd6201411385eb0aa61fe411385eb0e1a089c42d886f077e17ac2aa87db13f620bc2898ad3112a226c3e64895844e216c43783bf13f61eba417c82f0c5521be01e880e90b7089c01e8243101f17ac366457786262182204c6d30aaa1b12170c4850529089e01e8551044e203c17085f3044e14442a884a908121d2c2bb87d30fda26ac40545778aa2089c17085f3095210243a584750aee0edc05589fb0b0214ac2948ae504620e3c0b182750816042c21583c510b61c1c433c70310cb1d6c388485b8a26216c43287c710921f8a432c8f907d60fbc3c087c9094216f40c283e31345216e28987d10fea212616584a108d515de2aa855109521d2c3ef87d509731d6c3e24409895200f436386d30da21554362862b08110b86113803d0aa2177c17085770af619541db84b911bd15de2ef82270aa220d442483b70156237c2bb82949093177c3ed85551009210e04286f2907f0214372482f949e15de24289f315c90b862ef8227007a154441789fb094a0b842bb8835807a1b32417c551101f15ec32a86f9876e02ac0bd82948cab1be42a985550fb115ee36985530d9515de56883c285c327ec1de82e0844f00f412186d30d721b1c40786d10be6089c204c75b0d85089e01e82430da6155436286c70d62089c36484a10811089e2bb857d007a090c2aa86c506ae154c365857b0aa2116411389f30a8223e41f886af01061ac432a866902ea205e0ab8a430d660c4c4be859f0d6d195643084ed0a161952407c03d048624da2cbca9b155d0c7e0b98596836b01c4331406787f60c7a01ec1b5007a019c56347c3895620023dfc0830cc51eae3ee85590ff51e9e29e817313e6124a2cbc12b045d00f601e8597036917d626888148b2f019c2ed88008abb0564392455b8b2e1a4a10bc4590a8204ae0b989f313a500f60da80670f721e5435187790fd21e9c2ae8379042e1fec2ad83ab024a00f42888517018a00bc05f8957055616a42d5835d01f606fc18d83e10c6220ec09584c304ad117e0b88052842f06d403387790fd21e9c22f817d0bea12ac28087ab0e861a8c3ca87b9042d1eae092845f0aa205cc247853d07561efa2fac0670f4e168c2fa455d824a019c22f85510fba15642ae83a10ff61d0c0b987ab09561404247853d0f7f154452580be8f57019c40047a7836a019c403878b8b9a200218fc401075a0c7c00782bf10451dae1d6831313f11d4e00780110cd91cd627584ed0e6700440ad4655932a056a31bc35f05810c4e16a8313001e004415e445f80ce200401e80671012176c22f4625841621ba19ac33505ed117e033845f085a00f4565436b82ea20e2175c2eb06d5164e2cd820b0a81117e033870f00ce1de41eeca070fd106d6033803d1011019e0da80668543174c3e64221804200941c8406780ce151c2a2803d0a2a1fdc31287d2836b019c2a385430ba6175411041518042008c116406782a200f42c98acd0ab6019c3ff85d30ff1) (q (ReplayFast.packedGroup 6 0x28843e446898d121fa2517c2ab0552017c0ee812891eb01fc33646ff91da23d43ef46898d121de228fc37f0a36147c2dd86ff09011a260ed83970d121fec3e783b115da0b74209877f145d2bfe16e8afb88260e12517c7cf07622bb40ed87fb084e0e5c4dac23f11ea09d442689138102198a300c4f70c0123d616e89b488bf054422f822c8d130d8c1e080ab0ae2076c0bd8427072e1a2447a853f072a102c41886ee91eb0d8c0ed84270d1208fc48983c1015615c40bd8397046605b4377883108160e543a882c091b316e454184f712511a261b183c1015608fc03f8a9b0ae22a8c119442783b60e5c21387790efa1dc43ba83b7077a1dbc344876c884f076c21387e90fda1f943d487890e0e090c1db8565077a1f543e3834b05ba23d43f58583145e1d7c13e820312fa04f447c831b07ca2bec46c865c95f713dc2dc4a2f872e1c1c4d686e7145e29e247ac9250fd123662268522884f076c21388f51012202c1db83bd11b21f82566c2610e5125061058701128208c2517c20b0f1e09d4508823091eb2b341cb8215016e23d41db83bd15da1c0c3e587d10f421e0416e849f1176294437184f7145e1c6c1308af291eb1f3c47a8806945f104c2c1878f050e0dfc1c28353013a185c5174acd86c6219c27283b7159a1d7c3ad89aa95cb1d6c3fe4acd872e0edc2b2824306c61d6c2dfc5bf061123763ad87de89cb1d6c403442783b60e5c27288090e261ffc12183b7077a1f843e98185893e0b7421381e11202061438c878e884f28d421344e583b60e5c272870f0e160edc1de87050d121c0a272c1db159a237448d84e5076e0ef457689850e36098c57944e58f9e0ec43ee898509ca2bca48dc6ef077a1b8a46ec39712360edc57286e5154e2372572c41310621a243754aa784c62a9a566cacd15ca2bb41328af3929a1d7a576c7dd077a1f12572cacd06c60f04567c2650cfe25f44a6826d0e39052e0e8814a959b0edc1d8892a958b0aa415581e502510ae637188bb0fa10ade15b82b90f0a104c1bf4ac184c21c9a55cc2610e35186630c809c956f016c09440ed8b1e080c4a8897101da04a413e805f05512abe16e86ea954f1b944c2871c954b148c12a8257089e09e44cbc99703352a7e20981730ade21cc2db827509ea08bc29e8496823b04745484a9d83ca2552087c10f023617f253cc2610e3d00c60f28031031129c614389ca93d3104c4f44a6d856e26d43c24a4b83c206120e5c1cb10751d863ef894d0ec1280621583948d0315bc340492f88261d6c44ac8310de1076e44a80ef0d4a076c1d88885100208fc0b9856f0956124c29e8233020e033446141db81de08fc0b9856f03b60f02077c23f02e615bc56884ad01dd2256497889514020ef41cb8a4b0ede1dc43b68a6993c21b72525c3bd14961fb43f087d3146a1bca525c3bd15a20e5c52587d50f8e1b9c1a588b70fc60f0c2ef89ad0fd5292e1de8a4b0eb6299645d86e294970e5c1de8a0d0612177c4d8867f143f098c50f43098fbe1f4418486f094431f5c18486e8943f1c8c4c286ec941b1c1438183090da928061de8ad104860e5c1b384b98efa1dc43b6875b14e10d9e2b784b90fda1c4c3f087d306960a2440583eb10fe1fdc22c8545094a0f0c246850b10c20b141b344b98ade11d425c87890e0e1f1c49287eb0b061f9c2548575138e1c7c130867f04fa28043f184a1111a213c504c4d309b2275c2dc4a018952266e22c8907091912e65008a0909721d6c4cd871b04c2279a504c75b0e0528062b789fd0b7e19fc4d885df135516fe105826504c21f7c2df872693fb1c1438889f584ca279e4a6867e93af266431e49cf839618f42db49c7834e056a1e1c4a5078526c64a687da935725343ef499f80fe19aa2dfc7d103c2104c1548275046202342df499d80fe192a33ac07f0ce9266e2b781a712c21f24252857502b522563f4877910121c3c44a898b8dde22ec0288806912b021444a87ce930b047c456496d90621f3a4b0c4a112b3136c446492f876e0ec43f4877910121c3c495c7cf12372254488c6ef023e25443af89ad100e23f613188fb915a1c9244ac75b112a201a472c58f040609f412a46219316188246dc4a90be515d6230857485c302bc17084cc86d700341b548bf92c22022007c011001d14462888a4e909308fc0b989f513a51be611f81730459166645f86f2888f18e417b4427888e1bca0f6c17303d906460b981ed0329037e2cc84270b9100f60c880df007a174440385dd0fd20644424457b9536198c0ba822e8a23020415f403d832200f4367880901be0ac42ab8743047615543ee80ab0aa22a6c118412d826e04b402944859016155c3a2419181be00f42a885ef0bae0644288857b0caa1be4242482f9016154c3fe451181be00f42eb81910bc617b42f782a50a22236c52d86cd10061f9c2ab8741105e26ac52948e38156038a46dc2a514b6155453248d991b21f4a42dc80b0aaa1f7a0c8c249047a0642334c4eb09c60b8a289c1550cc5037e06f885a86bb218c3e7400f801e19a206fc0df0a26172c2ea85d30fce200c288835c91af098c37a435d86ba16ac37683eb010a1f32469c1731165230e0f78810916708fc54f486f88020b8a424c03d0d9e1444424485b81be00f436785b30a221e2c4038acb10930d742d586ef07d620d604287ce8aeb) (ReplayFast.packedGroup 6 0x40c025804d047e1594151874b096a1f9a151c7c7009608fc2b28a310fc627ac3f2404b80960bf2026c0510206032c02682a3052a0e7c11f856505721d2a151c98b07190136028823f02061594026874b052a12d4151808d0fb62bfc36042a3847e21440f7c08100250136028823f02061594065804d131607bc2ef8309125e109a0f7ca311442237c58488a6809b0144065804d03de00d4042838d01960144026823f0206159401082a30146029c029829b0cfe26c42b2829b0cfe28c42ef894d0fb21f5c3e2864b0fbe054c23384db0e3907be0658051009a07bc042838c83df02140658051020608fc2b28021009a0a8c053808d00fe0e0457f864902da1fe425a81ee8703029c2b2823f133a193c58182b9896a1f6a151c23f0aca2144587899c8207040c3f44295847e15c405588510a2101362b8804c8207040c403829511761bba14ac8070eb620d20e9c4f5092d054646e87c482071de406580510206012c3ee839f0fba15bc0b988b3011a08fc20983810a362a7a0a7c1730ade2952025c1730ade08fc0558295099a012a026c07f0099040e02881510ae2074c0a787fb0fba040c15182b883df07bc0ca414f82a215c40a742b98f9e0e64344415185720542191c23f0156076c118415180a208fc065817b052a1f740a8817b0ff60a8e4e28aff011a26d20a8c38d0fba104c344404d847e02ac14a804b90a20afa010c0210046012c02681510e020a8a15cc0cb00a208fc0bd8295029f099457987dc80a3053c3b882b90fd61c1c02885650486032c19189fb0fc616fc2a387c708361a543d480b701ba216438f826101da1d5a2dfc8db0b01106e4d686e68647053c3f28051019605ec3cf87d5064615142a387e313d61f1a191c14f0e0e127c15c87eb0b061a543c487a900a2159412180cb0b0217cc25787e3089a27ac19186e708d22ad44648a2907c613640b2863f083627ba191c0850f8d0ae60a7892500a1053e0a782b909160c8a28fc77f0a3d122e3bd808511761b72191c14f05721dec3ad876c857301442d18a75029f01442b2824301960ae43a5814f0be612a425783230e2222ec245432382f6293c191867f04fa24fc13e858f0fbe1f6434887850fae206426c8951024e236447643238aca090c3a584990a8e082c2df80850cea0c8c08f88fd055609d4117816311910c8e20986f10dd62abc226839f064623e233ac7f511761ba22dfc17b149e1f7c45d883e829f053c02882e18bbe1c320a7c0cb00a20ae40a785df142e01442ef8265143d053e1218081029e250215cc2e110ce19d4065805104860ae44fd82e10b7e1f143e487d113ce22ec3718859157116fe33a805105c21d6c2b2824313561f7c33f83990b7d19d6065805104860ae4170856501561a042f984a90b0214ac2948231071e09d4205871b0fa219d4532471b91da267c1d2889485730b8443380cb00a20b844c5856504860ae442e8a870f961f243e8871b089a127445d867f13762ae437142b981960144170898b0be612bc15c867f0e3709f41c68a870f961f1420986fe857312bc54387c90fa2258438d826105712a1e572875b13d61fd2170c0510bbe1c34065805104862a1c2b285430b02177c1708a1704860e344fd85df0b46099451088a714ee2a76209838d1609229e45387c485c3159412180cb05c225b2543c98b0bbe285c13285df0b462a9c53b8399160d285e4d8867e931705ec3cfc56504860a56055829480a31fa40288778819303ec1c040518e1e0144042898a80a31f3c272870f01921fec35187b900a21bbc03f8a9b0cc62bac13a878f0e4a09843af858f0406254408a81270b72094c4cc879e92db15bc05582950d020afa47ec8bb0ff9032606487e8821f266408782ab153a0aba064c0c90ef1203618a880d1075032606488fd161525062b880ab06ae076c50b823091fb23f4064414f8b2a152c105857101560d5c3808a8712f2053c2194871889a12744dd442791761b92064c0c90ebe1f3c13e858f0e1e1a8c3dc820312fa25442138115024e01fc2dc8a830086198c44084f70c5204fc0cd40c9819211d44a087dd0f9e0e64209896d10e21bba37ac2610de925062b880ab1282050c380491189ca1f3a064c77901921f3c4888b0b8ebe09f4580c08514d325fc377491181921f3c47ec70f010a1bbc08f88fd10ef22ec40344338b2a152c2a0406180c210fa064c7790192032c488875f0b1e09f44a689510fba15c42dd8433081610c443b836892231c3c43886ef023e0fb445689110e4921c63ad887094231d6c3bd491184c623d647c8806886709f42c785bb08662542344c96d0ddd109e488870e83b714fc4f987828197109c0ed87ed0d121f8447a823f0aca0ef43e9839713c21bcc065807f10a218d247ac1db10111a261db880883b7109c11f86890aca29a40ed87e5142221441de87c711ea1b9c4d68a7c94230edc3ea82dd077a1f1c1cb8a1094d31a241de8565076e109c11f839701962144580876f0eda2c3c5344b01877a0edc1cb8b0d161e2c0437188bb16161f32587c67500fe004c48485df07d6267a586c3bd076e0e5c4ce86e511760c242ef87da9617177c1844b09896a1f34583c413160b20c43764b03804208ac0ca81ef0fb5229e45386e49603104c3ad883110a60c22497c92f0dc622ec53b492f882624bc41888529443))) (q (ReplayFast.packedGroup 6 0x25fc05b86f10fea0b2c04f8261079d01460258050888b12d42f9443982fe139219cc2610e49027e3de86a705061c9c04f8604864f0c9c3ef417f8672257c0bf43e985de19c219cc339123e05fa19cc3a5088a0a0c4bf844502fe10e42ef80b7067229fc1f4443982fe11142ef843904ca1bb221cc379016e0f3e1e7867e87d32c1c3724339929a0f3a193c2830d0a026c20983270402223c536873113d221cc2de858b0b1a072423d833907d210e204fc9a9013d05fe3e78779088a0a0c05a80b702fe0e644bf84b914d105fe141817f04da29a20bfc28302fe0fb437782650ebe163c43983ce82ff05fc22387248973099425c417f8732104c141817f0e6227a42de847b0f861fea25cc75f079f163c10082830c0a09544b185bb00da0f3c3c944678402207420b444791e21a8c3dc82830c0a027e15489cd03c60774490809e82ff104c141817f0e6227a42de847b0ff511160a8804b070d106e2098399106105be125856306be02942c082ef072105260b78492816b02d43b8870700961cec141878902921fac2c189db146e04f447c85b9097a0c6c1e389d68293052405a892482931fa405ac1490836122c05a443584261502217c39f093e0b74513441b8292248c20d41d382c6074a213c8f30d0910864e885ba883705243bc434d8ac216fa0a4c14900960d3420d8283009605241a6841b12fe28b4378441b8e8a22ec36c441785062b9a0a4c04b016a0524204c387010a0e04429434f88c20844219433989f618f433383390c25087610e89d111d90d3604280b486530a0c58042ad8e8a22ec2044149816a012c042834d0e8502d605a876d0292284210cc6850a5e16e4046816309ea24720bfc399084d0526156891f016b02d43818865016a0b8415640b5816a0e0405a82ad0096052445d87448293047c4a888ad029219fa05ac2ad016a108410c86e30652102c20986e50ac6243c36f867305061e3c36b89db069e05fc374434f82ae190a194c21908420ab437182830eb6106c3c786f10cfe098c36b421988420a0c10c83290fa2160c47685b9081e1f443d087810506276c09e88f9097a0fbc308852f0cc2059c27d432984321084156834f08261d6c3ef82830f1e1d6c39386a90d4e1e6420580b50ac6243c40189db0ffa12a421787f502ff104c20b832905060e9416584a10c0a14bc0b3817e885f11942a2845909ba11cc0ab82bc869f108410c834e86c3084c1b0434f946e0a0c3c78727055a106c178c2610cfd0866156895f085e104c20b840f0652108414182ad016e0804132867f0b1e16e410c887b1132206c1788523069e1e4c47242f1898a13ec333830b12a105fe0bf82f0885f0ab4210828304ca106c33f44278a5e27a446785bc864f0c9c4f487a488430ab402587370db2012c02882650cfe25f4222441b8b1e16ea156c779055a047c0a8836985060aaa156c3690ddd05fe218842f055a07940bf844687d30fa431e436992221c3c0a8828304da1e3c39240b5816a0ef43f480b5077a1de405a83bd06d102d61cb804b016a1cec3b887c70506106c1db8ad10faa0d2c383873b0f8e22dc3f181d7103e1f9220dc0b50fd104c60f2811b055902d60988397016a1b743bc83b70ede27843b640b582620e5c05a870f076e283205ac13100960da41db8397016a25fc141811f0e6e1ce41f68413087502d656883b70db202d448d430b822a0c2a05ac2830dca104c29086eb153a12a405a4381850625fa1b4c13106d1086600c801b04310da60a8834d850629a20a8c04b0e8504c6042804b02621cec38387710f8e05441db8ad10faa0d2c49287eb13b61f942b087e709520d320a8c7e902630da41db804b02621bec37b870505062b6c4fe413186d2012c25c8ad1076e0e0420d81510262104c141875b103e1ff405a84a91005106e1db8ace87031cdc02883b713ea1ce21b4c70f12561de2178ca93134a18e417a82f102fe0cdc15689f7086a16ea1b3c49f0ff50d3610082830b060a8e3c3874e830b24ec249413185062b6c3e840b58a5e02d42de406180be018205ac4f502c61242028c75b0e890136141827d0e55012e026804b016a08fc0288565020723343a540e5944a182a05ac04d0096014412185650e961a5c02680510e2602d4026877d0de61fb408f87ff0aca012c121874b09321f043558805095e177c3fb880b089a0fc415788ad03ca077c44684d905562ad401d40cb81f60e1205ac085009701343e980cb016a014402587ff0486159451880e4816b032c02687d300a20a8c09880b5004e1c4c3f6877d0f821aac08186f3030a090c4fd87f702621e7c16d84a1129d0a8e02687d3009a032c15180508613162452f42a3848615943ff89eb0fee21742578804816b01343e981310e261fb43be87c10d5602d408186f282630e943f640b5816a01343e9805104861fb406581310fc20e640658051048602d40988185809a1df40288243110a0d9a098c07f12d902d602687d30e261df402887ed0f821aac06580b50de60e94081c3ed023e0abc155883103ca077c07f86130cb228d41b4834d084102d612187ed016a1f8408183eb10160e643ff81850e25040e34e87e0816b159412180ab019e04c40ed80b480a32024026c0510196040c02682a30aca08fc3a584b50eed0a8e025876d047e1594518877313d61dd2026c0cb00a2) (q (ReplayFast.packedGroup 6 0x16020a4c41b0bc20522293c38d0ac60ecc1a48426895b160c522861115060e9c155439d91d608c217eca3f0e8908661ce88a882931634014841b0432149c29585250a52200c3f8858305fa185c3078741095a05243fc460f8506277421387da8293160c3c887b50d3e183c54182ab027a23e41f183a709b2052230bc397076622a43ed460f8b0609f433f882110b2152e2a586ec85fb160c014841b0d9a0efc30b87f905fa183c3a0461793d61fc2256c4ad048205cc117848f04ea241a307c41703a50866014841b10061fc42c1860f016e27ac3fc8561095a10ec3a0828313ba1f6c1d989a70431183e3f8802908361b341df824b0b7e27ac3fc443b848210ea1d3c111074d16fe2b084ad0b0100a620d85e1005116f6398816705060aa42dd85b903ca03f43cd45978e72276c3ec4029805216362f5841a898b080429144238db611ca094c4d909a6268a079c0f3025100a640180290e1a1a7c3da8791098a089c3da869f0e1a0a0c142828711f20fcc1f284230a8a129409e84d110c20b14422898712aa0ea40198617135225ca211c7910f6a1a7c38687f1130e108a262c7b50d3e1c3420d842d0d9a26b426284b908f2090c3a084dd146d12e638687f110b212e2262c56104ea09f4141867f0e82082c12183c3845e08c40ba80a300250bae4fd8af1078500a6401870d098a1a7c3da87910ff2276c3a082430d9a089c2b2827d0cfe082c01482a7113d00a647c83e507e60a1c142858d055e04844aa88a50c26114c32c8583083610b42db841f06960e7429186870052252c175458d91f20fcc27b858b8b060abc09089b91149131638684c515c113764cc82ab01e62b12262c70d0ff213142b288030d3e1ed43c8849f09ba19fc13e822689bb26b4376820b09ba152e1308722898b1c3440184c50aca106c36683bf10ba12644d686ed0d9a159420d842d00fe004c10684b909bb07843c78275116208ba262c70d10062b5420d842d0fe226b44ac84b98e461bb43da869f04c203b433f44258ae2193c2cb410782e615bc3528a9b0466041c06388c285fb0efc21282fc89171a942b880ab0f06214431b4479877e27ea23bc565077e28c2223c49f0e1d11161a5839b060110ee0b984ad0aca03041d98af1092a01ec3d38838887315bc45e441b8b660d8c1528050874f048430542f18412259c2dc42a38032183a095c35f015e0e3a081c6bd083d014602580510d721dc43b683a70206283c3bd41038b46014453a877881cf11640958a1280a3012c073805102061b0c3e387d10bf609f433f8285050e1e843c0868d12ae22ec47c86e307de0f8455c810f948a2bf2081c05101ce040c08787eb05460a0c39d827d0cfe082c2b2827505e204844c382af0e0e0174120898301750bc647c83f50dce0f9409e831b04fa19fc1428287131a291453c42a38b0616e415582a9027a23e40e0812102220c6c25e83e51319089e2c185b9055626644c3813d11f20444305831b097a05261f28610821f039c0288103148204944a8867f0bf609d414187450aca082c0878711048208c404688ae821f0a1c1418a410f7a1a9c1d381490de2043c15188ae8293290409288ad0e4e254417841038096089c363405181ce168c53b80e70b46014453e40a1928a0aaa028c0e70096040c1d3812512a219fc0a48283050e09941578051115e03144bb805d12aa185c05088528547185c050c41b07da02820a4c5fb0207039c025893681cf1f3c073804b0fd2089c520880681cf012c36787e90f9e04944a8875f01ce0fb413286ee81cf012c36787e90f9e0e9c09286a314e217ec15788af08760a0c50284130c2e028647880a0816b0f1c2dd405180321a34457866e809702d402888090872202c02587ed05461df43a384450e5221542d585af0ec616142c381030e26052418e82610de6047c0734149939a1f043ce86ab029111163e0879d0d56291422283ef07c210264e68408888b29143e0879d0d5616ac2d7858709be040c38981e1143505260a48a1a820702641258102887301443e987ed074a10e20a4c1e5029110e602880b50fda202c50787d288132bdc50d43fd89b616ba151c3f1108505260ef88ca816b014414480b4820b12b42308148816b2024028c2a300a204143f5877100961cec05a87e90496151c19983290fca1f541f4c58305060e34342837d11d90a8e05a805100961cec3b881050fd2092c3f587c70b060a8c1f483cf0fca15841a685270a520ff40e9c2830e62074c2dc43fd8b06105a1f4c58305060d241a587d50ac6109a151c2010b060a0c1db8ad10faa0d2c1e787e5095a158415143cf8b060e3610082830a4611e43984327850611dc39842ad85060aac4b78a2e820b04142ef80510fcd04163f4805180a20414245810512461de4082c051020a02d419382ad05060e3445d824b0652021456d86e4871b0e0404286f0855b0144025832705590ca6222862a864f01440258409020905fe1f4854b0ac627244198a31021210ac18283fd02a30b644fc410582a20ca4028c0510eda012c39b828302fe1f440828adb0f89041602580510e6e05fc05a87cf04960edc2b18a310f92158c3b687d10b06105c2338529089a0d343e5405182fe0144508409f820a0962028c17f0872014404f838d0eb60c9a04fc75b076e02d41258563146201441d283790506) (ReplayFast.packedGroup 6 0x5d41e1803d0b660a940258467007a16cc152804b0a8e035c2b28243004217ac3a580110f1e1c8c196808108e211bc1bb89c307fd11c629b847106ed11be0ab82c087ff0ddc237854087ab14dc2ce859f06260dda008c4990b660a940108475007a012c13a827d0eba082c118822f014e028c0b1814b14961c8c1ff83d506ee021416a846f057a036c2ce859f002110060f081e5132d0f0e1e18401001d12e630783491181119e20b85eb103e1d0220bc2830269100601e85b3054a012c2f087a28787003c1e1803d0b660a943d7804a8787003c0ba83c3007a16cc152804b0bd6020442c872302a6004a1e1c00f007a16cc152804b0f5e003c01e85b3054a012c20085eb0e1a00f42d982a500961ed43c8869f0ff20b642b0874104860f0c20b844b8b0600f409e8a291411105e21684b8878709d413e875d04160f0a200c00f02ea00f42d982a5009617ac22684750b0616cc152854701ae2b5438689db10e21d043918565048610043db88710e461a7c3c8844d06920d5c18487db0eba04c4203c2610dd904c62c1803d10320f8c4768a8309b204c448a44018b660a942268475007a012c13a827d0eba082c118822f014e028c0a583ff11820f561fd8401080a0f5400980110b3a09621ffc53b0a6e098406d417582ea003a1b5c0290f650b662c18283007a0f8c2de852682eb00f401485b3054a1ecc02540d7877e00f4025400f8a4205d400786b1007a00a436185470b06035c36484b306621ad414182230d8a0fa427985b90d96058c27a85611055088e2b1836a81af05d4007803d00521b0c2a382230d6a0b641ff86cb0ac20dac06b86c487ff003c0ba803d00521b0c2a3822305b21ad42c1844d01ae1b142b1846686d7160c01e8357082d0b6640786c684471ac419884b50d9905d6290803d00521b0c1dc86c7075e1b1400786b111761abc06b8565048221d454740d78d6a0a0c56d400f8a42035c0be82a50afe0934111880f0d8e22ec35785a3007a00a436185470b660a9416c84a50be605d420383ff001e138c1ba886082eb11642528565007a00a4361854706d60094442835713f22a3c4e18175102e15021b5c43b151d0b6640786c711761abc2d1803d00521b0c2d986c90ade12844b086c50d660cb41ab856504421b242a388c113f2112c4e182d90a82098418283070b41088e01e80290d86151c2b2880f06d61b2c36385b302f6192432c8357104620cc05883d9044618fc2a046598b4600f43628413073e1bfa324c6c70aca00a436186bf0d7619bc2d9827d0d6e082c27086c506ae208c41980b107b2209c31fc45d058513861cf84e086d71b2c364844d093a16cc2b7817b06d61b122bfc5a301ae00f401486c30a8e16cc152857f0d6a203c4ed834d0d9515fe2d180d7007a00a436185470b660a942b285810932203c1a685f30d9605ec257856f0d921b14226836b86ae208c05883d11181035e01e80290d860ee41d786c70d8a035c2bf836b0da2253435b82650d5e098c4c286b286d700f401486c307721b1c1d786c5082623b401e80290d860ee41d786c50ade1b1c33786bb0d7e160c1b58885072e13843658459091a18e627a89be89c3127c31c83ef11f101f6270807c8c730b7452888ef09ee2b0c45240d781ae148649b86d086d715942b086b50a421b2a06bc03d00521b0c1dc86c7075e1b1420988ed007a00a436183b90d8e0ebc362841313821ad42b288bb0d5e05f413a827d0d6e082c130822f0d66058c0f080d70d960dac0ad456f8d8e1b244a686b711761abc4b08a5c8a430a0c1d785210d890ece2b283b289031274436401d803a006c24042a38ade05cc11b40f581ea01b4151463791f61c3a077c0ef018103ce15582a900be03ca087c1dd021d007e120801e81cf15bc0734309807a0c220c8c56f0321085e2a682168c4b15bc42445158ad614521b5c56f06d515a62b885688c2f25dc4064467807a119a213c03d084d074e01e81d28893112456c418f8482063a1c6c03d0719007e2b7801e885f156421740e7894e039a307c03d14bd0c8e2b88322832308e40c84107847e041a0bfc3af02fd0fa62aa83e883ef0aec0fb457b8ade15ea10bc56f042d164e2b88a148a2b08fc28a41ed8ade07b21b5c20d06d514ce29987a68b1b15343b5421f807a087a0b7c3b702dd11162ac84448aeb156446445698476238a297c56b0b25149e01e868489e700f4297412b8ae204aa082c5610209037e2b480de88f715ac312443b8ade15d2199c5470665106e27484f2876715bc3fd439d82360aba18fc56f063d0d9613086ee85d7005c55b41498ae22242014c41b0bd6106c2f0880305d60d940a480290b060e743a0828313ba1d9c39885b902c613d441587f8873b0bac05b8365005205242a2841b08761fe2175c3630b66106c014814906ca1fe430782ea86cb106c2f5839c864f0ea414185830bee1a1405c838d064e1cc42dc836508f60bd21cec41b0bc200a420d858d073a090440187410b060a0c4ee85270fb50e762c683a9005205241ce869f0f6a1e4440185f707e60f94256885e873b106c0a48545005212cc1d9858d075209d413e82830cfe1d043ed856504160d2c16e839c8b1b00a42c6860f84961b322c6c029029212cc2a2841b076616343ed880306960f3a2c6c0290292106c23bc74108ee1b321d9c5630766))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce407e87d486d700cc445873882a3151c1d78357139202c418283d102a10cce00d857485d7154c2708ad685b30cac3d28a510f510b361d583a30fa90ab61e3835106fd081e44684d9023508160b18574833b276c16c4141807a16cc152836b00a104ce32083f9089e1934098c03d13dd04a625081190066286408d813d09a600f416e88f90c820f1c1bf411b911a23e426983c90c81046625082c909b211b207ec283024a160c476813d055e16e4207812881db0a0c439405b87f621ba003c00f0d9e00f42d982a5009614e400340118af61fea003c00f000e1b3c431800700b6004400780ed0d9d016e02d800f100e160c01e87b90d461e543f981190e8623e41f383f709e6181447685b905560f8c0e480fd023620ea08cc00f0fe6016c00888070d9e001c351879502321f740988107100104c62c1803d11f20fdc1f188ed15060aa4155805f1229046652785710156234c0bd405b801e1b3c0038863001e0044367800700b603b60aa891280b7003c13a801104fa1d7c36782830e86082c11f84390ff6201c01e85b3054a012c00383bb0d4a1ee435187950fe6113424d88f907be0f9c1fb83e3114a015408c85250a622302008c00f100e1b3c00387b90f2a1c3c008805b10c603a62c1803d027a16ac51485b9063612f43c7865c80b70044007870f100e001c3678863001e001c35186cf0f2a112c23a89db026205ec3a18a4f0fb9004600786cf007a16cc152804b000e0eec13e82830ebe1d0c02d80e907be03b4008886281db15341058357149e27e42b880d181a205ea008c00f100e1c3c35187b90f2a04f426880e907ee0f9c367800700b61534040846510020a0c3a18285050e1a943ee888501e61fec0768453002103ce22c84a308e610ec15e40ed801e201c38786a30f721e5409e80e907ee0f9c02d8465050a0a1c01e87fb06ce0b7423e84f7002319740f0801081d3003c47a405b801e1c3c40386cf000e1ee435187950fe623e44318057850a0a1c1f383f707c6264c008ca29073a20ea003c00f000e201c400803d0b660a9436785e50095001e0078583002211943e78801007a16cc15286cf009610b43dc86a30f2a016c0748743000e208447c86ef07ca0fcc099813d097e197402b870f047e041c23a8a8302f6122c3ee839b05ba111448080f3011a09d4067818b0459015e09e84bf05fe18a4076878f133207844568287114a0bac02b8183028206ba074c583007a0a0c41084f30b7616e40e480f2800f03a402d800f0b061f3c400803d0d9e1ee435187950e8608fc083847502f6122c3ee839b05ba001c4d4884f11f20fcc1028445120216e420e8601013903a6007803d0f9e16cc15286cf009610b43dc86a30e1e26b40748743050613744e040e9801e03a43fd87cf0f721a8c38789ad007a16cc15286cf009610b4076875f0dde0674103827507d1081e05588f6833b03a400787cf100200443fd84a30d9e26b43778885040d03a6007803d0b660a94367804b0f9e1ee4351870f135a1bbc21680ed0ebe016c23a844713b605ec3a1819d0fba15c405588b507d2003c3e787b90d461c3c4d6803d0b660a94367804b085a03b43af820b0dde09d411b814b01d1067600787b9007a16cc15286cf00961f3c35189ad0dde10b407683330ebd016e007858300221f3c400803d0b660a94367804b085a1ee435183b5135a22140ce805b020e1d0c0ac82ad0e49016e0ce800f007a16cc15286cf00960ed43ee8583002211943e787b90d461e5438782cd11f20f941f98999027a12fc17f865d139e115c0f088ad122a050402d8182859b003c3e7803d0b660a94367804b076a1f741a58583059a13143a142cd801e1f3c4d686cf100200440ce87fb09461bbc103c43b0a2d067600787cf007a16cc15286cf00960ed43ee89ad0b060044232842d0f721a8c3ca820708a6115447c83e507e60bfc2228a8301e604f4314891504fa19740ce81e3055e015c0d54207801e1b3c237803d0b660a94025842d0f721f3c1da87dd06961a8c1e78743047e0e5c4d68583040a111454180f2840b09d416e8901088a02342da84830459001e16e834b0b0600f41668523120211141028207083a001c30c446f801e00f42d982a50d9e012c1da87dd0b061f3c35187950e1e111c237845311f20fcc2228a8300622452237c00f0f9e00f44d685b3054a1b3c025842d0f721a8c38780ed0ebe111c37783b50fba0cce19983e98f1e0ce2199c03d05ba11142da847c8023003c367803d0b660a9402588010bca003c3e788010666004438787f30d9e1e54403810707861d0a083c1070ff50f0e2c1803d050623e41f283f309e616e441b83e3037a18f2008c00f0d9e00f42d982a50096200400885e5100d004600787f30f9e00f42d982a50d9e012c21687b90d4626b437780ed10b20042199c00f0f9e003c4f587f282eb163c307401194ae1c92007c5b3054a003c06b81750786004412583331462154402585eb0bc21fe4259862b08ee1f6c1f4880280230f0c0ba800f002211bc152803d0b66012c2f582a5007a16cc02585e1054a16cc06b87f910061d042b084a508b20a0c11188850e9d11be01e85b3054a012c12185eb08f21fe2008c00f007a16cc152804b0bc2003c008803d0b660a943d1804a8023003c008803d0b660a94286804a88cf0d6c4ea4011801e) (q (ReplayFast.packedGroup 6 0x11642b0854507720cc444282d9020a274c3a784050cb6008c1ad837680cf12cc22c83b90bd615842a283310b0616cc03380b503a6024a033c88500ce04c61098211057d024e2b08105127a196c2ce8130811f00642a28141077200942598331000e02dc0bd80b5007a10b41b18583044a04d41008527118a23b4049808f0fb20e341e6841f0c1a194a09ac545077212cc198813485b31b6451e86e4844b15141dc84b30662105a103c2a504e504361428287027a291451484df107502d61dc89de804b05041dc8019000e02dc15282070ebe08944a9827d007a0ee42c185450b6615942f5810d094a1c34376897d0e460b6401280b485b3116425285650926008c16c40b5910a0d5c05a839c85b311642528545077215942f5843b127a119c1ce410d8a8a0ee42f5827d08ca1c343fc87b50f2225f439180e90dda04343ed835704420aee0ab839c821b127c16e803304fa00f4155810d11da0e8c205833515c5081e0a083b90032001c05b82a5040e089612685eb13f62b843864207877215142d98565041617ac10384a508b227ec03388850926089403e406786ae15042ce83d50886019a03ec459094a159403e42078a8a0ee42b285eb0416001c0bd870d0ff20cb4019849f07aa05d43ed83a3143219f42a5417586ae2224349858c82630d6c21a40fd82aa0e72076c55705e1015e01e80508033001c0a0801900ae1c4407687eb024a16443f587f5149a1fac09285b3054a1594105824106521f7c50e8439045e08143fe40ed80321e8a02bc019000e00cc3d187eb024a0eac4a88a190ebe1bc415781e1158100660a085b3054a03b41d7822300321cf402b870904821ebc1944057800e006402b8a070fc5015e3d78019828203b41d780070446006409a873b11761b642fd83af0446013413088590e2900660a080ed075e001c2a385b3003203f402b815102f603044c44057828203b400c805681fb00641d785470b6609d413e875f0416015c0a8817b08ea030420788bb0daa216437a405786ae0ebc2a383cb089a126c3dd40198b66006402b815102f6001c45c8583007a17ec3f386e709520c9405ac9071329015e1ab83af0b0600f44b58547000e12840988119085a22e42c1803d06c603f408d875f02ea23e422780b50c8100661d78357000e09f43af8019007a10742a383af06ae12840988033050a0a1c1038a1907561a5402b42078a8e0ebc1ab84a1026225841fd8125055e0794311867904c219ca00cc27d0ebe001c2c1803d0a8e1284098896b003104c615d87ba80331284019811901fa045c44684d3017600641f340fd92c204c2076c0070b6603b410387d701fa001c3eb83a30e1200f42b282410f5e1f8c2098adb04ea09f43af820b087208c43f7808d1465081e0038207080e0b64199c36b06650b6601e82cd083a0a0c397867b0e721cec1e383f90085081e0768141040e0b6220ec58312d50b6600382d91172159405b833315b61c1c373824110ea0c92199c5fb0fa90b660038583059a0ccc01e827d0ebe0b6415b8788866700f44b542d984160a141438275059a0b64199840f024a25ec1e38042881f1c1c3f2824108710f1e090841315210cce13a8287050a082c16c833310b209d4143828504160b64166836307f21c7c0948a19078d0fe624d82dd007a04942098a5111de0c5421f84f70676229216cc2cd0aca1c1434887d504820494118808d12ae030c01788591025081e07681410772160c00385470796113424d8859040e22e4098875f065a12e2103c00705b209f4103875e85b317ac3c84207807a0fe41d182d90796113416e849b040e0cac23e43cb8772151c2f5870d01821fe2021c285050e160c01e80430cca04f41f184d909f624542db42d98bd61a7a103c42d06c621640948a19026317ac2a541298936113442c8285050e160c015802f102625544148207026103b60a080070b6604a407687d701fb1cf45468a3c81db160c1b1840701da0b6407e836b95b628f439d40fd86d603f216cc58301da046414182d90e721cec23a83cb11f1101e1fc8417147a04d21fcc5eb0fb504a62c181290d321e343d687d70f5e1f8c17585ab07de0f2e1f084130b0600f417dc9bf139e12f409e4129910a05041e5800705f617ec0038033059a28641b187e7025212a421d83f78dce0c96041866c85f7001c01982cd1432128408c858306c609f414382850ebe0b6423a83fb024a0abc0f283f7082616ac1f0832512f60fe402182fb0cca13ec4ae4325864a10fa1fcc3f911490fee4b0871f078f098437342d9859a12842c1803d0252049415781e507ee16ac1f082b7078e0b643d843c78942049415781e5050a0a1c08c83c70d3620ec1fcc4d311190f1e19983c687ef0a1414387a50f0a1a443114129859a1e243d487d502521f921f3c82903ca28a445243cb82820ee42168583000e00f42a383630232258425083e7117217ac19687230f221ed434f86ed11f2046c130875f0406254425c81110242113c2288aa5079619021f3c0070066258413e875f0bd61f6c39183a31432101a1e7c0830025015e02b88f88793163c210887a878f0e8420981250aaa160c24e82dd14a213dc21f8337067623bc4528872873b10141bbc37701060af21cdc5b305ae1c1c38286f7082628da1a6c24d069903b63c2872f01da1e2207ec5b305ae) (ReplayFast.packedGroup 6 0x1a012c019100e1fcc01087e90b06215c39288bb06c9008600c87f3100e1ee4351800700421d7c012817d04fa160c01e885912a225d41548121102607042dc402580421d7c2168019100e1c3c3f984a1000e09f42c187b90d461e5410188ab0232254c08d897513320aa4446860f09a6114420082528043006440387f30d4a1e5400380210e860a0c2ab8a3f04021f7401287cf15620eb410e40258aae0c9c1e1402180321fcc4038007005200643f98021004a082c403827510b21c9402187fb0546054c55640438032001c3ca86a30f72201c3f9802110b21c94012857106f205f4216847502f6010c3e78ab1075a0e440468365022e04a405d40438fe6216439289ad06c900960038019100e0094014c8b90dde216419c4025800e1f741d1820b04ea216439280250ff60a8c046886906c9009600387950d461ee442c872502fa10b41b282190746045c09480c4804300643f988070f721a8c3878021033a1d0a010c00700321c3c010878f0e4a22e41b24021841600842b88019000e1c3c01987f3094202dc1528275049e24c4117402180321c3c2d98019117e1f74003842d100e1fcc3dc86a30f2a0084012802911f20e8c0198a190232128408d858311da16e420c89d70266134c167846c80531f7400380330fe612843dc86a30f2a010c0f28188804b006440387f3085a00943ee82dd0d46001c1d184a10b061ee4541807d055500963ee86a3000e0e8c2d988bf00661ee416e844d094215d423e81650b6a13dc1bf835106a60ad417a40219156001a00cc0070b66006401086a9004a1fac033806b0ebe09f43b080b1090a1d1401487d1075e0d5c1e440b18b660a94120832901ce1f44417802880d71fac09280b100d60da43a2406b8ac612cc2a28331071201aa058c7df05fa16cc42d87eb0fbe104c44283ab0aca0904554820b0ffa1bfc047c2dd08260eac13a877f0461019e01080250032001c3888067011e25943af408f8a8a02dc2d982a5011e121401487d1075e02c2047c5630a8a16cc152820b00d6129422c808f0fa20d5c2a085f30b3a167c20d8576811f00f4014406b8b6620bc01487d1075e023a033c007004200943f580190ec216cc42d80290fa21fac3ef888500660eac09280670ffa01ac51c874480d70a9415b40678fbe104c2d9885b0756049435387990f7a0b7424f843f14a20cdc19d84f70dfe23bc452402580421e8a011c3d502e9008600c80070282008c01280210ebe09f4033806b0bf602d2035c27d0665019e13e8021016e16cc152856504820ca407388750caa10742fd87d50cda01ac542895104fa0aa44ba89530d2a160c0ee83a70b76187420c80d509e100862a280b70042019c1d783570ac626440bd8459016a088c45d86d901b204c42a040d98b3a250c1ea40b5875e088c39d4067804216cc16682d7083a019c05a8adb13da1ce205ac88505060a1c142872f0cf61ce445d86d901261cfc08280830cb5024e2c18125082616ac1f083ef152a13dc4df40678faa28fc39d40218966151405b85b3054a159412085f3065221d4033802115b622ec37280830c9500862d980b710ea0a94010820b04ea02d429a845b012502d6416859d0b3e0c4c2114067816e15142598565048221d410580670a6a116c049827511720fda049c20b046208bc03c825902b20692033c66d06b615042ce859f06261d4c026c4eb08e5009601181410032151400380b70b660a94012804d0ebe019c058888503a5019e2b2806706ae08841ab827d12a617ec154870703c21514373871f02ae23e41ef837680cf0b34033404d8a8a02dc2d982a5009a024c058c991069a05ea049c04d110a075c16680b101261122058c2cd0b660b5c20e8283050e0a1437b872f0cf61ce439d873f024a0362026c5450b660a942b2820b009a0d5c04784a508b215042f9859d0b3e0c4c39a8860811f15941ab8221041615140bd8833139202c403883d10b3e27e42a0845d057901361b185b3054a221416682b7009a023c05a42b7841615942a284a508b212342f9850b09fe2184189859f104d013616683630099009601181410032001c1cb83af110a00943af806703a70e6c0eb827d0bf6074a033c27d016a159413e88850b06019c2528459091a13d401e85b880cf09f40494025875e22141cb85b3004a0b5c20e81d70736165c03381d2844b167c2a041d38faa1cec4db87e4826b167c18940d988260b7424f88ef087e294419b833b147500961d78885072e160c2b2803d004a02d404984a5133502d63838adb0e09024e2fd803d083a160c34a87d50fca0b7424f82ab150201f609081110066182432382f505ee04f418c833c804b0e5c1d780250aca22141b18583011e129422c848d09ea01f438389bf0e0901f62b283af110a129422c85b304ea01f424684ff09ea1514503803d0b061b9c09e88f90b6e13441ef840b10c20dc406c8312811f0a14143803d083a160c02686770dfa1c1c382870b024a104c16e85ab11de0fbc43c8a94809b0094503804c80cf160c09285ab07c20fbc01e897b056e104c01e858305d60bea026c03d083a1e243ea87e50066127c16e82f5027a23e418c82ad0c8212f4229847c804b22ec38380331431008e0a080190a8a001c05b83b9004a12cc198808f0ac2019c3af804d12a6008c1ab8223044203f436c40238966))) (q (ReplayFast.packedGroup 6 0x1ac1d785d30baa006413087e7128a026440183570dda0fc40f440b381660e3a050c20f03e9008601082aa80d702f4014c78b00522b1c0354029816a201c05082150f721a8c2d98ac70fd2030c1f88855055e06fc42380290dc1030e00c8ac70dde09843af87e900321ee435181a707560082050c0a1016b16cc0928aca81430aac3a18807158e1fa400c82770ebe1e543dc86a3055e0a0402c884706c9008613d8279055e0084062409384c20062026c3130099019e07b86e0803300642e5878b0033081c00c85cb0032028400c84bb0032019c04985d311fe200a049c1550ba60f3c05e406780ce006406185d30b6603241208215016a024c31540c98e5a006205ac8030d3e1f6c3da88150169030e00c80bd80a20a8200cc78b00ce1c9440380190fe6136c3dc86a3042a16cc5648125102a22344ab82ab03c6077431880ff01f60eac52480c28033006438740b592ae0e84092803d03c6077415585a9131e18c428d80c880cf019c2e5878b00cf02f403385d30e81019e03380bd0143174c3914067814202f403381250556174c4ab87910f6a1a7c05a40bd8142049435187b90f2a1c943a1880712ae0aac05ac1e30501006602880190f9d02c626d846881431cb4564409f8faa025c5594093893212d425988030fe223fc446408f811e150c496408f900e15143fa405d853a08ba028c05d000e202400380510982017604785cb00b9023e3c5805d80ba0144033c5d3100501764038051800e0144404800700a20e0a02dc0f115dd01460288a410e5a1fa2028c5d90baa2002014c0f700b218c2010c05d102500660aa87be800f001c01080190ebe09f402d806a80330064003802104ca1bbc45c802100b6023c033801904c61654014805106ae16cc13a82830e8615c4105821708661a4c0bd845d155a082c2b88237072a069404f408f80ce0084003801904ca1bbc08b82630e4a00a41bc87b90fe620042f287e9075627b42fd8829017e1d0c13a828503c6023410582a301ea1fec07081a908d1019e010800700320994377811704c618da028c021003200f42d982a50a720142014c0210fba00a43af894d00b61fa2014c02100b61fa400381250b6622fc01487dd110a1a8c3ca801904c6099437783810e8618dc55487fb12fe0e8c209811d05ba0494143828508260dfc30b851b10f100a601087dd00b61fa457980210fba016c3f48007024a1fcc00c83a30f721a8c13280290ddd016e00c80210a71010e4fd817a8043008400c800700861d7c2ef85e112b5010e2f08265014100ae1a784330047084c15f4021800e006413e875f050616cc0108023005617840bf8241070d00ae2d982a5007a1784028402384ca008a014c413018a00ac05f8315046a10fc04881f705da0ba423540238506008401e85a30bc2177c3ed8a7d0e821594120820b017a023c3fc402184ca00842f088d70066168c2ef8a7d0dda0eac50c402184ca0b840f0882910a5006600c80210086157401483790032008c3a18283000e201c352805b0f9e2ac403383ad00d5019e10085570506087202dc283000e201c3dc86a30f2a0ea42fb83e50b060aac15481110242077430980250b51010e00c80230e861c3c100801900461d0c14188070b06155c2dc84f50052008440d821b0ff6058c22c856d0726123a014c01900461d0c0038a3f0fb9008e00c80210046157400c88070042019c1bc805b004600a43e78ab100861bbc2a680070d4a17ec3f483ad01f901ae2fd87e88087006440380070042019c2b8895311761d7c3f4820b008500a6003803d0f721a8c1d480290bee0f9415582a911da044409081dd0205019e00c87dd0042008c4428aa90ff60b7400383a30b6622fc02d817d100e160c3dc86a30f2a01ac03382ab055204440908a831025019e56d88b900cd01ae00383a3100e1ee435187950bee0f941f984ad0ab9016e01180210032201c3dc86a30f2a001c13e875f0416016c2b8806b0f9e010c3f488bb0dde0ce40928287027a23e418d83e1021e0aba03ec3e1004901ae3dc86a30f2a001c2ae83a90bee0fcc1f2806b005e2602035c285050e01aa02dc0190042008c4428aa90ff6001c3ee83a30b6622fc1428287100e1ee4351879500b6024c2ae82dd074601f4033c8f9055a019a03ec3a3143200bc086405b800e0e8c40387b90d461e541a5855d0bee0fcc1f28285050e160c02d80c5024201ae522883a80b70a14143802b005e255441d86871341008e01080190d4a001c011875f04fa016c2a6807d06ae02c4392806b0dde17ec3f483ad057502c600c80230ebe25f4387407d8032201c011875f04fa001c38785830d461e542d987dd117e080c4c38999110223b42dc8855027a131c18d891480d7254c0034067827a23e4522831b0c81016e00c880700461d7c13e80070e1e1ee435187950f9e00f4113402380321c3c0108465100e1ee43ca802301d20fa4377402589be135c322402384160064003870f0042201c01288f907be016c2b8802307b9016e00c870f000e00cc3ee83a314321bbc19c800700321c3c0198885034e07840c4849906ce10ec0ad404386ae008c02d859d0d25008e1d683570a9a27e40688022804b00643e780070752201c38780330bee28641f986ef000e1ee43ca86a306720784522858a8043006400380210fd2009424340298bf6) (q (ReplayFast.packedGroup 6 0x11ea12cc20f15f109461d98aa0839b073449c404384860edc0218250848f082c02e42238a8e2302110c10d0236032210fc11b0a81067e0d08ad103ad05e6296872d000e1fb20b9c17d005105be0b983b3041a1502074c0f7006a07aa073c23f044501ce40f828b02f10066054862b05de05f40398a4f0d9a039c2d985cb003229ba073c0a90c560bbc1d78563146220140a8800714d502a60be824704961ddc366800700522012039c3af0ac60d5c2a3862b056a28c41778a03139202a40398805000e29ac07440738a8e158c1d7862b05de28c4501816f056a02a411087f1089a2724046849906ae16cc2e185c714de29ec46087f10e820f7c1fe872300e6087c009875d033e0a8c12c40e386c6039c1de86cd0af2038a119c02f11a9038e123808d056a1f6c04b87410aca038c3ae82a501f605940f8823281cf1f34123808d056a1f6c12f85650e82025c073425f848e023415a8547044217e43ed82a50b02126453a8a6f0a5a0b741cf841311761bb4042851f04bd0ad62b183af0c560bbc419425f8d9a025c3a040fb94ea29bc296841307420b742a9858315f616ec07d808d04ea097c3a0822d0aca0ad40b68231041e004a15ac70d0742104c2a982dd093e147a12fca6f0aa61ddc123823d0e1a097c3a042ad86ae05042a042a38422084c00940e7900203d436640098012039a010c00900410a8600483c881e7002407941ed801207b2096c00902590646004819080930024024429f80120a7a14dc0091385066e004819a851f00244bc428d80121a2a143c00905790a0e004830c84fb0024187427980120b02132c009060507ae00481ea837700240dd425380122102029c00900a5094612183b70b25093e2f68579036508de2b8878301560ed4500423582760ecc0b2812881fb26cc0bc40f781ee03f2064c0c901f900ae01580fc81db03b407e40f381e603f2113ca9701f903be07780fc844710e407e42218b7e03f210ecaa901f9086623a8366829f053c07e4185830a03f20ebc1d701f9085e34080fc83db07b407e420788ea1eaa0fac31f01f907c629980fc83d311d432a41d38df203f20e7c86101f9072e21d80fc8323064407e41c58c4a03f20e0c49701f9052e23a814a8183030407e41b7886e03f200fc01f01f901ee03d80fc836724f407e41b1948e03f20d4ca4301f9069624a80fc834327ec07e419d91d203f20cdc1f101f9063e4ca80fc82ff18ec07e417782ee03f20bdc50501f905d627f80fc82e7118407e416582e603f20b0c4a501f905762b380fc828315b407e413f8ac203f209dc4ab01f904d625380fc8267124407e4131891e03f2094c49301f9048624680fc823b140407e411b88b203f208bc475096d044623a817a821f204407e410d894603f2031c4a901f9002600486a080170d2c1cc806280130434356800700121a940058a60821b174c35241058d9a1c343ed89b70e81039613d827901ca2152081c3eb02030e942fb40fb882603ea07ec0fd0ff103fe0db815e81fb1fec53387fb000e174c3ff40fb8b1e20f203ec5ab00fa16a207cc0bd0ef103de2558533087102961af80a5072103d62f687cd0bc6200c2eb8805054a14b404288bb0dd903a6443842a81cf0a2c1e440578bc2172c02b40e1805e288a068c02d00af015c3be40c3849a2bd205ec77714d629bc2e9802d00ad02ee2ce8134816b0034043405d8ad60172036c28f04aa03e42dd4051800e1f4c02886d2805b1de4016877300da1ddc05a80bd14e902d60168773007a020404286570ba6055c02585e104e500b6036803d08ca05840ae81cf01a216cc0168a6b009500b6043826d005a1dda036c77900da00340aa80c30ee501b632b877900da1dec04186dd14de16cc05a406d923e1de2016c77b027e069c37d86830ed21d9406e808504c21ae43a4806d11f20f8c40a831b005901b63b885eb0ef100b601e8583040603644b183e10bfe0bfc322861f0c52066c3098257005a048c06a806d017503661468253038a16e2068ca6f0ef103262b3865e818729bc32b81530e2e216453a40bd8df61ae405e85eb0ee102f601e86830ed21d941d588c71146249c08986dd0106195c0ab8717017a174c3be40bd8b0604f447c8a4506360f8421881ca816b1df445d852c815f0784386409f81e213ba049c32b157a13f2035c27f03ba0aa2014c0290b9601aa03cc371135d01ae00c84bb0051006603c806b00310086107830c803300a42ea82cd0ebe00640d38093024a031400b89770041024e396802880d701e4014806b012609042d98099075e18ac1778833139202bc2e3864f0cd616cc0148099048218ac17789c90b8e193c1d78833015e1d7c2e985d5013e1f9c42a83f10c85027e2d98099048218ac17789c90b8e193c1d783570442151c48b837680f300a403580930482174c2d980990baa006415280b704a2166c105829d053611ec21c864f013e098403c813b128a1a3c0d081b10366141c284810902020b941828827068a10a40c78068813f16cc04c8241053a193c23d854706ae0b0c2974093816a024c3af80d10186027c05e873a8187174c014409f8186087a049c0290ba6024c05a80d1013e1d0406483a10fb5027e4a2809f0e7503462ea80288193049405f80c3812e1f6a05ac0290ba6175405a875f0fce02f609282ab04ee1d0205ac5b30052) (ReplayFast.packedGroup 6 0x1263968634802708fc00980ab0ae22144024811102ca133415f40498142004c04683b1076e0e5c03b80490ae202ac1ca840b014a01fc34440a5802602ac2b8808d076e08fc42886628143004c11f85710156214429f85290a6e0d7c147408d847e004c2b880ab10a202343c180a504f10236009823f011a0cfc0a4408d83b6004a03bc077002602ac11f82bb03b605240b881650112014c08581111231022601a810f019d01de00980ab047e15c4050885106460edc3314049802608fc2b880ab10a2004432b8011002608fc266816506be04443c183b70ef1004e00982b90fb9004e00987d7009215ac11f8077089a126c3ee874b11361f1203bc88502fe03bc3ee401380261d5402485b3047e1f7415a81c50f8a172c55f87de802701242b5823f053a0a8c009404980221dbc00387e08027193c3254011802208fc0888013052a02ac2b88569109603a4428875f025a033c1cb83b705761e5435187cf0a2e2a6c33184250dde186c14f80770ea209d414b803d04060fb44048055046e102c2c783c504aa17041b780d309ee13e416382f68027004411f80e7011a028c053804901120e5c06680130fba081c16e85130f2e1f3c0bc866310d6045c2ed82cf1011004e07380a30bda02e40aa80128173039c04485ed0022175c0f483bd072e023405c87970f9902e6044801115da27ac3eb40898112031c0734089847e039c05380490146004409b81930112198c0c5886a811304dc0c9823f01ce029c02480a30aca28c40cd818d15d20224042826b0172054c0c8408981ce028c044836301e9066e2b2823f10d61d2c05c80888327176c2f6801101ce023408887dd138a202416e82ce83230c3c3ed88d10f99062e3318155022d04de11a80bf1001039e11f884b025a03a406780e70682039c11f8a9b0c3620243ee82cd12262004426827515b603fe2f3880681cf0e5c1de80e701a103a611f818b006a07ac11640e78bda1f3411f856510a202e437683ed12121f6a05cc07f0025011e48987ce8023004401a819303e2066a008c0110562039a008c011008a14fc107820d008e02ac0e9829913e60a0c11b4047876614f40b281c1041e08340088137008e053c0f680e901fe241413e826508c60b0405c40118322153c11f819b03d6083c008430f8fea1d6439088ff10290c36087812f00a50c161ad827884e7069c139409b82ae07ba02fc52709e6026c15482ab037a017c182425184720594128430b82c2046c098429f8ae207ac485829e838b02640688a30829f0714051814e84df069c1374025804a1d3213dc27b13950bee02382c2836f0fbc43d82fb102905162e2850e80fb046c0ba888309c6167426781b702b605141434057800e015a025c04b00f9039602580e4804b012c01243058096204a181c04b081107de02581f68603012c18542ff809627fa17ec04b14350a06025828085f7012c310403b809600ea17bc04b10750bc6025865c85df012c1ed42ed80961842175c04b0c890ba6025861285cb012c30542e1809617f216cc04b0c61056e006815a80af178c02b42a187ae100a127c557054109162eb824e81b3163c06c406d8b1e01b2026c305009903a612280e885af156418042cf8aaa2bea070c3ab01c10ad612582b4805f179c01742cd885a0f02161c42d068d0b062168344827310b4215410f8272043a097c12f021d0af61d6810e85770ed408742b78686043a144c5d9021d08d62f8810e846717ac08741798776043a068c3bf021d03062e7810e817f17bc08740b98bba043a02dc5e9021d00be2e685e5005d012e3dc804b0f6a174c2f6802e80971ee42ea85ef0f82001c3b4402f821e00f402580d1000e1b4c01787e1074208cc29e805b1012026409280b900661c4c4f287470482059444b40b9805e043c01e804b01a2001c36987e107421942017c0d1000e00f402586d3021e0eac0688007007a012c08786d3024a03140688007101200f40258051075e043c0bc805b0a8e1b4c092879d0d561f0401780330e2603043a380bf01720a044ab423381a2001c087803d00960144369880900b605e42a381250f3a1aac3e08233075e08d40be80c10e8e0eac4ab85fb018a00bc1404235807a012c068800715be043a119c0d1000e043c01e804b0da604943f083a104662274389423381a2001c3f08885021e00f402580d1000e1b4c1d0805b0466049411a89e50e8d08ce0bc85a30be506ce0ff82030a82167c3af417981a2001c40582891011054609081b30992073a065c49d1119016e0688007101213040688007101200f402580510b4617cc0658729056e05443fb849b089a11fc02d4151821e034401e804b000e1b4c0928159118e1c4a02dc2b701a2001c01e804b00a21b4c40485a30be6032c088810f0756049424d844d113a00f402580d1000e1b4c4468465021e0eac09288090d561f04028805b0de605e43af8309055609dc13d874710260544030823306f61f8202dc3ab024a0fc415581bf00b62a4c40942b781a2001c01e804b0da6255c08741dd866e0fbc22040cb8da6043c4ab81110a8e1e7435586d30f82043c0f08713096a032c3f083af06622642065c3ab05ba07840f181dd007a17ec522828101ca263c065863082f3136c566410f82f21fa2076c28b01d903a6074810e856b12cc2b283bd10b90a8e11f825f8146)))) (q (q (ReplayFast.packedGroup 6 0x88c3e940e389be0c0a05ac589040600f413d8971082a215440a82e105d20fbc1f082eb097a114c26180e30a4602d412b411783c200040c440fb824a231c01440e3893e278a054c62d0ebd0296029870c8137069c05240278136009a03dc1a70e65017e0d3815a80bb069c13840538022200200ccabf14ae009a008c05300221ddc08b81730d9a157c054817d0f221a7c03d87cd00321d2c3ed872d093212cc1cf87f103de0214376811f07e201743a0895915120cec02f8281055d01760b6820d00ba1d7c0a98abb004d01ee00881170e5a0e94507805380221ddc0038a7a803f04043764011803e0404008401f8dda02fc00f826b1005007e12e875f157e004615280110ebe29d452d80bf11760974376401193e2038c3a080110d9a0a9400c80a90aca22143ed854701f6153c0b281a500a604a403d801e81c70a9453789f10516038c2934101825a20041528007022e29ec1fa81010e5904b64008a750eee175c4d68804824f0ec44fc80f581020a1a061c9370d9d00960e382d8802f13b40134015802e009400a80f50bda178c05f87cd1482200a00bc02501ea12640dc80f5004a05ac09f849902c62214094811b002d009600a80b702d603d4012849902c608540be84a1017a014409f801b0236030c0944117900a001c05e401b8fee001c3b94015802a03d40b5821502fa006c00386cd017a09240cf8ad2803700540128804802b03d4012818102ce006c08b80bd0bbe001c405879d04660aa415789d904ee0c0400a86f2822f17b407ac0f5021f12843f940f59002009440480f5000e08d43bc40f5804a202408780f5000e1de43ca88bb0dde0f14197810b8402160c14581b710a903d624c816b02c603d4012880902161f3c3ad810f804a2024003877903fa201a085c0251012041e00383410ef103d62a688010cd2073c18981a902ea05044428132804b05ac0b18025044203a4400408780ea021a076c26d004d03a639680e902d6058c01282210b6603b41d287cc81df055c01340ed94f6283c3e640e9893205ac0ae8163004a046c0be8215025203a4152822103022bd412689d9091103a607485d7017903a60b58163004a088440040258942009201cc5170ddd00963f985d315a5005e2f68ad2802b1d7c001800584c2009a001ca450049000600081e1082a0aa44ec81c3050a06ac0d68015063a135c01c86030c0e000c3ca87910ba61e72001c2ef0b0e012a000c1e1082a001c15482af022a005c172862700020c044ec8a4500060b6400280258096161c01282fc800b0b94313800505f20bfc0d74003807a162410180e88003005c0018001002a06bc52280e481d700f42c480e992d20392073c159004d034e1b88579027e046c12281210536132c34940d182360542067c4c9024103360f98026818f0fc421e40b984b6009a05ac06f06a902b61318026814f099c01340a581d6068c0e8813080130d5c00440a384d2009a04ac2dd05ae0e141a8809505ed024e08a812705c90076226801d126611f40e4892909fa024c330841105d9028653a800714f6174c2604009857a0022046c3ab0d9d022e00687428113163c076407f86ae0504213407788ba08442a040698b62152410f40658236061201bc161039d009e39180270e4900d60888a4e804f174c2f68729000e1c5a006c70f001a00d40328077004e01144a3823900d1009e3878035004e01942b5816d02e208e401b407784720a6421240699536186a032c70f001a00d401380650f9e05b44048069100101c645d82de80d308d4331802f100e22ec55540659002176c0328807046a0fac47c880880cb0d8c135808a80ab20543af4027804e201c024c02f1001009e3878035004e0034158823900921c941168267016a06d2024c0b10fe601243ee805504ea0a64404880115b608d202ac23901621fcc11680710a25012611c84cd0a2500de0568662806b003436780350ef1009e1d9870f02ca003436788010276009c01a877904722a640f884cd1291009e392870f100204ec0b2800d0d9e1a8c3ca803d006a1de411c825103f21d7c0ca80f70406009c01b8275053201544048049099a08d4289866307561fcc0e5818f05b613d42c788810b82065c0cc8929126a0b241794049876621d4442821d02bd00d60038029101100363878801020e1c3c0088779000e20240068801009200d43f9872508d2136c2e68806807f1de40038aca806b01fc0328a9b00fe05c418684b102aa00443bc80071012145403b803503f60adc0a280690a2e13ac01f407f80221de400388090ad608fc12c851280cb12c40aa875f00221de4003880900260de411f8a9b0a2a01dc01a81fb0456019448982cc80cb145c37780cf00ca011c0a283ed09a213a42d6880680ef00443bc8007101215ac11f82310146144a024ca9b00221de40038809047e097c551805c801b1c3c00680110ef2001c40480130cc6083c28a80350a2e1bbc0238a35009100360068a9880a705c41d9813303e20764117404980ee043c097823f00a605c40a980070092117c0dd88090c6a159412c4077847e01dc0038049019e03444048a9b0a29012605181530092198a03bc07701a208fc00388090ad601fc0b28259153101fe0688007101215ac11f8153002605643f98663040a096203bc23f0112028c0a98663047e022400380a302a6) (q (ReplayFast.packedGroup 6 0xfac014800f0076002c05788550552000420a88ad030604540748024804f0584005808d1006029402980c901ae00a4007809900761d2c1218741004e02bc08b80e901b300040c140278016009c06bc02900161b32068c6a300161a7a01fc3e3139a00fa014c029000e03ec01d40298052032600380c18e5a00ea014c007007600a450380d0812b0254403405d8f2a002c3c84047818200ea01fca59145600fa00ec0dd00b9005e0a38363008e007200ac8010a9a005424c817d0432046c064815d023a0674026888506ae035c17186690ab60a244f9801681af0c8406f814d04520752026c54d060e0132049c88f043606f404940d5812e1f3a066c0b50ebd023e2e6803a811b001c043c5cb007500fe17e81df05ed005607280d7007e002c0168777017e1b3400a803f00161f345208015007e002c3e6800b003e200a01fc465002a20043e78087011e040c01f40879002035c3bc80ff0932005410c80d70ef220043e78087003609743af8abf0469021e01d858307ea240c1fa81cf058a0db2022c8bb0469007e005826b003d00760a387bf010d005600a849f100203942a680d702fa03e4159801c802b00ec07280e10b06153406b849902fa002c07c8219023603c40e782c5046a011427a817506260d6400a81b3019a0a6c06a875f011a03bc14380f7137e1f72046c00b02fa017c07982db007a1a8c3ca88f911ce1b3c04680d915162914019893505e5033600a80e50932002c10c854d01e2073c0be80d701f201140ba8313078a08d408d879501c200ec3a181851176221407582ad021602ec3af40158016086406b80f90076038411a83b30e86005445d82090141011611a854d039e0b5402281410766221400b8132808b15340e782d50236048409888850286005c14389c70536033428782c3008a03dc09c80f481ef0a8407ac3730255005e0e68017127103c626880e1027a00ea076c5f50ebd03ae0ff803b05360a343a1803d0ebe0054145821a81cb2b4c005810e81c3038406b8a751001038606b800b01fe03e206bc007007503561058224815708ec05582170a21034e145824e81a3200401fc00b046a00fa065c6cd00161b3a058c0070ef1029e028870e805b00ec003802d0a590286197801a80af22ec035402d807600b43ad8095005a0d8c02b803a813f001c07c40958016200a016c0950076001c531803b000e00b404a8a72812f002c3e6409580760254003852c812b00ec003809514a501be03785ae812b00ec048c8f900df0fc4030406b814e006a032c0050035018e12e801a80c3021400d405180160292020c26b003500ee404800b100900c607882d8805f03b400dc01b0ddd00760d08161027e002c57a81d701a6034200dc00b0dd9005e17d850e8017174c0058017046617b405e80070d561e74369812500361bcc00e871304821d1c017880b055e0aac4238059050100762e985ed017a001c119800b15b9006e2e985ed017a001c017880b007a08cc06e800b0da6049435585fb055e06fc00d84d5130e00143af82030b1225d4172861d145603ac40a84c3097e095c291806f01a9006e00b82330bda02f400385d3005e002c369880b0bf60494157801d00361e74355871304821d1c07381e30501007611985ed017a174c003802f1016002c36981250f3a1aac00b801d0e2609043a385fb055e09dc140867f03c6001200ec00710161b4c3ce86ab09aa17ec4c380050ebe0f8c07240178076174c003800b00a21b4c11983ab024a0a9400b801b0f3a1aac00e8713096a18ac05087e112ae17ec0ee8a2b07c609d40df82eb0c5e18cc01881e7050202c407b8746806306fc09283ab03ba243402080e100c2025c048837d052207dc184401d8ba6001c00586d304660eac152801700361e7435580330942007408c888d12ae17ec4c384d303be027c51582f6803b174c003802f1015005e00385d3002e002c3698233140e228200bc5d30016001c3698099046612bc2ef880b10ba0e5c028862b0fc200f426a89570bf609d40df81e30e2604943ce86ab03ba2914140840d0e8e02540fa400b8ba6002c25785ed017a001c04c801701ae217200bc5ed017a001c2e985df101608cc00e801702061f4a00bc5d30016151425785ed017a001c2ef880b04961c4c121874704661e74355801301de005c1ba8126803b174c2f680bd000e092c121800b095e0264442801d0fa601942e9800b0a8a12bc2f680bd000e08cc2ef880b04961c4c24f811701de03d400bc01704a611ca00ec5d30bda02f400382330fc20e7c2ef8a0f1015002e06585d30016092c04c85df101612d43a587d3020608ca009c1e1000722b403583010005002e00585d3046617b42ef80bd0036001c389880b09420464009888d0fa6134c01889cd003a09fc51588ca803b25fc421401390fe202a005c2330ba6002c031813f0bda02f400d80070e8e090c2ef874b101623843e9400b803a174c2f680bd0036001c04c87470e26090c25a80130bbe1d2c405800b0fa5007600e80cb800e00ee2f680bc803b174c3a387f70902174c2ef880b003a00ec1f583f10b3100ee28e85d30bbe16ac405401d8ba6177c40585ed14de032c26c84d3093a035c01e844d082a04b428d85a5003a0b2c3e94035807625fa00ec5d30f3a00d43f082dd003a0b9a096c03d0a4616ac1a483df07d6) (ReplayFast.packedGroup 6 0x660038019008e001c00c805b016100660088019003a008c387800300c2006c4c287788047001c0498085002216c406680cf01ba032c03480d70146084c01d8023099d007600c8085000e0044001835900d20a34046801c8033001c0588743003203f43ee4019800e1d0c00183b100321d7c2c7828b00fd0096001806f019a293c4f982ac80430ecc2d8806f06b205bc010806880470334067808f013500760418060803702340034019819a05041ab8023000603341d8814100560152003c0070022000c00e8060800f0044003880100fa02140668099018e006c011801880370334090806f044e006c442402380de0d6401280770505006e01182ac800f001c058401980de0334063804d006d00560688002800f001c40383411002160c00180ab0fba0ecc06680c7110a18e409040118122000a004c05f0175001e3ca80088007005405e80030bc60052001c015017a000c09f80c3001601bc066823d15ea160452d8121005a032418884c9000e01e414d80ac8007005405e8a5b00061b6c04a40038036005409f80c3001601bc06680190006271c0c28143028e2bd444280110afa0d5c15680af099602d405483d9009e02ca00dc015017a02e43af801b018604fc06680ed01121d1200dc0c3027e02f405f806f019a00d400c809d030a0a1c1828af5110a15f403a82ad015e1d7c00d80d30e8900be0528040802b00540508028802b00bc06d88070d9e01c408386db042a022c1d5803310020854045801502fa01bc06680c7010e017c16280bb05b60bd2038c80701620d0404e8070806f00dc03d40db81b6201c0fe802881bb023c18240a59146029206dc7950b46036a05ec0010179036e06d80298d9e00a43bc40db8012028604b88008013027c40380091001024604e8912801300240488234808b020406b4009900e036c3678801008a002200bc08f05bd00263a180c704020334037813d148a134426f8087002e002405040178b0600f4066806f1456042c4e7875f082602bc3ee80170559036e06d880080ef167c03b40098516002206dc0db100d006e45d801a81b7015c11a40c987660334094812102ee132c05440078192001a026c04d000d005600a80068003000400340198032001a06bc513000d01de03b800680d301a40034037806e001a008c011000d03460a78006819f04d400340cd8236001a065c1b1000d031e08680068187058400340bb81e6001a057c0bb000d02b6281800680f301e400340438086001a051c313000d027607780068127139c003400f801e0bc2047c155000d021e239800680df1534003403581ce001a007c465000f003c04f8035000e028c04a403986a60272003c06f001e22ec01a800f000e00e2037c00f026e027a004c009118a1f7202ec52b053627e202cc3d300ab02bc1c5403980d603e201ac00f006a21640664035801e001c53a8095001e00be0038292801f00d4017800f018200e41f880b910aa1d7a01ac035001d00e6017806b001d00d652d808d100d00be0178a5b001d00be01c8035005e201c06083f1019a136c07288928073003c04b80a4806b003c52d802f019a003c40384db00a900be046800f801e00bc01f80c6805f03e401780290186033401a805900c2035400589eb010a04ec04c8227007101660298034805f003c01a817d0182033407c800300ba0344403808b07fa0fbc1f083e30605003e07c8059006a00bc01480c302fa003c045402f81f2030402c802f015a282c3af402f805e016607c802900b2201c001803480b303e401a80c1019a000c0be805d01a2022c100803d11c2035403784d309b228ac17682fd010e0aac13b82810ebe0164423806480df01bc0654087854e024a01ac035007f021c0478800806b029c04a80f9006a033c06680d100ba030403080e5111a13642698a2b082a25fc4ec81df00ce0bda01ac03f006a0034005870c806b03e406a80c1019a02541f583fd01a20fac42a875f00ca047c43e82af05a20b4c0ef81e5006900fe06680c101f2035c005870d0016030407c80cd10061d043c8869f007d035e403870f0e861e54351803f882a00fa02ac06300a903060608aca819f00a406540cd8fe2002c3f940c9827e05840678018815f0e4408480ae818f0374139408381ba09ba00dc083003502d62d985a0815f16cc09c40a98b66118a01dc17b0075026608e803a812f176c01d408d8ba200ea042c15d007501f62cd803a8013155c00440438a9a0ffa01bc10d00f900b62b98244804f014c08240258b3e0d8200cc545006d004609f830a801f172c01640058bae00b2001c00b0021000600580a5004a00143a080a900160324046805300ba029440180d1000a1d04001802501ae00a400780990076119401e859b00020354042801b07e225fc13a8a2b0b5e16ac28c858505e20c5c063840b0b9213d424f8824800702bc00140018016023440180a501a2014c064800100ca002c08040018002045a002c02500160294068808d1006017406480d70052003c01d82430086127c3ed8019000a292c05a8026800b035c014800f00760264064808d0016014c02e80a5100603440128243093e010c3ed801901aa1514066859b0416001414e824708f6097c0a5863f01b500661f58a35003600645258855004f058c123875e804b002c04688030192009c08180968003))) (q (q (ReplayFast.packedGroup 4 0x6000806101021de44898009130a0272004c0d7014d00060028007000200a2003c0f9000b001c52d8007000a001c05f8009000e002c06a86cd003e290404a4009800e002c366802f000604440038009047a004400586cd0fb60eac028803d012a160c00182dd082610bc1c2871910e500462b289c906ae0ebc315805500b20f6402e80428013000c003800b022226440134007826e200404b81fd09ca07f43e780030022002410a8111002a02dc52780170f2a201c3ee8447138a0064003875e8033000c2c1801b0aa60b7447780188037137c1f785a68033000c1018a5109ee0bb430a800308260b742a9806d05ae00e4167401780ae201a00ac0150006004400482150d461e5440386cf0116160c1d58033088e000c06281230226061c025816905d1005600482150d9e022c451806a802300240be800c8013000c0088015002e00243a14017808a1f3a00ac011002a1b3c38788a30081005600885e700a5004643b835d0022000c3678743137a1c3a008c7cf10ee005a004c0730e1d000e00480bd0012178c00480bd001202fc00180950eb6296c00440038012002c00187cc801300440048aca8023041c004c04900061f3c0818806800f22ec03140038006001c00280bc800f001c03780190042024c2d88011004a005444280091001) (ReplayFast.packedGroup 2 0x5438780090016201a007c00703c20362005c00700121e54351800b145616ac2d78585002600240058795001e0c64008401580121d0c003800b00121e543518a2b0b5616bc01a858501c5000655f8000800b001404f401186da0002001c1690005002e1f5800181aa001404f80c1000a0004004c0050179)) (q (ReplayFast.packedGroup 1 0x3c001878f115a10540184013800a001c004800b001a1a8c000821512fe276420a81df00ce0b62005c005007e002c008c0050181002e00488070e86) (ReplayFast.packedGroup 0 0x88005007e001c00280090016003410a86a3100e00043af801300ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486344 : (runProg 6 (evenMask 217) (s2486344,get4 s2486344 0) p2486344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h56 h58 h60 h64 h74 h82 h94 h100 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486344 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4162 u56 56) u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 (R u26 Z1239 26) 57),Z2366,Z3328⟩,⟨(R u74 Z470 74),Z1559,(R Z2618 u179 179),Z3908⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),Z2837,Z3989⟩,⟨Z977,(R Z2193 u171 171),Z3102,Z4085⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1366 u28 28) u155 155),Z2408,Z3449⟩,⟨Z519,Z1598,(R u36 Z2663 36),(R Z3932 u56 56)⟩,⟨Z775,Z1957,(R u57 Z2927 57),Z4011⟩,⟨Z1058,Z2230,Z3155,Z4114⟩⟩,⟨⟨(R u7 Z304 7),Z1429,(R (R Z2461 u64 64) u176 176),Z3666⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u101 (R u65 Z1703 65) 101),(R u37 Z2708 37),Z3950⟩,⟨(R u1 Z827 1),Z2052,(R u121 Z2945 121),(R Z4046 u56 56)⟩,⟨(R u7 Z1139 7),(R Z2270 u100 100),(R Z3237 u191 191),Z4130⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1534 94),(R u121 Z2529 121),Z3820⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R Z1813 u100 100),(R Z2776 u56 56),Z3967⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u121 Z2109 121),(R u121 Z3027 121),Z4063⟩,⟨Z1193,Z2332,(R u128 Z3302 128),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4166 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1248 57),Z2374,Z3382⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1564,Z2636,Z3918⟩,⟨(R u71 Z749 71),(R u101 Z1895 101),Z2856,Z3993⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2214,(R u57 Z3112 57),Z4089⟩⟩,⟨⟨Z155,Z1378,Z2430,Z3524⟩,⟨Z526,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2678,Z3936⟩,⟨Z780,(R u37 (R u7 Z1973 7) 37),(R u121 Z2933 121),Z4016⟩,⟨Z1092,(R u36 Z2238 36),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4118⟩⟩,⟨⟨(R u71 Z322 71),Z1439,Z2483,Z3699⟩,⟨(R u74 Z575 74),(R u36 Z1724 36),(R u101 Z2729 101),Z3954⟩,⟨(R u82 (R u65 Z847 65) 82),Z2064,(R u121 Z2977 121),Z4050⟩,⟨(R u7 Z1148 7),(R u37 Z2281 37),Z3263,Z4134⟩⟩,⟨⟨Z386,(R u94 Z1541 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3854⟩,⟨(R u94 (R u74 Z684 74) 94),(R u36 Z1831 36),Z2790,Z3974⟩,⟨Z924,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z3037 121),Z4068⟩,⟨(R Z1206 u56 56),Z2340,(R u128 Z3306 128),(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1279 121),Z2386,Z3388⟩,⟨Z497,Z1579,Z2643,Z3923⟩,⟨Z764,(R u101 Z1901 101),(R u57 Z2919 57),Z3997⟩,⟨Z1006,Z2220,(R u121 Z3136 121),(R Z4095 u56 56)⟩⟩,⟨⟨(R u36 Z160 36),Z1390,Z2439,Z3610⟩,⟨Z538,(R u128 (R u94 Z1636 94) 128),Z2686,Z3940⟩,⟨Z795,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121),Z4037⟩,⟨(R u94 Z1104 94),Z2253,(R u128 (R u94 Z3188 94) 128),Z4122⟩⟩,⟨⟨(R u71 Z332 71),Z1447,(R u57 Z2497 57),Z3749⟩,⟨Z599,Z1729,Z2753,Z3958⟩,⟨(R u65 Z856 65),(R u57 Z2076 57),Z2999,Z4055⟩,⟨(R u71 Z1167 71),(R u101 Z2304 101),(R u128 Z3294 128),Z4138⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u94 (R Z1551 u90 90) 94),(R u82 Z2583 82),Z3896⟩,⟨(R u7 Z713 7),(R (R u36 Z1839 36) u164 164),Z2796,Z3978⟩,⟨Z948,Z2145,(R u121 Z3041 121),Z4072⟩,⟨Z1221,Z2345,(R u128 Z3310 128),(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1362 u28 28) u155 155),Z2394,Z3427⟩,⟨Z509,Z1586,Z2647,Z3927⟩,⟨Z771,(R u37 Z1911 37),(R u57 Z2923 57),Z4007⟩,⟨Z1032,Z2224,(R u121 Z3143 121),Z4099⟩⟩,⟨⟨(R Z269 u5 5),Z1425,(R (R Z2456 u64 64) u176 176),Z3651⟩,⟨Z551,(R u37 (R u1 Z1677 1) 37),(R Z2696 u100 100),Z3945⟩,⟨Z802,Z2026,(R u121 Z2941 121),Z4042⟩,⟨Z1129,Z2261,(R (R Z3233 u64 64) u191 191),(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 Z337 7),Z1499,(R u121 Z2516 121),Z3757⟩,⟨Z635,(R (R Z1761 u66 66) u100 100),Z2770,Z3963⟩,⟨(R u82 Z903 82),(R u121 Z2096 121),(R u57 Z3013 57),Z4059⟩,⟨(R u71 Z1175 71),(R u101 Z2316 101),(R u128 Z3298 128),Z4142⟩⟩,⟨⟨(R u65 Z424 65),Z1555,Z2607,Z3901⟩,⟨(R u7 Z720 7),(R u37 Z1874 37),Z2824,Z3983⟩,⟨Z964,Z2170,(R u128 Z3095 128),(R Z4076 u60 60)⟩,⟨Z1226,Z2351,Z3321,(R Z4158 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4163 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2367,Z3372⟩,⟨(R u74 Z473 74),Z1560,(R Z2620 u179 179),Z3909⟩,⟨(R u71 Z742 71),(R u101 Z1890 101),Z2839,Z3990⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R Z2194 u171 171),(R u57 Z3106 57),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1370,Z2409,Z3469⟩,⟨Z522,Z1603,Z2674,(R Z3933 u60 60)⟩,⟨Z776,Z1958,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4013 u56 56)⟩,⟨(R Z1070 u69 69),(R u36 Z2232 36),Z3158,Z4115⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1430,(R u128 Z2464 128),Z3668⟩,⟨(R (R Z571 u28 28) u140 140),(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37),Z3951⟩,⟨(R u82 (R u65 Z840 65) 82),Z2057,(R u121 Z2973 121),(R Z4047 u60 60)⟩,⟨(R u7 Z1143 7),(R Z2271 u100 100),(R u128 Z3240 128),Z4131⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1535 94),Z2537,Z3823⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R Z1814 u100 100),Z2780,Z3971⟩,⟨Z917,Z2117,(R u121 Z3028 121),Z4064⟩,⟨Z1196,Z2333,(R u128 Z3303 128),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1274 121),Z2382,Z3384⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1566,Z2639,Z3920⟩,⟨(R u71 Z751 71),(R u101 Z1896 101),(R u128 Z2887 128),Z3994⟩,⟨(R u82 Z999 82),Z2217,(R u57 Z3116 57),Z4090⟩⟩,⟨⟨(R u36 Z156 36),Z1384,Z2432,Z3545⟩,⟨Z529,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2680,Z3937⟩,⟨Z782,(R u37 (R u7 Z1974 7) 37),(R u121 Z2934 121),Z4034⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R u36 Z2241 36),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4119⟩⟩,⟨⟨(R u71 Z327 71),Z1440,Z2488,Z3701⟩,⟨(R u74 Z576 74),(R u36 Z1726 36),(R u101 Z2740 101),Z3955⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u121 Z2978 121),Z4051⟩,⟨(R u7 Z1149 7),(R u37 Z2285 37),(R u128 Z3291 128),Z4135⟩⟩,⟨⟨Z387,(R u94 Z1542 94),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3866⟩,⟨(R u74 Z685 74),(R u36 Z1834 36),Z2791,Z3975⟩,⟨Z926,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z3038 121),Z4069⟩,⟨Z1212,Z2341,(R u128 Z3307 128),Z4151⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u121 Z1280 121),Z2388,Z3390⟩,⟨Z499,Z1580,Z2644,Z3924⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),(R u57 Z2920 57),Z3998⟩,⟨(R u82 Z1012 82),Z2221,(R u121 Z3137 121),(R Z4096 u56 56)⟩⟩,⟨⟨(R u36 Z161 36),Z1391,Z2442,Z3612⟩,⟨Z540,(R u128 (R u94 Z1645 94) 128),Z2688,Z3941⟩,⟨Z797,(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121),Z4039⟩,⟨(R u94 Z1110 94),Z2255,Z3211,Z4123⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1469 u30 30) u157 157),(R u57 Z2499 57),Z3752⟩,⟨Z602,Z1732,Z2758,Z3959⟩,⟨(R u82 Z891 82),(R u57 Z2080 57),(R u57 Z3010 57),Z4056⟩,⟨(R u71 Z1171 71),(R u101 Z2307 101),(R u128 Z3295 128),Z4139⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u94 (R Z1552 u90 90) 94),Z2588,Z3897⟩,⟨(R u7 Z714 7),(R (R u36 Z1840 36) u164 164),Z2797,Z3979⟩,⟨Z952,(R u74 Z2158 74),(R u128 Z3084 128),Z4073⟩,⟨Z1223,Z2346,(R u128 Z3314 128),(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1363 u28 28) u155 155),Z2395,Z3430⟩,⟨Z512,Z1590,(R u36 Z2650 36),Z3929⟩,⟨Z772,(R u37 Z1913 37),(R u57 Z2924 57),Z4008⟩,⟨(R Z1046 u5 5),(R u36 Z2225 36),(R u121 Z3144 121),Z4100⟩⟩,⟨⟨(R Z270 u5 5),Z1426,(R (R Z2458 u64 64) u176 176),Z3661⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u37 (R u1 Z1678 1) 37),Z2700,Z3946⟩,⟨Z807,(R u36 Z2029 36),(R u121 Z2942 121),Z4043⟩,⟨(R u7 Z1132 7),Z2262,(R (R Z3234 u64 64) u191 191),(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1528 94),(R u121 Z2519 121),Z3773⟩,⟨(R Z647 u69 69),Z1765,Z2771,Z3964⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u121 Z2100 121),(R u57 Z3014 57),Z4060⟩,⟨Z1182,(R u101 Z2317 101),(R u128 Z3299 128),(R Z4143 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),Z1556,Z2613,Z3905⟩,⟨(R u7 Z722 7),(R u37 Z1883 37),(R Z2829 u56 56),Z3984⟩,⟨Z966,Z2181,(R u128 Z3096 128),Z4077⟩,⟨Z1227,Z2356,Z3322,(R Z4159 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4164 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 (R u26 Z1244 26) 57),Z2368,Z3373⟩,⟨(R u74 Z479 74),Z1562,Z2630,Z3910⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),Z2843,Z3991⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R Z2195 u171 171),(R u57 Z3110 57),Z4087⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1372,Z2415,Z3470⟩,⟨Z523,Z1606,Z2675,(R Z3934 u60 60)⟩,⟨Z777,(R u37 (R u7 Z1962 7) 37),(R u121 Z2930 121),(R Z4014 u60 60)⟩,⟨(R Z1072 u69 69),(R u36 Z2234 36),Z3166,Z4116⟩⟩,⟨⟨(R u71 Z320 71),Z1437,(R u128 Z2469 128),Z3670⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1712,(R u37 Z2712 37),Z3952⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z2058 u100 100),(R u121 Z2974 121),Z4048⟩,⟨(R u7 Z1145 7),Z2276,(R u128 Z3246 128),Z4132⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1536 94),Z2541,Z3824⟩,⟨(R (R Z676 u30 30) u142 142),Z1817,Z2783,Z3972⟩,⟨Z921,Z2122,(R u121 Z3029 121),Z4065⟩,⟨Z1199,Z2335,(R u128 Z3304 128),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1276 121),Z2383,Z3385⟩,⟨Z493,Z1568,Z2641,Z3921⟩,⟨Z758,(R u101 Z1898 101),(R u128 Z2894 128),(R Z3995 u56 56)⟩,⟨(R u82 Z1000 82),Z2218,(R u57 Z3117 57),Z4091⟩⟩,⟨⟨Z158,Z1388,Z2435,Z3550⟩,⟨Z531,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2682,Z3938⟩,⟨Z790,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121),Z4035⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2250,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4120⟩⟩,⟨⟨(R u71 Z328 71),(R Z1441 u90 90),(R u57 Z2490 57),Z3745⟩,⟨Z581,(R u36 Z1727 36),(R u101 Z2742 101),(R Z3956 u56 56)⟩,⟨(R u65 Z851 65),(R u57 Z2070 57),(R u121 Z2980 121),Z4052⟩,⟨(R u71 Z1161 71),(R u37 Z2287 37),(R u128 Z3292 128),(R Z4136 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R u94 Z1546 94),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3868⟩,⟨(R u7 Z707 7),(R u36 Z1837 36),Z2792,(R Z3976 u56 56)⟩,⟨Z945,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3039 121),Z4070⟩,⟨Z1213,Z2342,(R u128 Z3308 128),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1341,Z2389,Z3424⟩,⟨Z500,Z1584,Z2645,Z3925⟩,⟨Z768,(R u37 Z1907 37),(R u57 Z2921 57),Z4000⟩,⟨Z1021,Z2222,(R u121 Z3138 121),(R Z4097 u60 60)⟩⟩,⟨⟨Z184,Z1392,Z2444,Z3613⟩,⟨Z541,(R u37 (R u1 Z1666 1) 37),Z2691,Z3943⟩,⟨Z799,Z2011,(R u121 Z2939 121),Z4040⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2256,Z3231,(R Z4124 u56 56)⟩⟩,⟨⟨Z334,(R (R Z1470 u30 30) u157 157),(R u57 Z2503 57),Z3754⟩,⟨(R Z621 u5 5),Z1755,Z2760,Z3960⟩,⟨(R u82 Z894 82),Z2086,(R u57 Z3011 57),Z4057⟩,⟨(R u71 Z1172 71),(R u101 Z2311 101),(R u128 Z3296 128),Z4140⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1553,Z2594,Z3898⟩,⟨(R u7 Z716 7),(R (R u36 Z1842 36) u164 164),Z2806,Z3980⟩,⟨Z958,(R u74 Z2161 74),(R u128 Z3090 128),Z4074⟩,⟨Z1224,Z2348,(R u128 Z3316 128),Z4156⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1364 u28 28) u155 155),Z2401,Z3443⟩,⟨Z514,Z1592,Z2651,Z3930⟩,⟨Z773,(R u37 Z1915 37),(R u57 Z2925 57),Z4009⟩,⟨(R Z1049 u5 5),Z2227,(R u121 Z3149 121),Z4101⟩⟩,⟨⟨Z293,Z1427,(R (R Z2459 u64 64) u176 176),Z3663⟩,⟨(R (R Z568 u10 10) u140 140),(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3947⟩,⟨Z810,(R Z2035 u56 56),(R u121 Z2943 121),Z4044⟩,⟨(R u7 Z1135 7),Z2265,(R (R Z3235 u64 64) u191 191),Z4128⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1529 94),(R u121 Z2523 121),Z3816⟩,⟨Z652,(R u36 Z1773 36),Z2772,Z3965⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u121 Z2102 121),(R u57 Z3015 57),(R Z4061 u56 56)⟩,⟨Z1184,Z2325,(R u128 Z3300 128),(R Z4144 u60 60)⟩⟩,⟨⟨(R u65 Z431 65),Z1557,(R Z2615 u179 179),Z3906⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),(R Z2830 u56 56),Z3985⟩,⟨Z970,Z2183,(R u128 Z3097 128),Z4078⟩,⟨Z1229,Z2361,Z3323,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4165 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 (R u26 Z1245 26) 57),Z2373,Z3380⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1563,Z2632,Z3914⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),Z2855,Z3992⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2205,(R u57 Z3111 57),Z4088⟩⟩,⟨⟨Z141,Z1375,Z2420,Z3519⟩,⟨Z525,Z1614,Z2677,Z3935⟩,⟨Z778,(R u37 (R u7 Z1971 7) 37),(R u121 Z2932 121),Z4015⟩,⟨Z1076,Z2236,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4117⟩⟩,⟨⟨(R u71 Z321 71),Z1438,(R u128 Z2471 128),Z3689⟩,⟨(R u74 Z574 74),(R u36 Z1723 36),(R u37 Z2716 37),Z3953⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z2059 u100 100),(R u121 Z2975 121),Z4049⟩,⟨(R u7 Z1146 7),(R u37 Z2278 37),(R u128 Z3247 128),Z4133⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1540 94),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u36 Z1819 36),Z2784,Z3973⟩,⟨Z922,(R (R Z2138 u58 58) u170 170),(R u121 Z3036 121),Z4066⟩,⟨(R Z1205 u56 56),Z2339,(R u128 Z3305 128),(R Z4149 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1277 121),Z2385,Z3386⟩,⟨Z496,Z1569,Z2642,Z3922⟩,⟨Z761,(R u101 Z1899 101),Z2908,(R Z3996 u60 60)⟩,⟨Z1004,Z2219,(R u57 Z3118 57),Z4094⟩⟩,⟨⟨(R u36 Z159 36),Z1389,Z2437,Z3551⟩,⟨Z535,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2684,Z3939⟩,⟨Z791,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121),Z4036⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2252,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4121⟩⟩,⟨⟨(R u71 Z330 71),(R Z1446 u90 90),(R u57 Z2493 57),Z3746⟩,⟨Z597,(R u36 Z1728 36),Z2748,(R Z3957 u60 60)⟩,⟨(R u65 Z853 65),(R u57 Z2074 57),(R Z2998 u90 90),Z4054⟩,⟨(R u71 Z1165 71),(R u37 Z2291 37),(R u128 Z3293 128),(R Z4137 u60 60)⟩⟩,⟨⟨(R u1 Z405 1),(R u94 (R Z1547 u90 90) 94),Z2570,Z3895⟩,⟨(R u7 Z710 7),(R u36 Z1838 36),Z2794,(R Z3977 u60 60)⟩,⟨Z947,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z3040 121),Z4071⟩,⟨Z1215,Z2343,(R u128 Z3309 128),Z4153⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1360,Z2392,Z3425⟩,⟨Z503,Z1585,Z2646,Z3926⟩,⟨Z770,(R u37 Z1908 37),(R u57 Z2922 57),Z4002⟩,⟨Z1025,Z2223,(R u121 Z3142 121),(R Z4098 u60 60)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),Z1393,Z2450,Z3645⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),(R Z2694 u100 100),Z3944⟩,⟨Z801,(R u36 Z2022 36),(R u121 Z2940 121),Z4041⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2259,(R (R Z3232 u64 64) u191 191),(R Z4125 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1472 u30 30) u157 157),Z2511,Z3756⟩,⟨(R Z625 u5 5),(R (R Z1760 u66 66) u100 100),Z2762,Z3961⟩,⟨(R u82 Z897 82),(R u121 Z2093 121),(R u57 Z3012 57),Z4058⟩,⟨(R u71 Z1174 71),(R u101 Z2313 101),(R u128 Z3297 128),Z4141⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1554,Z2601,Z3899⟩,⟨(R u7 Z719 7),(R (R u36 Z1843 36) u164 164),Z2817,Z3982⟩,⟨Z961,Z2164,(R u128 Z3091 128),(R Z4075 u56 56)⟩,⟨Z1225,Z2349,Z3318,Z4157⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1365 u28 28) u155 155),Z2404,Z3446⟩,⟨Z515,Z1597,(R u36 Z2657 36),(R Z3931 u56 56)⟩,⟨Z774,(R u101 Z1932 101),(R u57 Z2926 57),Z4010⟩,⟨Z1054,(R u36 Z2228 36),(R u121 Z3150 121),Z4102⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1428,(R (R Z2460 u64 64) u176 176),Z3665⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),Z3949⟩,⟨Z811,Z2051,(R u121 Z2944 121),Z4045⟩,⟨(R u7 Z1137 7),Z2268,(R (R Z3236 u64 64) u191 191),Z4129⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1530 94),(R u121 Z2525 121),Z3817⟩,⟨Z656,Z1791,Z2773,Z3966⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u121 Z2106 121),(R u121 Z3026 121),(R Z4062 u60 60)⟩,⟨Z1187,Z2329,(R u128 Z3301 128),Z4145⟩⟩,⟨⟨(R u74 Z467 74),Z1558,(R Z2616 u179 179),Z3907⟩,⟨(R u7 Z725 7),(R u37 (R Z1888 u5 5) 37),Z2833,Z3988⟩,⟨Z976,(R Z2191 u171 171),Z3098,Z4082⟩,⟨Z1235,Z2362,Z3324,Z4161⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486344 ok2486344)
