import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2194559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (lf 95119098552453) (lf 141300197744801) (lf 68726792429645)) (node (node (lf 918828892453707908) (lf 10469408796) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739125925) (lf 15906480325) (lf 8523800679)) (node (node (lf 6715326495144419672198) (lf 105565599039546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464594523139899412) (lf 16846151899) (lf 9445881521099733975230)) (node (lf 12819112095) (lf 68723839311917) (lf 1859683) (lf 3522861))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 100617059360931) (lf 811075) (lf 62129856897071)) (node (node (lf 5435957257) (lf 102265856147496) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 12396716473473078771788) (lf 7919698008)) (node (node (lf 6789122479188201341064) (lf 12885819456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617327796375) (lf 14832853149) (lf 3252619)) (node (lf 53328528777233) (lf 1135011022429847708) (lf 1892455) (lf 3350935))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 14027382981) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 13892943916) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 134155184259220) (lf 16846250171)) (node (node (lf 102815008776339) (lf 17047249022) (lf 102815008776339) (lf 102815008776339)) (lf 105565532782744) (lf 53332690001951) (lf 3326223)) (node (lf 123705863938193) (lf 106115691405487) (lf 62129454243941) (lf 3260747))) (node (node (node (lf 10268778629) (lf 94568200896536) (lf 10268778629) (lf 10268778629)) (lf 102816082649251) (lf 1794253) (lf 2023651)) (node (node (lf 10537312389) (lf 819252) (lf 10537312389) (lf 10537312389)) (lf 106114751733905) (lf 1108007568553853078) (lf 9445872513899808129212)) (node (node (lf 86322065875085) (lf 15033204832) (lf 86322065875085) (lf 86322065875085)) (lf 9224227823600260169882) (lf 53332555800609) (lf 3178789)) (node (lf 12013854883) (lf 9371810785588751483038) (lf 15906726115) (lf 3342691)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 106115557105825) (lf 110016382146554406048989228)) (node (node (lf 9961593105864873607174) (lf 13087506460) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739076749) (lf 1695823) (lf 7986798647)) (node (node (lf 48929945346069) (lf 123157785346106) (lf 48929945346069) (lf 48929945346069)) (lf 11363464594523139899412) (lf 68725987057755) (lf 141304359002337)) (node (lf 14966579355) (lf 68723570810909) (lf 15772475619) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (lf 8486285992611741450374) (lf 1859779) (lf 140203773452463)) (node (node (lf 10805715085) (lf 117659019165736) (lf 10805715085) (lf 10805715085)) (lf 12819243183) (lf 1008921229322190992) (lf 8389615723)) (node (node (lf 828750302635278472) (lf 1597519) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651925158) (lf 15101304989) (lf 3350935)) (node (lf 53330676293649) (lf 69823350956091) (lf 108203214782563847118798886) (lf 3473729))) (node (node (node (lf 1122439) (lf 14362402902) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 14027366537) (lf 974899)) (node (node (lf 29138736029715) (lf 126455380754476) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 1761367) (lf 1711436586065690684)) (node (node (lf 981871590655615122) (lf 1695844) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 140202833862871) (lf 3227927)) (node (lf 123708011454617) (lf 106115691372703) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 11342585993) (lf 105563317338136) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 1925315) (lf 2056403)) (node (node (lf 47832447000599) (lf 17046683700) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 6510288921) (lf 14093884496544902529118)) (node (node (lf 8117288054694580748428) (lf 139653010145376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026781) (lf 141302345490653) (lf 3309863)) (node (lf 29139809902627) (lf 11806208975238779502624) (lf 16040943787) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 9445602264933595545776) (lf 138554371817644)) (node (node (lf 1302663) (lf 10469802012) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 909391) (lf 17114783927)) (node (node (lf 10330320810210796666888) (lf 138550948364346) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 68725987057693) (lf 141304291885280)) (node (lf 1318945) (lf 103916399599773) (lf 59930430972003) (lf 3359031))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 13221568645) (lf 13221568645)) (lf 57727112241189) (lf 13758931077) (lf 62129856946281)) (node (node (lf 11879587985) (lf 11275206696) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 1728659) (lf 8523833403)) (node (node (lf 50031738724379) (lf 819267) (lf 50031738724379) (lf 50031738724379)) (lf 9076653868811560468630) (lf 16980353229) (lf 3514795)) (node (lf 123705863954589) (lf 69823350956079) (lf 135805189808295) (lf 3227973))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 127557309087880) (lf 811059)) (node (node (lf 29139004465157) (lf 12214255668) (lf 29139004465157) (lf 29139004465157)) (lf 91880723694654925561987088) (lf 52232775720983) (lf 139105067180221)) (node (node (lf 15944730714125) (lf 16913129596) (lf 15944730714125) (lf 15944730714125)) (lf 105015911211163) (lf 9371954918371161129118) (lf 3244315)) (node (lf 1335331) (lf 105015911309487) (lf 7047258153) (lf 3178845))) (node (node (node (lf 95117487743109) (lf 123155503644696) (lf 95117487743109) (lf 95117487743109)) (lf 90673421184014633310388236) (lf 7315628109) (lf 1728691)) (node (node (lf 87421443301523) (lf 13893025846) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 6376087579) (lf 14093884494345342271550)) (node (node (lf 8117414157133615890572) (lf 17046683748) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860085) (lf 141302345474257) (lf 3195179)) (node (lf 55528357437477) (lf 1441187619047604256) (lf 68727060930667) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 9445602263833815416992) (lf 1957999)) (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 1958095) (lf 7986815065)) (node (node (lf 101715094462613) (lf 117660629778496) (lf 101715094462613) (lf 101715094462613)) (lf 11437512784544503578646) (lf 15101305051) (lf 3187075)) (node (lf 53330676293663) (lf 139101174472877) (lf 107598382910851810972958756) (lf 3359035))) (node (node (node (lf 11074183301) (lf 12483354682) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 12027664488512300269574) (lf 13577312605488510992464)) (node (node (lf 1543675923) (lf 100067101294636) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 14161584277) (lf 16980598971)) (node (node (lf 87421711769747) (lf 917571) (lf 87421711769747) (lf 87421711769747)) (lf 106115288604825) (lf 9298167940976811278492) (lf 3162383)) (node (lf 88521223381137) (lf 69823216705591) (lf 9076843046387410583718) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 16912539772) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318601250) (lf 876635) (lf 2007267)) (node (node (lf 10537312403) (lf 647220) (lf 10537312403) (lf 10537312403)) (lf 106114751783081) (lf 1108007568553951430) (lf 139104127525053)) (node (node (lf 85837127663781805736230924) (lf 126458199326806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029098) (lf 53332690051105) (lf 3440925)) (node (lf 11208532131) (lf 140200551866527) (lf 7449976939) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292645) (lf 14027432133) (lf 1040503)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 14832853203) (lf 140204310257855)) (node (node (lf 2080595991) (lf 16912449648) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 1153045214564941984) (lf 3375405)) (node (lf 55528894341157) (lf 106115691421857) (lf 62129722662957) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (lf 94569275629730) (lf 106115557171377) (lf 68726792429613)) (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (lf 130303739125901) (lf 15906611405) (lf 8523800663)) (node (node (lf 7895918115861830975622) (lf 13087752250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136125476) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 14966595743) (lf 68723839311901) (lf 6913040483) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 127005875298467) (lf 1614019) (lf 110620845065368920025317422)) (node (node (lf 3288604689) (lf 105564391079976) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 15101206733) (lf 7919698008)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 139103053766813) (lf 3285391)) (node (lf 53330676293661) (lf 1564735) (lf 57731273482279) (lf 3375425))) (node (node (node (lf 188423) (lf 1695751) (lf 188423) (lf 188423)) (lf 101716705222793) (lf 13356277897) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 134154513055892) (lf 16846119099)) (node (node (lf 120409073901723) (lf 14362992726) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 105784551419033653416149022) (lf 3490065)) (node (lf 123708011454621) (lf 106115691405471) (lf 7047274597) (lf 3293515))) (node (node (node (lf 11342520453) (lf 10200973336) (lf 11342520453) (lf 11342520453)) (lf 129205167055019) (lf 1925325) (lf 2023635)) (node (node (lf 702645114753925252) (lf 15435874356) (lf 702645114753925252) (lf 702645114753925252)) (lf 797232803100295312) (lf 6510288983) (lf 9335178535360133824700)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 1548349) (lf 12986944728738600517664) (lf 3211559)) (node (lf 15235113123) (lf 9371810785588483047582) (lf 16846266603) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 141300197695649) (lf 139104127639725)) (node (node (lf 1187975) (lf 13892812828) (lf 1187975) (lf 1187975)) (lf 6936768500368374268044) (lf 663631) (lf 7986667575)) (node (node (lf 48930482233367) (lf 12483067962) (lf 48930482233367) (lf 48930482233367)) (lf 1387141674136010772) (lf 68725718605853) (lf 141304359002305)) (node (lf 12819095703) (lf 106115557187757) (lf 15504007331) (lf 3473717))) (node (node (node (lf 2483200005) (lf 10201653272) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 1613893) (lf 1144045712696983758)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 12470404365078690807826) (lf 8389615707)) (node (node (lf 828750302635262088) (lf 1695939) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653869361651925142) (lf 139103322218701) (lf 3416479)) (node (lf 87046200935750735069642768) (lf 35738356211759) (lf 108203214755541699262988326) (lf 3506497))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 127557309087940) (lf 1007715)) (node (node (lf 29139004465171) (lf 11543642156) (lf 29139004465171) (lf 29139004465171)) (lf 35737416572945) (lf 52232775721043) (lf 1711436586065559612)) (node (node (lf 981886983952621714) (lf 15436734566) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665754) (lf 140202833862815) (lf 3277079)) (node (lf 123708011454609) (lf 140200686117047) (lf 7047274537) (lf 3195219))) (node (node (node (lf 11342651529) (lf 13087473688) (lf 11342651529) (lf 11342651529)) (lf 59926403964965) (lf 1925339) (lf 2056371)) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 6376104027) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939732) (lf 15435874404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 123710025212065) (lf 3375401)) (node (lf 29140078338083) (lf 1441187619047702576) (lf 15772442795) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 9445602264933595545760) (lf 130307833036972)) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (lf 8707709974640019669132) (lf 1712335) (lf 16577781975)) (node (node (lf 10330573015638421454868) (lf 139650460008506) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 65424633159703) (lf 68725718491165) (lf 141304291885248)) (node (lf 35736342749213) (lf 139100906021037) (lf 59930430971941) (lf 3408183))) (node (node (node (lf 10000375941) (lf 425991) (lf 10000375941) (lf 10000375941)) (lf 57727649128487) (lf 1613957) (lf 62129856946257)) (node (node (lf 14027071633) (lf 138549740404776) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 14698602707) (lf 17114833147)) (node (node (lf 10404224882845128286226) (lf 1597540) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719529) (lf 14832738461) (lf 3547567)) (node (lf 106113677910169) (lf 69823350956063) (lf 9076870068535266394310) (lf 3342661))) (node (node (node (lf 13745036271621) (lf 917511) (lf 13745036271621) (lf 13745036271621)) (lf 32438613270563) (lf 127557309071496) (lf 13651140118577370775602)) (node (node (lf 10182728842672787832836) (lf 12482723892) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 91882494582086001678942224) (lf 48934106488855) (lf 141304224653533)) (node (node (lf 51129237069837) (lf 17047347326) (lf 51129237069837) (lf 51129237069837)) (lf 138001528610971) (lf 9371950412022486253726) (lf 3277083)) (node (lf 2617548835) (lf 105015911309471) (lf 7584161833) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 10201366552) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651596) (lf 6241755149) (lf 9224480056518695862450)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 6107586587) (lf 141304358887647)) (node (node (lf 1302559) (lf 15435956326) (lf 1302559) (lf 1302559)) (lf 33539064438813) (lf 123709890896033) (lf 3260715)) (node (lf 29139809902597) (lf 1441187618913386528) (lf 68726792478821) (lf 3178861)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 1597507) (lf 62129856929895)) (node (node (lf 2214731789) (lf 94569274638376) (lf 2214731789) (lf 2214731789)) (lf 3288719399) (lf 1712209) (lf 7919698008)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (lf 11437512780695877238806) (lf 139103322218715) (lf 3195139)) (node (lf 18143888220177) (lf 139101174472861) (lf 13134550210374361710628) (lf 3391803))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 128104447402149) (lf 12027736546106338197510) (lf 13577312605488510992432)) (node (node (lf 1812111379) (lf 102266124582956) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 14832672917) (lf 17114816747)) (node (node (lf 102815008792731) (lf 1597552) (lf 102815008792731) (lf 102815008792731)) (lf 105565532897448) (lf 1826911) (lf 3211535)) (node (lf 106113677893785) (lf 69823216705583) (lf 9076870068535266164902) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 17046757502) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 12175328519692063703106) (lf 2007251)) (node (node (lf 86321931657349) (lf 1695796) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 999917328870719638) (lf 9445872513900345131228)) (node (node (lf 88521223397525) (lf 14362214486) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150620029082) (lf 53332690018385) (lf 3473693)) (node (lf 11476967587) (lf 140200551833775) (lf 7315742763) (lf 3490145))) (node (node (node (lf 918820095555379332) (lf 139648178307096) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915728511147) (lf 14832771277) (lf 974951)) (node (node (lf 118209782161559) (lf 12214730806) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 16846135515) (lf 140203773386943)) (node (node (lf 6375596059) (lf 17046683760) (lf 6375596059) (lf 6375596059)) (lf 35738221977629) (lf 9445746397716005126304) (lf 3391789)) (node (lf 55528894275589) (lf 106115691389089) (lf 68727060930637) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (lf 94569074278532) (lf 106115557171361) (lf 68726792233005)) (node (node (lf 385041) (lf 102265050841116) (lf 385041) (lf 385041)) (lf 130304007577765) (lf 15906480269) (lf 8523800631)) (node (node (lf 7896026205551422750854) (lf 13893058618) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (lf 10671579287) (lf 33538661785629) (lf 7181475939) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 1630403) (lf 140203773485287)) (node (node (lf 82209907429036952849055752) (lf 13087604776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 123709085556881) (lf 852056)) (node (node (lf 828750302635278484) (lf 139650862661696) (lf 828750302635278484) (lf 828750302635278484)) (lf 135802505322647) (lf 15101305037) (lf 3293443)) (node (lf 35736342700049) (lf 35738356244535) (lf 61029942616103) (lf 3408193))) (node (node (node (lf 319495) (lf 1105999) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 15638077639) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 123156845821996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 1098999269451923604) (lf 2072701)) (node (node (lf 120409073868947) (lf 15034081376) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 123710025195735) (lf 3178773)) (node (lf 106113677861009) (lf 140200686117051) (lf 57731273498665) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 100065759117336) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 1925327) (lf 2023603)) (node (node (lf 1237015) (lf 917556) (lf 1237015) (lf 1237015)) (lf 864788446912544912) (lf 53332287348761) (lf 9445872510601273245884)) (node (node (lf 103914654638229) (lf 15033303136) (lf 103914654638229) (lf 103914654638229)) (lf 35738222026805) (lf 12986944728738600452128) (lf 3227943)) (node (lf 8338730055520019054755) (lf 9371806279240076607646) (lf 15906726059) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 141300197630113) (lf 139104127393965)) (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 647239) (lf 17114783975)) (node (node (lf 48930482233365) (lf 126456320278586) (lf 48930482233365) (lf 48930482233365)) (lf 1499191) (lf 68725987057741) (lf 141304358772929)) (node (lf 14966579351) (lf 106115557187741) (lf 15772442787) (lf 3506485))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 1459208065340948484) (lf 1076488969238724782)) (node (node (lf 11879456905) (lf 11275108392) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 1761491) (lf 8389615675)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 123709890863261) (lf 3449251)) (node (lf 88521357631641) (lf 35738356211743) (lf 131407277777095) (lf 3522881))) (node (node (node (lf 1368199) (lf 819207) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 114362498449544) (lf 1007699)) (node (node (lf 29139004497941) (lf 138550008840236) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 48934106587159) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 917583) (lf 1286173) (lf 1286173)) (lf 105016045559987) (lf 140202699612375) (lf 3408153)) (node (lf 7084274890716363292816) (lf 140200686117039) (lf 7584161893) (lf 3359063))) (node (node (node (lf 9887797121270329483268) (lf 13892780056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59927477723179) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 84022336846697872777953286) (lf 105565330604086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187619) (lf 6241869907) (lf 14093884496544902398014)) (node (node (lf 8117414157133615939724) (lf 917604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33539064504365) (lf 123710025113761) (lf 3408169)) (node (lf 55528894275619) (lf 1441187619047702560) (lf 9224444023324234498218) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 96218610196643) (lf 9445602264933595480224) (lf 1135037413930401964)) (node (node (lf 1433759) (lf 10469900316) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 1695943) (lf 16577781943)) (node (node (lf 88520954929301) (lf 13087801408) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 12839492374438441861196) (lf 141304291655872)) (node (lf 53328528793629) (lf 139100906021021) (lf 13134568226422340206660) (lf 3424567))) (node (node (node (lf 11074117765) (lf 1105972) (lf 11074117765) (lf 11074117765)) (lf 57727649128485) (lf 13758931077) (lf 62129856913489)) (node (node (lf 14027202705) (lf 139649252048936) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 14430134419) (lf 16980599019)) (node (node (lf 10404368998033204142098) (lf 15435874371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719513) (lf 16980353181) (lf 3383707)) (node (lf 123705863954585) (lf 34638576148527) (lf 9076870068535266394278) (lf 3227975))) (node (node (node (lf 22541129293829) (lf 1106032) (lf 22541129293829) (lf 22541129293829)) (lf 58827831877675) (lf 745549) (lf 2023669)) (node (node (lf 86321931657363) (lf 12885426228) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 103367511432038939215151126) (lf 141304224522429)) (node (node (lf 18143888187405) (lf 123159664394326) (lf 18143888187405) (lf 18143888187405)) (lf 102816351084699) (lf 1843297) (lf 3326235)) (node (lf 2885984291) (lf 140200551866551) (lf 15638257833) (lf 3293535))) (node (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238057828838834188) (lf 7315496973) (lf 2072821)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 8255135771) (lf 141304358756543)) (node (node (lf 2214846491) (lf 138553901154406) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 1153045214564942032) (lf 3309867)) (node (lf 55528894308389) (lf 106115691421881) (lf 68726792478765) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 565315) (lf 69826572574827)) (node (node (lf 2214731785) (lf 11274715176) (lf 2214731785) (lf 2214731785)) (lf 7449485359) (lf 62128917192781) (lf 966760)) (node (node (lf 88520954912905) (lf 12885721152) (lf 88520954912905) (lf 88520954912905)) (lf 11437512784544503480342) (lf 123709890977949) (lf 3219847)) (node (lf 35736342732825) (lf 139100905906333) (lf 13134568224772871192612) (lf 3440955))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 15503909063) (lf 111225344864161882050265136)) (node (node (lf 1812127763) (lf 105564659515436) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 134155184259268) (lf 17114816731)) (node (node (lf 102814874558611) (lf 16912449603) (lf 102814874558611) (lf 102814874558611)) (lf 105565532897432) (lf 53332690034775) (lf 3244303)) (node (lf 123705863938201) (lf 69823216705567) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 85772107743256) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 1695949) (lf 2007219)) (node (node (lf 10537345173) (lf 14362001460) (lf 10537345173) (lf 10537345173)) (lf 97318390276241) (lf 1108007568553951382) (lf 9445872513900345131196)) (node (node (lf 88521223397517) (lf 138552827412566) (lf 88521223397517) (lf 88521223397517)) (lf 9224227824150619963546) (lf 53332690018337) (lf 3490077)) (node (lf 12013838499) (lf 140200551833759) (lf 7449960491) (lf 3514795))) (node (node (node (lf 918828891648401540) (lf 92369446043676) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577771) (lf 15906513101) (lf 974935)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 14832853147) (lf 9445881521099734106334)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 1153045214564843680) (lf 3440941)) (node (lf 88255274378863047984037892) (lf 141300197744825) (lf 68727060930605) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 548869) (lf 548869)) (lf 94569275629700) (lf 141300197728441) (lf 110016824881924623630630988)) (node (node (lf 647185) (lf 105563585773596) (lf 647185) (lf 647185)) (lf 130304812916909) (lf 8707854109071898083468) (lf 7986798679)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 1387137825643986964) (lf 1810525) (lf 9408965512754617893054)) (node (lf 12819095707) (lf 68723570810925) (lf 106993846205060452603936802) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 1728707) (lf 131407411994799)) (node (node (lf 9731940489) (lf 13892911144) (lf 9731940489) (lf 9731940489)) (lf 11879702699) (lf 15101206673) (lf 8523849851)) (node (node (lf 828746454143238280) (lf 1695811) (lf 828746454143238280) (lf 828746454143238280)) (lf 7010591510958326464662) (lf 16980386013) (lf 3326211)) (node (lf 53330676293657) (lf 35738356244511) (lf 108203214782563847118798918) (lf 3440961))) (node (node (node (lf 581639) (lf 1695879) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 15638077637) (lf 974947)) (node (node (lf 1220629) (lf 11543543852) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 134155184144532) (lf 1711436586065690716)) (node (node (lf 837756402579759250) (lf 819279) (lf 837756402579759250) (lf 837756402579759250)) (lf 67623924883483) (lf 140202833862875) (lf 3211543)) (node (lf 123705863905425) (lf 106115691372719) (lf 7584161895) (lf 3539277))) (node (node (node (lf 10268844169) (lf 102264782405656) (lf 10268844169) (lf 10268844169)) (lf 1053937981860438178) (lf 1794243) (lf 2056419)) (node (node (lf 30238650343447) (lf 16912449588) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 5973401625) (lf 2089087)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026797) (lf 12986944727638820388896) (lf 3260711)) (node (lf 1351717) (lf 1581121) (lf 16846282987) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 7121298999747529801888) (lf 138554371817676)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 778319) (lf 17114783959)) (node (node (lf 48930482233353) (lf 12483166266) (lf 48930482233353) (lf 48930482233353)) (lf 30239992635415) (lf 53332555702301) (lf 141304224555201)) (node (lf 14966841503) (lf 139101174472891) (lf 1053968771877191842) (lf 3522869))) (node (node (node (lf 11074084997) (lf 11275395112) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 1679557) (lf 1144045712696787118)) (node (node (lf 14026940553) (lf 126455112319016) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 1794259) (lf 8523833451)) (node (node (lf 32437539397651) (lf 15033983072) (lf 32437539397651) (lf 32437539397651)) (lf 9076653869361651826838) (lf 139103322218653) (lf 3482023)) (node (lf 106113677910173) (lf 69823350956087) (lf 127008828350631) (lf 3547567))) (node (node (node (lf 1630343) (lf 1106020) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 127556637982856) (lf 1007667)) (node (node (lf 29138736029701) (lf 139649520484396) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446929) (lf 52232775721031) (lf 1711436585126035516)) (node (node (lf 51129505521691) (lf 1695856) (lf 51129505521691) (lf 51129505521691)) (lf 105015911276699) (lf 8265145767599913156766) (lf 3195163)) (node (lf 8265006124671624773776) (lf 140200686117023) (lf 62129454227497) (lf 3490135))) (node (node (node (lf 86321394720901) (lf 117657945423896) (lf 86321394720901) (lf 86321394720901)) (lf 90671650296583557193433100) (lf 7315497029) (lf 1859763)) (node (node (lf 84023517438318590189256710) (lf 13087719478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187603) (lf 6241869851) (lf 14093884496544365527102)) (node (node (lf 8117414155484147122316) (lf 16912449636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504349) (lf 141302345490593) (lf 3457321)) (node (lf 29140078370853) (lf 11806208975238779502624) (lf 1941613) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 9445602264933327044768) (lf 138554371571884)) (node (node (lf 927837191354318982) (lf 138548935098396) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 1827023) (lf 16577650871)) (node (node (lf 84122774184073) (lf 13893107776) (lf 84122774184073) (lf 84122774184073)) (lf 11437512784544503578662) (lf 12839366271999406604316) (lf 3162371)) (node (lf 35736342749209) (lf 106115557073053) (lf 13134568226422340206628) (lf 3522871))) (node (node (node (lf 13221601413) (lf 12214919222) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 1630279) (lf 62129722695729)) (node (node (lf 7674638256168252833928) (lf 11543150636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 14698569875) (lf 16980599003)) (node (node (lf 10404369013426501148690) (lf 15436636262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107875993) (lf 139103053652125) (lf 3326221)) (node (lf 123708011454623) (lf 34638576148511) (lf 8781695141208057757862) (lf 3260743))) (node (node (node (lf 22541666164741) (lf 16912449543) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 876621) (lf 2056437)) (node (node (lf 10268876947) (lf 1597492) (lf 10268876947) (lf 10268876947)) (lf 106114751783085) (lf 103367511432038939215052822) (lf 139104664527037)) (node (node (lf 85835946946058649289785356) (lf 14362116182) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7010609527555859234970) (lf 53332690051161) (lf 3391773)) (node (lf 2886000675) (lf 140200551866543) (lf 1925227) (lf 3318163))) (node (node (node (lf 112710479093893) (lf 10201464856) (lf 112710479093893) (lf 112710479093893)) (lf 90673421238059478307602444) (lf 100344827939109294114897932) (lf 2023543)) (node (node (lf 100615985504407) (lf 12214632502) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 14967087323) (lf 140204578824415)) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 1013431976714698912) (lf 3326251)) (node (lf 29140078338053) (lf 106115691421873) (lf 68727060930661) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 581699) (lf 69826572574823)) (node (node (lf 3288473609) (lf 100066832859176) (lf 3288473609) (lf 3288473609)) (lf 3154468903) (lf 62128917192721) (lf 966744)) (node (node (lf 101715631349909) (lf 126456722931776) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091735) (lf 16980353243) (lf 3227907)) (node (lf 35736342732817) (lf 864795044787617948) (lf 13134568226422339960868) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 1105987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 8486466157489704943750) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 120960373522580) (lf 17114816699)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 101717040758936) (lf 69825498701911) (lf 3293455)) (node (lf 106113677893777) (lf 106115691405495) (lf 1908841) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 92369177608216) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 1679555) (lf 2056439)) (node (node (lf 10268876933) (lf 15033172020) (lf 10268876933) (lf 10268876933)) (lf 106114751766673) (lf 1108003719927611542) (lf 9445872513900345000124)) (node (node (lf 121506840682651) (lf 139652339056726) (lf 121506840682651) (lf 121506840682651)) (lf 9224218816401005428890) (lf 53332555800657) (lf 3178785)) (node (lf 11476983971) (lf 7084410014100092207262) (lf 16040960235) (lf 3539297))) (node (node (node (lf 918828892453732493) (lf 94568469331996) (lf 918828892453732493) (lf 918828892453732493)) (lf 103915460059301) (lf 14832738501) (lf 974903)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 837769598262853778) (lf 14967070931) (lf 9445881521099734106302)) (node (lf 10805829783) (lf 35738221912093) (lf 1153045214430625952) (lf 3457325)) (node (lf 95119098552483) (lf 141300197744817) (lf 62129722466349) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2194559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1372501c023004a027404f8083010a014c02a89ff06220c3c1f488e084db014c02a8083010a27fc189826d1403181c439463d89c61a7a303c7f310ed09c62df85d50b36160c43a426d80a200840138023004a0264029805501ca0824041808513fe0c4c00f809f061e09b4138863d0c0e0ce440449b184921fcc38c47d18962035c062865d05fa130448085070fa1202649087f38b9a1a723ddc43d0b71181e502824b049a1eec48a883b0c0e22f23e8c36f02b11eee16d82d910622304287463d8042009c011802500a601541048083010a27fc04f830f04da09c431e477b8e8e20443a742718ca609c23abc8170ef5194e1c2830104de194c3c4427191c223942fc85cd0b3e1f2c1384653901a1df22c2c2d90a1f025c0d9812884db09b4329875700aa014c042850f010627fc18780250046009c00280010b0a22723abc08500aa09b4329808300a627fc187875700a6021402a850f004a008c0138005000216144314757810a015413686530a1e020c02989ff061e0c44072809f013a009401180270eae0fa447285cd0b360fc43b9c9b10fc91d5e04280550a1e08240128023004e014400f8005000216642c2c3070f161cbc3f485848e33232c16d89208b330d1c45b88d505b609140ff88d7106a16622c2c59b0b3a176c12b87710e3a1d8c2e182128a1f001400085830b0a084c12b850f0ec5194e02a88ad00a621cc0118025013a027c041808500a601544ff8311061e23841f4826d041218f60728051003e13ca1f4c37b07d20c0430dc7830f4913ce279891d118e213c49983390c0f07fc2ccc01d0a2b035c09343e986f60fa2287c8110ee113ce48e88c706720b6c122445593621d5a1a3c33911a909b6041808500a601544ff830f06260c440728005000211541a3838506e609b422c871d0ec6084c47085830142027c0428083004a009c002800311ca17042cc87e30fca1cd439588090ffe18f430d82590ee61c8c3a9813709e613d43294459810a00143b8845914050d1e0728083010a014c02a89ff06220c3c0008003068e03bc22a8313013e027404380250046008400380050a1e0fa43d2872b0eae1dec3c3815904ee0c0427785db1406116c38e87bb0ec61c6410987d10fe6262c28a85fd11c9145630385150d47138c2d1c5c70d45143e0728083010a014c02a89ff06220c3c00084550626027c04e8087004a008c013802100a2001c002850f060228043c4878b0f761ef4396872f0e321c743ac877d0fd21fcc3b1815904ee084c2ed85a31417160c2e1859a8b47039443985a31413171c34e45a38c0e14442d188b0940b16fc34e45a38b460ce4490450f81ca020c042805300aa27fc188830f0002115404f809d004a008c0138021000a143c2778a030e3a1d8c10988e1140a2392503c4b1018928162c185f90b8209dc2cc87cb8efa1de640687e68ecf240c41c801c8bff1c2448d44cd899a04a22d1c4570251143e0ac875b0e5e1dfc13b88e10bf2239222bc91d0392258222ac09f013a0154029808501060094011802100a20014001845508ae143c1b9813704b21d4c3fc87728a1f17fc39587a507d2143c18087890e5a1d643be85a28bff1d5c3bd85a382b211c413b450f8b4609dc3bf872f0eb60564287886311aa227446f833909570724094434781060214029805513fe0c3c04f809d010e00940118021000e001400180010e8e1d2c38e87230e9e1dc43de87cb0ece084c5008459026e280c1a38373013e02740128023004212ac0ac875b0e5e1dfc13b85a38bfe2392266c8a3039222aa255c083010a014c02a89ff061e0c4c04f80250042001c001847104ee1de439a88090b4612ac266869e8b47194c2d1869c88b31164098825894071ef43a780870106001c001813704aa116a500c38506021e2439687590efa056413b847109de176c22d49ff800a000c00080ed04221d2c3fc87669043208437549fd93461daa4fdc58d0ce527e60c4814893ef0ee437649f58112116c39d88110f7927ce194832d0316040a4f8c529098127be36e86df0c16265a4f6c5350dbd27ae35986dc93d3149c26049e7935a0fca3edc7dd0fb5279625684de93a320543ff47fd93c61ff23f7c9d110411e5e40687ee8e671ccc3cb49e3904620824f0c185018604024efc53f0ac527760ce83f293b714ec37441dd83ba276617c801c93af12b426e49d58a6a1b8a4e9c8270f2b20343ca49d190461e8a4e7c52d0a3a11b23c7c7330f1d273625684d88e9b1e1c40b874c9397208c40949c981ae12c426049c783ce093a4e2c1c7012d1d0640486528e5302243948740938707bc18149c1870e26fe0fc8302937b050400e49bb83be08aa4dcc1b70396025a4dbc98f103126d61758304936726b41f649b1902e1e924d7c6cb135b1e9440ac817102926ae33d869c935319ec4c549a790461fb24d2c7a31347208c3c849a18012022438d88110e751c7e00487210e3d267e2cb899d8f16266e40287e893330ba418247ad8e661eb24cbc51f0a6211b24cac3cb07aa0e7a4c9c00908b61c7c40587be9323149c36d498f8e5a1e224c6c6ad0d91262e2e1869c8f07205c3c342d381120b4c310c739101e1e0a234c4690039083e10786210b51262627184e910dd261e47984e311e926164c1896b0b8e25b24c1c5cd0b8625ca4c0c8f70b9a23ea4bfc2c907d5) (q (ReplayFast.packedGroup 6 0x237c33f8053010600940138a210e561f9434f84e311ba12b44708a451416238a510c67f000600043d283f10d3e0e942718a210265286633f869e8fa311543c3872b0f4a001c09680e5013e027402980990106009401180510006000439a83f106c60de41be8365074604cc3a7871d0e8e03b4077867f13760ebc34f85bf09c628c44f787d101ba048c0d681bd12ce212c4b488c51212025c359825b06b91f464478897113221fc38487d0935703940288127143216fc2ea8a5b1356238a52dc007004a009c22a878b0e5e1fa406e88931416224250cc0e500a204a409380070142027c04c8025004e007c51889ef143220d444080d5035a007404b8215116e1e463c888e0943301440728007013e027400f84550f0e1cac3d28a31024e037428a882d112a007444883f10b9a0e8c4dd8a19110529661bc83651175295e1e683cf012d295612681d9049d294e1df832a94a3085c1964a4f8436025a526c37d10f1290e06e812688ab001c0298083004a008c001800106160c1c1b282e908aa04ca51dc37d0e6928461bc837d11991fe61ad87ed85fa1ede17d801c8e970abc04b42218a921382003c00700aa0144072805310be1edc44e874b114616fc41788a70132007c11087e79376227a110c335095604a451c81b3012e088450847b7800e0154458805101320394029885f0f6e228c3f38335113e19fc34e85cd11591f9e45888a7095622b451d85cd026e1a723dbc055000e1d2c44e41378cf619f4457843d1151001e0298007026e218a3bdc48108fe1b6a3b9c21f049504de3a58136800f04dc003874b86f6027c04e802500461cd61858a430f0d134e35986da88ab1dec076426d88aa0fca043c69709b9001e1368053010e020c0128027000e000c00087730b7e175447188e10cf6160c2cd87e30e6a1fb42d5869b09a603bc21c874b0ff21eda3b9c83501ca014400f8773148e1f9a525c6bf06c1291e19b88d1148e2382524c36104fe0d6a523c67f1419291621e869309bd1f9e4708a3503fe1f9c1254773826e027c04e8025004e22dc1bf88e10ee62392521c72b0f4a0fca517c6a70c061b223b9c5cd0bf20fcc3b9859e936317344dd47e7946a085c10c88d111c619fc4c542058d5a1b2a09bc26d01ca014c0128023004e007c102886b105621a443181370b7e175443b887510e619ec2c18a0b0fc61fa439a872f0fda1e2c2d484650c3e219443d833307961a44197832b042e27623e8c6b307d104de029820510d204dc188c333045721940eec67f140104de029820510d20c4416d801f00a2009c011802501320394096886310da20ac435824d049e076443984f3012e08ac432821f079204dc1b1836f10ce077419586078cbe0d6a115c67f0c0d04de029882b013a020c0128023004e0084001800110ea08ac505830d0fce1fa4076872d0e5e1d1c3ac878b0e3a0564184874f09de0bac09b44f3941e08744328a2f10e90c46029820510c60c44430445d900a206a102c26d01ca0094011802700a2007c102845d147e0cdc1a388ed08ca1e2c39787e909e617544d844f3803e014401080270046009404e80e5025a081422e826d147e0cdc476867f068e11943c5872f0fd21e2439687591076245413487d1003a07fc27982191363247c505891c89e726c4279421583fe0b5410a8248947f20ec48a88d5147e16fc2ea8921123e24742c1867b14161f8c3f487350e5e1fb43c585a90c3e249423288ed0d22145400e8a41842e0bdc1964a3f907609a451a81ff0496093c10b82190e3223b448f867f141128f610a824494771144227842f095126ee33f869c88cb0ba4183445d840a0534072809900a2007c51b85d500f621542c28850851f0f2c34886fe80f7175451e833909560b6c51d823b00f6085c51c407b937628941cc81290366025c22e846500f6183c1474a3b867228ea51ec3390956024c51e8215147128f619c8093147712ac16d824503fe28e628a892b003928de19c82db049e09340ff804d146b1454519c01d1463108c212844e945f0ba4516c5830b8628ae1838a29933a166a513c67f14470ba418b4599867209a446b88db106a166428a8129003a06cc5114a2585160a34242807a9447085404b4a218ef603ba50fc3c3012d287610d8a1194220f1c50dc665065d286610b82f7064d285e1548a158302025a495c423084a117c49584a90899284e28a8129003a06cc10b82f7012e28461e38326868b17e42e683448f2323942fc85cd0f21283e16c821b0499280e397878a93df124c24a845088b320143bf420581ca0264028801f08b208142ea88cb1192161633d8a08840b20c446088bd0672161410247cb85b2025a22cc0e50142027c04c8025004e014400f8311068e23544708459040a16fc47285f90f23190c2cf877d8ffe1d4e40b87e488b320d446d8584862309b404f809d00a6021c041802500460084003800300020e1418587850f121cd439687910eb21df40ac827704de13bc23885db08b611643e0871d0e461d1c3a980ed01de04dc3458310840b093c12681d904090d1613b87cb0b3d0c461788345062d09b61368310862712bc260431180aa014c041808513fe0c4c18843e98cea27ba188c8ad0d3a0c3e2e688b084db09b40118025013a027c041808500a601544ff8311061e0fa41898a03141b1fcc4724a058d1e) (ReplayFast.packedGroup 6 0x1ae41ac835b027a04ec00e8261012d1f4638589ea868b2184439834510ed1e1e4de8096842b014c0008007013e027404c802500460084028801f042a218a3a8c5f704e21df432144658f7a116a10ac86d105621ac531885d0e6a0d8c1be836506f221e443388610fda1ae4232813b042a025c2df825b13762194395c3d106b11196435882b0fda21b41af835b0ea2096c3d280970e560f4c3c3846510c9085609d813d012e085400e43e98e621d720b0c691065500060728051000205841f488d50f6f06ec3ec479187ae0f6404b43e9829a039404c80250046009c028801f14860cdc19c83e911d91dfe2a4868f0e011c7648e85cd1241115617b89d882c3000400f80510046009404c809d013e03940b0845511be0374093833711a219fc34f84e311ba12b452288e11316238a320c3950d7204a4093815b0e95115602880e508aa00020d6c7150dbd058652183370e6a058441b8847009e26ec2df8451089e11e422a84a882c30de41be836314860cdc320816113de23c42df89ba82c306b404b81610aaa24ac38e88fd11721ae43db88ff0cf21dc647b87498fe623ea0d6c13b035a048c06a874911fa23bc45c86b90fda00743adc25d06bd1d2623289bb0f0e16fc3958a310f4a1fb41f883a3075e04cc1ad4161812e1c7447e88ef11ea22e435c87ed037a0b5412d835f024604f40b08a5b00391c7623289bb0f0e16fc3958a310f4a1fb41f883a3075e04cc1ac835b04c204f400e464186ca0df45218337122223ac33f845512121a7c27189070b33037429a86750a1f12b42604455837a1f62099c6b90d7e25f2076c6490d3d000600380e5013e027404c802500460084028801f02660004076888087d31d2423240ed81ca02640128023004e014400f88870672222c41681290e9206cc2328097143a220a000c01f00a2008401180250132027404f80e5000e04cc0008339066e23b433f807b90122472000c01f00a2008401180250132027404f80e5000e04cc000807a810b1fb4094812703661d2c04b80c107820074130835880f7007c02880270132028407288d50b3222dc04f80250f21000600f80510042009c01180250132027404f80a101ca001c099800110820134423883b000620e403d836307120e1442c88310d720b6c12685bf0baa213c42a885114160fa43f2870b0e56216c3ff861f0c8101ee0018839009a055c3ac872d0f121194184883705ce0efc193400385d60dbc1804001803e01440108023004a026404e809f01ca001c099800106c60dbc1c483850006230403d812881070f0450f407b80f622fc45e88cd0fda12ac0d986b9012e0f041ac8261147101ee03d8a21122901ee09387ed147a289435c89230366025c12d83c106ad000e48289011176143c480807b042a28d2000c01f00a200840138023004a026404e809f01ca001c099805500a602140418005000600040ab87590eb61cb439787890efe119418480ed13fe0b9c17587470e3a1dc45238455025223043e88915117e288603d8a309183230448b807b13dd1f463e8865f144228da51fc53f0dd928de45c8a531179288651f807b146d1f4653387d1117205f451047d18e9629ac3e8809703660f4c53488bc94d723b445c83f914d309bc128836094cf28f41c58a3e948f24144758901143a143a099c133066e291c444882d1116220444184650f0e1cac3d2873506c60df41b28379112e221443f86b90fda29a404b8a6706b20d6c12e89bc94d3096c1ac8a6787460fc2523c13314c6291a099c1331102222c41688890e6a0d8c1be836506f2225c442887f0d7228f63f68129024e1d2c512c17d0182025c00e82d503fe28f23a5c35b06be06043a5413394c620d409988d706d2234c3f6836911a60e0c47386b906fe22dc1b1812911b6235c28a801d03fe09741af8a2502fa299616a809694c70dec136c15704da0c2a530c3950dbd297e32a86de94bb0f5419547b784b60f5c1ae8359027a1eda52dc1ff0515288604b87d184360f44193430182ae0c04136c98f0eb104ce1368156800f0154099889d00aa014c099885f000e21f43e888a30376039402887d981ba048a3e8c13300aa014c3e8885e88ab09bc13b85db04b10d1e33684c08267014c1a3886308aa21a418881328e9f128c2bf47218d6a1adc23644f58a6a0e6c36f4133868e014c43187210f0e1cac3ec80070142027404184f5026621c227ac003000213d409a874f0e3a1d1c07680ef0ff319fc31e44f589e213bc2b24133868e014c43187210f121cb440c845510d2001c42e812d0132020c00f800300021fe443c81dd01da1d1c38e874f026a04cc27a84ef06e21b2a509c8771357173443947f98a52070c33a839b0e1e1b9420c816d090a0b6c03e445580a604b404f809d004a008c00f84550f0e1cac3d28751905621ac39a83f106c60df41b283a310f2219c35c87f8868f001c072805113561d4446a8881068e06ec0944751800e039404c8025004e014400f87210e931e2c39787e90e920cdc19c888711da19fc06e869f024606f448e891b1416138c48f8919095a29123a4ca43111220b44458887142614540948883003a06cc4dd80970b7e0b6452a4721800e014c04180250046000c0008465060e03b4175874902661c843a849ab813a027c4d583370fa22344003888101ca014406e8123037a))) (q (ReplayFast.packedGroup 6 0x17944c086fe83c3078433949818cca0d62460c9810d491d7e46081228e73022439c880f0ebd0f96047808d07c92ae631286fe89c3125c249857c8957012c02484aa89b7136c33184e0956f1a9c36544558d26115255ac67f10712a4e2e986a486bb2a4c455435786ba19ac1ab49d98cf22762559c1f5118d2ac627d84fd06b52abe33e867f11e52ab60398166939f0e2c1e284149207240c4e78884955717443504aa9887a1362553c3070ede08da527c32b065203dc5274aa584360ca204fc6a7013d13e627c84f709b1233633c88cc954701ac094444b88fe11ec22549db8c32276a1e3c3c9078e025a550c1f903de22b2110c68f04412a7e33f88f8953b20e449047cb85c21f2a2f3c6910e061c0424c866b0bce0ca410f862c95370f6c1ee80968e0b019405b47038e0a197c3814a9985ea0e341ad4a978c0617f44b64a95843a18a42da4a9392ca20e62e9869c8f1320e404b40ed81da1a7c1828645013f1e2404f86ca9523039429d84dc951f17a41334a8d83fe09741454a8b84ba0792544c0690499194e32a86590ca52a1e35386ec950b01cc0dc81708f63202c3d84a83843e2a06035824c94ff19f431e4a7d8d1a162c3394a1d8666287253dc4df09c212cc2a84a798d5a29de28886ca94eb0df449247c58f8a116a088c3050e9a04424e2c9a507d908362c185c5041a27142cb4a7385d60d941824a7185d20c6a537c663097929b629a84c094d70dbc1824a698a3e1412533c529097d2856196832b05662852531c6c1040d08161b8820494b70dac4c644c78ce2130a25fc4bf0cb6131a523c65f0651290e22e8596947b01ac2274a0385d21d723f6c36b0fd926d61b889b48edf280c3b74a3b93a2190a51cc0e90d160c62310c2df05ae025a168c2d10c4202223f4c6c708bb11743f44a358bee1b22518c5cd13dd1cee39d8088945b13a43524a258b06169a510c99d0611052e0c4814a943f03d406249ff843e0ca24f7c67d0d4127ae07e832c93b319fc47f47bf8f7e116a4e5c19d07d927163a9876c937b03ec26f48c1818623024cbc97b12e224ae2e686a4919b19ec4bb47219452098208dc11b04891336359894112a61c8435a86690cae13323e9c21706511f061b383ea8e471f4c22d87230f8123060c2814a91430e4c12f8292901b06d44e24809859217f43f6c6ad074a1b243f2c9ad07d51f662cb87cd8c961b22106c5c5041a08da3dbc9a507d51e1e41187cc840f0bd41df835a8407080c00782068ebb0e1c1814759818213f40a44751838a0b8419c84168e8b173434d47318162025a069c00901a61c5c40787448e5f19e434f472d8a8a1cae25984d88de303dc04b46ef875e0faa372c9cb0f311b864db81568603225418085cd1121194e10f85b88c83037c261406180c210cc22744cd932e13ca180c4cd0602223a266c4cd0d3913ce21784bc899b0d1444c86770cf619f4449888d07a715241e94455887a13821e9c43d13990d1633c869c862302c4155809686030c0435284e910b90c0634e86770cf619f433f8893111a220c256826d81f610f426f426185d60d94181422b8b06165a10ac5d5087d055e35386c8827326dc364409f901a206204ec5df0c5e0adc158835880ab10f4522866d0b71014e37886450ddd01463588348804f192432786ec804b197432b807303b9008e2cd8021933a0c0a00fc2b505560932003c68507720c62001c6e10cae1b92000c05500a6000442f800701ca027c04e802500460084028889d000622cc00f802710fa28ec09c402794c60e244518301066a0ba444f401f803e290c43e401f94c60e2426681570a221d643ae872d0e621e2440e83090c9e1b2a001c00100aa2274029885f000e039404f809d01320094011802100a2007c013800310fa1edc44e882f114e2294451833b08aa1cd41b283791142226c35c836303bb021404b80a182760f4c1ad4003905e229c4528a630006228c45083350fda020c35c838f113e0d641ad82e904a2194c279889a804f009c43e80a102731edc45140a1905e229c452873506ca22843f68640810b096c3954027905e229c4528a630006228c45086b9071e0212000c027004a014c04f80a10002007c130887903ba20ac435822b027107762df88770ea221ca09cc0530002007c0288021004e008c0128099013a027c0728007042a21a4130887902720ccc43280530002077209cc86304da2174188838702722182188c863068a09b6431838904d909c630f863884c3014c00080210046009404e821510d2001c4318261071e0e6c433800310b909860298001003e01440138023004a0264072821510c621a4436882b10d609c4397885d04c2219c17583110baa21d45168872862321ac415886d0e5e2174130886706da218443b88730b9a0c4409c845513762192130c7ed04c11cbe436882b10d60dbc1c2886710c21fb404186b906b20d6c279c25b04ba1e1a138c0530002007c01080270046009404c809d042a218c434886d105621ac003826d10ba13cc43982710fd21cbc3c5830905ce0bac130886689e70004029801f105621ac279822b88aa08aa279c00100a60854434831100a6000443180250046007c0288021004e026404e809f01ca0854434800704da0d1642e8345027321b4415886b05b62954126801d10e612c406c84f3018a04e404b42618106) (q (ReplayFast.packedGroup 6 0x20b25a9c53b0dd92d462748a9296171adc35a886d00222c2a5a7c5d10d492d363068b4b929e006c008801900392d262e8896c968f1ad435b8b10968b19fc4684b0b90da1ad435b8b0a96870bac1b2834a9683068c1f647c187521f0259fc70b0e1e25a22ffc5ff12492cf64bd870912c92cee21384290ce52ce63878964966f2484385897a966b23a438588d496530d945944b3387521bb23f7c7ef07d92cc639e878a965f187c34086e8965b186c1814b0f922e2c3a594ca7307522ca2595c61b07d52c160088b04956707bc5594b298c360fb207fc0ff09bd2c9e1d883b30e492c962c185c50b2d2c4646d8b10964707c42cb4b218bbe18b258fc0bf02052c760d3819d111d2c6e478801b002200644084b198b2e1df63be863a81ff03fc2a884d8962f1ac43cd4b15855618b2589c6b107520fac3f7879a947f1a0c51f479b8d02187c375441f8e4a1e6c20f4b0780222c1a588c01b003200444024b0f80360064008880a9613274c3754775920a1dd23fdc7a50f06270a2a1c0890ff6150a3bacb0f1611127624e89f484af136c26e804f096612d400d8426801300243ba8256961f1b7c00186b50d6e18340084b0d8cda13623e0c2c30f812c2e00d8019102d2c2636f80030d6a1adc3068b07803600643b34b05803600643eb4643858a190a581c08d05c52c06342831695ff1a3431285b295fb25842e888aa95f70614061810495f3195c33484c095ef0b042f889f495eb082418d80e5047b048c11e812495e718942c485ec868f19641a34ac985ba0b545644229877e0e2c19a8af1081e0b5c31080f704512bc616d8339081d2bbe01e860f052908a617a83270656197c34a835904ba08a2576c25d0fee006a55ec2fd157a00624a0c94112892bae25882fd097e12f4060865706b52ba640b84e710052b9e47a84e910c92b9643d84e912d12a6641e84e9102d2a564c4895509ce21c2525c2e910d60c1450fc7830f25283e3618504940f25a4271895e9283138c4a1493f85ea0f54525493b85fa0bec233493781ae287a499c13f0d862a52176c2ed05de1c7a497c48309021312496c2f507aa24a635f835880bb017405b491587160b5c16f88ee8c0f1994303414185fa281a078c2fd096203c40a080c491df020c04b813b06ad235e36786c90a16144c35487be908f13f43618847117f0bec1af48a58cae19a426148898cba19c4262486b85d20c62423c6c308ce051417e835e8b6f16dc33085ba828b05142334841884613120eec39103b9007642a801c907b212c435482d90b220f240bc82b102d204641b8810901720ec4054805906a2012401c84910051f7642887dc8faf20b43eb47d5909e1f523e7c85b0f9d1f1e41787c68f8720c43e147b98d6e283a10ac495042911b6423846c8f4321143dc443f80821e82212c04f0849106e41f841a8877125421f441f891a107a21cc48d0871107e20f843a8873107c21c446d908211b200dc01b08d90046008846c80330064236401d92760072435c92f003920f649f801c902f21ac00e481191de0072405c9150039201646b801c900724b400e47dd926e00723ebc88900391f56499801c8f9f250400e47c7914a00723e1c8bf00391ee6494801c8f4320f400e446788ce0072212c4250039106e20d801c884f109c00e445f88be0072211c423003910a6214801c8eef1e843bb47558f421d5239bc7a10e6d116e3eb845a81131f5c04440098fae00223dac7d70fa91ebe3eb87b88ecb202c3b2479b90161ed2232c81108c91c6e408871a8f031ebc3c04743902e1e6a052c7dd01491cfe3ee87ce8e7b201440144778f8e11da22dc7c308b502963a180a481131cfc04447258e7a0222004c7250011293e19b8a4e83bb0bd40ee47bd89221ef2012c3910049027624c809c90130e0440446a38d0e1a8a4f7c4e313dd01563498054841f1a241074a95877e2a62534c68d1529240e4828902941f12bc53448a18c162282115c5c3045508562128214810b0bd4042400785e2001a311c333141d084602282108427011410945438922188a216c48f0a85107620e842c8877011c21d4439808e10e2250c48b094103be02180ee95b30f5456c431189320c42254c4930951040e0258102820b012c082410180960402114c04d045118b624c862c844f01341134551892e1542315c4990c5518be24c862e8b1f10a42c74553892e154a2a7c4970a9d10fe212843e951f0ac4547475982c61d624f0c04b13c1273e38689ce95c7129c04b4ae18c3e160c2d44adf8e1a2b762a4857895b71a4c21e85b2947b10f451e4ad98d221afc3834823952625ea410c21d05711c6e38d80088c63208c318882095af01741224a178ba2174c4b6480f8ba226ea3cfc7af0f3d1f862e8869c8f33243c3f9890a8ec31e143a0c8230f311c5e0588a1683fb00240fe8717101e1d82393c8230e81161e00485870e4e1e843f04ad584ba0d623fbc6c106b11ef622d86230f7a20443fb4a3785ea22f419a830d0d2e03ec51b4ad38d2e03fc1954ad18cd61c0227dc4fb09ee1c02567c04b009a216c34883308bcf179c380821b159b19ac1944acb81f6136a564c789012e0bd4025804d064d1e264828788958f174c1a24ac5868a2492561c06b02552b0617a839115792afe17a8abd8d82097c1ac4abb90be07d443945a38cf6168a4c0c6c10bbe) (ReplayFast.packedGroup 6 0x7a60f981e90e3d1ce619a832a83571ce40d54a8b85f6162c0ff8a8a98070e441ad47eb8e661faa5b7c68516dd2fce09f816e97df1b042f2836097270ce4032812095df10d45774b4d8cb22fba136c69704d927a625689e88c2f16345a645b7892a12642db46118c22118c30b49db859e2e4a39fc69313b5135634384d48c9b1cfc3264aef806e2bba24ec48b09392b8e2708ae28f770ccc3dd4bef8cda2fba477c33311dd03fe34b80fe95db0bec5764a1597ba285253cc37714f129ae1758a6a96cb0b745f949e98cea27a240dc69110352d3617d8b64926f12d449b4b3f967e232a4f5c69713d52cfe3058b4c8bff2cfc2ff4af38d762bca57fc58915fd2c1e4828b0681e3035c0784bbd8d822ef210ac04f042910ee027843a84f3254c00882789803096c1ac476f8ede0c0a5ffc25f06bd2ff630586dc938b27145114bfb936e1b3a5fcc08d00ca2fde082812884ff1464292801a84f3254c00d80190f9d057e1ce860b000500be038800d007a00bc13f827905020d6c05b848702be05225e6c2e117992b5e1708ad697eb0efc17a832897e7080456b4a638d2e2f2a3ddc5d50d2a087c21e87bb0b720b8416c8bf28f77087c2ea87bb0cde198410f85d514c52fce3378ad293e72f744f94ad3878e2b4c04b43d185ea086c1e8832897e3162c2144bef897a130401d80bf08512fb61cd853700052fae0fc85f90f2d2fa6208841305b206ba5f3c58b043216d25f2c391027a05ba5f1c32d03160ca25f0c41908220f340d74b1f831a2c7a510c5f903f228843cb4bdf85f2040a5eec04b009a0cb240dc21b07b60ca23f8c5f710361fc2123c247005e09325edc201049d1f4e17b87d297a707ac38f4bcf8bfa055a5e5c0c31795298e5e78329049a01a41e348ef85ea0efc1c6832b0652086c10b8bd305b60b8404b88ef030a298c13349db887a2b6c4ed84d893a317dc4e84bd9951e1c1a5ebc381145d2f5648c82c9118511762fb845d0fe12f4e1c681af081d2f4621e844e979f0124026824c8fe317dc3cbc5830b82165a39fc499092e1bf2326c09714ae105c0c1870089ab14fc30f8bcf0fe21e5c39f88270c9a13525e7c5830b8216a25e6c069049d2f2e0c281029793151c35e8700978f0bdc111832c978b0494016812897870bdc2124bc187120dec4914bbf8d4e29da4f5c2f913d52c163c188150606193c366488b91162c1250dc37d059a0faa193ca1b064d1cc60be87308b771a4c2ea843d0b752ef635c86c316a90ace15782b303c92eee1b9834a85ff006c17f44b7896e030428246a98032004407142ff8032004423682ff167517ce35485f30d910cbe19c82e105b20f1c04b80f7065d2ee6079851481db14441c480cd09d203b25d5c4e90d3d2e663468baa8a17142c5cc42258d2a08925d5c629079a1bfa3b9c3370ee52e9e5d58ba6976f139c34f459b866e03dc094417f825605fc093446f8b36165c237841c974f1a7433d8ba6976b1d9439249918cea26425d9c5490d1e13625d8c0cb06092ebe0f6871e975b07d42cf41af837e06ba5d4c9050a462ea25d5c5cd121d06be0d78096975314dc5834ad187961a44209841115a20c425d3cba71219088621e80fb04412e9e34e8679122619fc475867d120e1a9433b84ad174e24242a48aa8974f13a44338ba5887a2d9a5d1c67b0b961a725d0c2e906052e7e35485f50d91117622e815695ef0b3c2fd8af6820306340804b098a92136426d8669096a04040c58700845f0ba43d6878f0e6608bc1f545b38d0a16e42d982090c322c245114b9d81ba12fa5cdc66309852e6635586ca845f0c5c11783028ab31a9c3c98795102a209c3658559150d2d6e1f583f316b60eac0d489f4972f0c2c18180cf05d92b460bf818315a128ee51d86ce972b173c0fa823697230ec41d989f48be317c45c84b9385822bdc4fa8b918d521b224dec0fb137a136c33886f5065528962e086810c3e2892570c5c115c12e3e0ab83af13652e36226842b0b292b46568832a97170e041f54b8985ee1a541118330970f137c26c818d017e040253dc61b0ddd1cf626d84df14f619c40c78ad28c7f04ac05f810487e30fc439e863e970b12b425e4b8381be130c01881268c83147c260449f8866190224ec49f09392c960fa8b249703186c1824b7f8bf218ea5bec6b70a3e1b7a4eec1a707e1193632689dc96f706fc5bcc2e10831287e50f831a96ef19c42604b5b875a06641f647a986d62d6a39ec73d0f512dd615982b50dfd2dc61568b7095ab0bec56a4b7385fa04f41ad4b7183be099a5b7c2e9075e0c625b6c2c90efa1652529c2f514a52dae338865d0a5203742604ae38af215fc2a58ae296d314642a3857894d7033453546f18c9e1baa112c335078e0ca419582250de12d9e34b80fb13c92d9613281e496c70bdc17c8422841b07c416285f904192d8627386a096bf196433684c296bb0e5c20c49d182ae274431d4b5b86fa234a40dc99b10361b224eec6830a7e1ba231cc6c913a218e23aac5f703ea1b244db8302826b0d241a585db026a1d543e240fd81fa12d452247f5859a27721dbc3a707da05d41a540e785e2039c1db42bf857e0ec41f5472386d60dc446a460987721baa22dc60908b61fd230ec61d0dd5145e391851682c30f2c0b04b59834a1c925abc19707d90ede1db831896ab254400d80110032)))) (q (q (ReplayFast.packedGroup 6 0x16da0f6c8db129e156448286ad129217dc364881f0f1e1eb4409874105d6249c4218489074a1fb44cc8ba1076e0d2c16782c1005607b405d89a090db16144a7455990da254c2ac83af11e2254c511894b129e1e6e2e383448ab321b44a986a7129e15643f7879b1296288c4788ad9171d288e1138a23114d156646d886d0ab223c44a9894f15b21a9c4a78227114e304440989e30f36252c511c21f0b6e16fc1a2455983220f9c2ac89450d8a124c24b87130af915664a986850ab2288a56cc5f7129121b64368499092e2b6433f88f09447288c104894f0d3a16fc2e38c3e989f0f2c3834c4d8856167a2fdc5fb1897144c3674a638652298c1934c47866a06ec2074c1998320c2a5c4c953159719e4436cc4b129d089e11388f1129e311c5c4886d1596250c33e8c4b8fe62522565c495092e2b2a623ca93129d25064a0868f188d089e33f8839129d077e0ef82269893278c5434c47892a125c4e68940988b172c4dd4c4381e60cb261fc5b7129530f60f7830a987714bc1ca800296830dec5a04c39961a16f20d4c1a90e5130361008c0c986b125424c86670cbe16f260ec2f1183930ce24a84970d2627325c4c495092e139c5c44c2992862c263478b08972b125c24c8b94982b139c4a0886d09c307242704c1186fa055a5cac3cb0e052e264a1869713992c1633d867f16092c9616389f4960b252c10f88f096030ba41d78b0095db00842cb4ac5982a1e2a55ac6ef135a055a548c37d11b52a2e0fa8021164928be1bc82e913fb2fac0fc802093e70e345bd808317d126be5f183d1012d24561c08b8b135a28ba45fca1711611e5e47085d111391df63be87968fcf186c4cc431d92d607d44714315863a192418a47d98f16263c4cd88190fb11d663d383ea8e9b19e45a441198d2a088c5c4811906511a0e47d85c9942e26ea089c74d0225121e34188dc85272a443764289923a0a162e6834481ff0e4412e8c290b9229943f380ff12de174455a85d1125a0a4a07fc39104ba172453287e7142e03fc1a28a1712f624b461d40ff872209742e48a650fce285c07f834511d224b40ecc9bb11a103fe2e48a650fce285c1a285c914ca0a243f382fb07220974545858b03b207940f380ff052217bc50b83a3050a121c49687590eb726ec47b4759986a26ec476448792e230d4492428592520efc60840ff85f609742e4858b03b207945458a6505121f9c6148391002a003c3ad82bb122a0a1438b82a9117e061c04b80b513fa285c2c581e503ce0e8c07f81710a0e14cc2438af30035121e5628759090e0d144b8475991ca25ec1be86a7135e0faa243c5f7068a2c1447440ff830e005c06e875901fe2bcc00d842f090d03fe1a083e30e261a544f984ad0afe10f407f49fd84ba172453287e718520e444b785d113fa24b455ac34512f927f661485c914ca30cc3f34293937623f211bc53302e1076654583a30b92299414487e70722097410481d904460a2c14982bb0bde08da3b6c67f172a27f4511423795da08dc3b5c96d156a23da11bc5d103ea08dc3b5876d13461d4c2cb86510c8e0c5c61b4aed91c2203c4684a8b85120e4400a800f0eb6097456a8aed06ae195c3348a8b03b230e41494c3392de203c47e4c2b8ba20d12545c2fb07220054007875b04ba0a242e48aed0a662b54334865706ae29943f38c3d07220d5c35f865f122a2a2c0b880dd06820ca44ec8b4990722d2434e4a8d86fa23b2545c15b15f10a2600a800f0eb60e4403c828915d9299610c8a8a8fcf0e4412e88ad116217341a288b5125a1f9a2e4cc2904ba0054007875b072230ac56a8aed06ae1afc03c813b1866299444e88ad115e22d42e488b30b862a322e4c391002a003c3ad8c2b15da01e412e8357027629946198ad50d7e30a414581e7187e1722546c2bb122a228c458837d0c3e2742532c015151a0b745324c33872230ac56a86bf119a30cc620c7e112d530ce2e5839118562b5435f8c32987f09741c8835702760054007875b15da01e456a86690cae188461ec291187312046134c37907223ea615cc2b186d30a633a8c2898570a241c88015151a0b7438b82a9185622fa61bcc3707aa17143f385c5174630e261dc9bb11f530e64dd88f8986f17146194c359436305c3d34c33919a1a72618c6b9185f19d44f64c2d980a21da2e4c89d115a22cc45888b5115e17244514445888a16d421d4b0586fa0fac58287a4947f1a9c51f48bf84ba0054007875b072205b445f853300350ace1748a388513097400a800f0eb60e4417d807900e6006c04187910b1a22fc360818703ba0f8c15982b7051217b2615c187012d30a600a800f0eb60e4435c85350dc61834305801a8b930df422e45c5985217144b585c912d917162e285cf12e530a645688b10b8222ba613c4bd02c6130a612c42f0a6612f2611c43301c2130a610c0cd033a1cd260fc6dd09061b7a60ec3b91601306e28f85311635306606882ec8eb70e4409f86c312761d6a60bc5d30ef2165c323883892530f1449443c187820d5a3bec61f0ef930564cd822a9827263c40c8a2e9823276434e4c0f827e05b2606c0750529098e1e0826306b122fe36088be981714cc2908b1a9813096c1454c078d8604fc1ad47f78bca1fda0dfc1bf00de05c2602c4e90e5d2e5e1be8b968a1b143436741f397c60ca40f282af07c1) (q (ReplayFast.packedGroup 6 0x1aa602b8307111e208c38686771792041c46d877f0d762b7c57c81c312a61aa246dc67d0cf61c3433b8bc9155e25644ab86990fea236c066888d0386231246dc8db1459254e2a4870d169d1a6635d8698911f208c18380570cf225c44478529113203344a9488f8cf217440fa89d90c92223c1df891306e20c0c3c5899b047225ea447c6790cfa257c4668677111e259c21e872c92cf19e413c867912f6236c063842f097d223e33c85d103ea223c4a9c8db12f5223e33c89d90c8e192406380cd097e2264215888f0045242600c801c918b14943a7488f8d8a0dc44cf8ac11225208e18380570cee223c386867b0cfa19fc41188fd12ea25741e585490efe19a455448238cfe1c3435988230a921dfc1e583cf079a20dc4dc8097094e15f2411c6b30cfa255c41181f50ba214ac359870d0c8e192433a84f513221b7c44685ef06c603342cb899d0609229e21e8b08911f0c1c33c8b0512f9208e386867d0cf619dc557895907960a3c5e486250feb004400c801b10051ece29384ad0ce6229c5c244758032004400d883c860f208c18386bf0c9211d4036896115fa24240fa837106061e2c4cd823912c911d641183070d6611d2183c3070f661fd403689648feb19143248b51111e25841c487548f670c1c411867f00ae041c322864900da23d44b08afd0796259411c85f70eaa236c3bc836306e20e1c06388191212231436386a516e603fc28383e915311e3623686898032006c211430790460c1c23ac47512cd0c1e02b86470c9219d427a806d111e258457e80cd03ea0c1c4b2878b13361dbc2cb85ef0d111a66312828e89eb1c2c27a42398c8e25fa09bc53312a5043e33e88a90cee04dc26c4057821e015c591867d1152152433b81371399043e33e867b00ae2c8c33b810f123e0f4c48c410f9646015c549810f0cfa19ec33b823914ee19dc3b283d312d508e633e8b2d0eca255a087c6990cfa19ec08386770f660b343fa8b1d0e1222ac359888d0cea1e344f688c306c607bc11c810f10d9297617a8a5c969f128c2ba48ab8e1222aa549c05716462a4c596c6770cf619f453b47d98fb20c0a53bc95b07a625ca3d9c7b30cfa19ec33b8a77163b25d41e9895c94ef28b4455c675115528b633e895a91571acc2a484ad0a4e27a450289430dbe15e405f816501c51ece38489788f1b19d453b4737817e038a02bc05900ae247448d84e9169d015e02b86450c9201b44b3896106fa1d544b2406d89d201b223ac4e908df2d3c4b743e9886612fa187c37d06ca288c488813302b30bd433941118866038425f406d942e1a9202bc05700b322ac27488ad061e1a9202bc67b00ae258c2748b4f12d5015e33f8b23165a12b433a86470c9219dc21e8a45139a03942a68a17170228b44b081f511e2141c29a8b1d111e03341bd830702221e343c5805900ae0fa44cd846f02b2165c3d984750e6e3084161806c970319d43598677123a23b40fa88f10a622c3c31285890b7a0c843394b2d820e19f454a8a9312b52c8e33c88b5104619e43228649160a25f44a7897b0eaa25c2582c67d12be12b433a852712e207d42e888f0904719e40838ae510452b66025804f09bd28d63228a3495a32b441474ad3809601341934acb899a27b2564c9690a5e2262559c6450c921d5211cc1ef058608e2550c39911711a264b388c507321f42343c6890d0e23ca53bc6b3073a27b244dcaa11566226a080c10109b127ce3228a7683db07b44f949af83da26ba3ddc1ed0f751f2e0f687ca957b07b45f0427f83da09fa07fc1ed01fd1cc60f68730865f07b41974a9b83da2fa2354c1ed0d510bfe0f682fe91df07b44774a9183da2b4a39ec1ed0e7906be0f681ae844b07b4112401183da004200cc1ed003118860f68620951b07b4564425783da095a00dc1ed003508a60f68228878f07b41e3471783da1c5a53ac1ed15351e460f6879094af07b452b4a4f83da293a50ac1ed142900960f68024901b07b440649b983da26e23a5c1ed0e9507760f681dc810707b4041409783da025a515c97506fa247a218c06308622f42511ca8d11f9268635f82fb14f9267e467838712f925fe0fa85f70b2d22f65088923070e22f24a9c0e112a310d425f48979782225c1be8886929f29d44be494b83da2afc55e80111675252601684be8ca7175421e8652928b0e546184943897a00ec260494193361652493c0af016a093248bc0130016038a482c5010ce523c63238649097a23c4260409f813e0c0a478c0c7085628aa46dc6470c9207d42e785f7133e0c1a3b7c6470bf2173c59142398c921dbc11c47f58c9203341bd8b810fe9229e260803b16c5222e38a800290db1924421cb2d07e51d96322864906fa1d5224bc8970a6614845aa44958a6a147c298888a88df191c23744938752124a196c2f50659124e1b283ec83db07b44a8849509261c245c44495929e125424b876512862734619868f12961e6c4a94765929e25142718a311291124e0f689510926125c29385748b6f0e4c371455986ce13861d283ea89331d94593448986f225fa113c385133107b62448acb12a607b448b8227092e126433b8b050cf619fc4a588f1186a313a244c69f1596254c0f68917092a250438684e1172a30a426481ed182a245a0f6ca9103d9089e11388a683db089c453886d129607b4478821f0baa) (ReplayFast.packedGroup 6 0x18a412b804b01f6203456e851b0a562c6a12bc5490e12281426d84b3009e203456e852b0022095a0afc4a50046057c43d87090d6619f43238649132217bc4ab85d103ea2bb20afc87b0e121acc33f867706f60de41b2815f0a921bf43128629061e20dc441897f101a15e2187c6b30e121dfc2a4836506f60d8c07d83d5140a2964481865b0ee9057e384867d0cee2abc44688c3120e14bc0af83d518762f2430687f48047129443d867f0cfa19e432286490cee255448c88ed1236247407d85d103ea23c4491830f0606008c4c7842b10321b2c2838511173a221a187c8ed06c60c3c44b8723117a0f5417a80ff159e24444ec880a91e3255448e81f50ba219fc476867d1232129443d88f1004610ac35984ad16ce19d426180df01ae109402c8a7c91e3255448e81f50ba2129443d83630d6619f448c867f11da03ec33b84ad0cea166456c84dd11e2221c099854d0a620e141ea82f5146e2b544a5495592aa129443d867f0c8a192451a8a23174a23dc47a88fd0ba207d41818023131e10ac40c89f30d96290c1804a2386c60df41bd8a23112e1c8c45e885901ba0f5455f849704f128d64aa84a50cfe2e9447b88f503ea166418083f1059a23ea4aac4a50cfa255c0fa85d10cfa25543228649146a25741be83030046263c215881913e61b2c4468a438a0e2e7251ac1f50ba22abc43d867d0cf228d4011842b110a22341f882cd12b528d61bd837906ca2234461890701ba14d41ea82f5159e09e24ecc1dd00b7036c02d81b9024521c62e9895a894b08b443d867d00ae21bc43888ab094921c602b887110ee015c33e886f095a21a443985d1045a2aec16684a507e219d442e853511e121ee33c867d12be015c43d8ba513b128ae19b821f064d0cbe10f832e80bb1af402e49538d762ae24a7c21f065e0932489ca430d91244635f8b728fd307140d9809684731fa411c490d8032205a480c3ab05820faa467c0110032006c3ea48a784be2bca450c3930db9226610f83371046025c33786290429221629a8b9c90db15244eb42798d7e0e4413c4223844616e2411cbdd14ea293a011c6470c92008a40dc05b0255019e03386fb837204aa252c05710be21e413f843190ee2acc43943f186f6068c43643d380be2f1409387170072091213fca4d10d109e654281dc80bb153438040578cee015c13f805d0cf619fc218870d04f2230447c854907960ccc38087030cd61aec1f8427980ba09fc218870d00ae041c33b83d30a9209e445343d38e1a19dc1e98aae886319f402e80570cf2216c4ec88cd0f76257a1f8c81b0c590f4e10f83cb066609e419383290a962f7a13cc21f07960ccc566870080bb09e413f88cd118219ec08388ab12ea25ac02e86470c9225cc4c28a350bee207c40c878f0ef20c142ca80c7019a10ac533889284f309e44ec827f0cee0f4c557427984f20fc402b805d0cee10c433e827f0c8e19244ae895712b6173451a85f7103e20643c78779060a165406380cd0856299c18042158b7a08542da42798cf219f44af8057043e09fc33b885b0baa10f402a85b90e5a16242c582790a4a2d321f8c057043e129441183dd104619f413f8057020e19dc455895b0e121acc4c885ef0a4e19d436f89190746175444286190df615e42ba81910936129c1f881cd073a2f52442c6750a4e1c2435986fd0b6a151c3368589097a1dec3fa48238cfa09fc38486b300ba19dc3bf86ff1792256c30c86250fea255c2e689910c9217bc30688c317aa07e431d8b3106051ece31285890b79129633c84cd0cf219f44af885b04fe19dc2938675095a1ecc5c289430b1603f4211405d80ba129433d8a9e894b19e402e88cd118209fc33b830d061e19ec48f8a2b06ca1c2448683d50efd017602e84a50cfe288a252c05d13b209fc02b81071156129202ec0570cf2041c33b805d129e10c4252472390461c8c1be89009047244449144a58cfa24641be882280bb09fc02b8679020e1b1402e88ab104504ce4a9837b06ca221202ec6c506c6155442d892506f60de41b288991592233c489813314ca07740e082dd00e605b409f813d0f9e080402e88a1094a09e24cfc70b0d662b42333c95d06e2241a187c6670cae19a435986bf061e248c391890092230d94488497f8a4614dc58d495392020dbc44348238cfa208c48c427f84fe19ec4bf48ef866623bc0268bf4918319ec33e89588def19d41b183850dbe1b7445c860b1835091e337821f0b72091c02c427f8cfe041c13f8ae7118109fe4a9827f00ae16ee33b8431843e12b432980fd087a17542dd8ad909b216e457f854d0dee19bc2c58b3b08620042411c67d0cf619dc557895912ba087c411497f92c613a44c286a488eb14c423a497d87aa0bd41984967892a125a4a9c67d020e2a544ad867d0d4a236e2e6895690471acc1bd8365111a241c1ea82f51046223e1ca835a90472f2c19846a98a461b7a13fc679020e2b944cb410f895a309202cc2f91785015e33c805704fe22d433e867f1152227c1e580590e1a15243bf8669021d016613f8058860f038429981be84ff015c33b83071046223c38686a90cf619fc46d83cb155e23e42a4851904fe1aec31286fc91b71c3433b8bc911b615243bf86bb04ff149413f8011003210944e646a980ae0c1c447870d0d520f2c1e6867f155e20dc2a489b90af1))) (q (q (ReplayFast.packedGroup 6 0x2cbc49045158d2e03ec32c40d58596168c34b80d480cf0b2c19b85150d2a21c41e9862f0d2a0cdc06e865b01ee1cbc27188dd00d6175403387730256025c0f3819107a208e448345158a2a1cbc27189591316255a37dc9850d35196e06e8337024e049432d805f142a19743388b63098514561658183866e1a5c07d81830e7a290403581638a2a037c21240db8596036c41d816307a6168e48c84e30e3a1a6a0b1c2cb123e058c2d189188cb301ac19b8a41024e145406f880a8b47138c2d1426d8cea21ea0b1c675066e1a5c13640db82c6036c16583370d2a21c41e9862f8886087c34a83370e56223446e81a30d3a16fc0358773049a079c15d82390e6a241c06382f5135e02c409541638596036c19b869510e20f4c37d83370d2a21c41e9821f0cb2197432b821517c60ca415b809707c201940dc839502560274317888b0bd2058c1af46fb843e1a5419b80dd0a6a21ec1a38671042a2f8c19482b7012e019437d43d3843e1a5419b80fb0e7a27ac5158a4107a6109206dc6750ee9035619b818301aa036a3baca7f10f21dd434b898b12b121e63ba869710f1220e024812690f703745364775910621ec4d4877490f721ec165426d81f601ac1364883859621e443dc06b066e03ec136ca4101f612b428a826c90f329fc4ab40db866e03ec0c1873d1482036c212487180960134048809315a60cb41f0464b8c9e192c576486f87da1e8c3d289e30f06009c181473d81f61cf2165c2cb06b90afe3d6878f057d1dd653f895885970b2c42082cb0eea2e9445742cb859621b653f88710d390b2e3ba8ba518810afe1bd82bf03d307a41778bb0857f0afc21883ed05960fca42ec4e30d3516ee1b485ba901b29fc46e418383061974406484194fe22a2408c3791879203634b80fb024e04940558a14830703ec0c1444389c61cba0c1c69713ca12b426e84c1098613dc22185510306048a3e8c815177d1f061b181ac8f5f1ae433a86728eeb2e8c3b2c9a911591d56219803e8abb15741f644db977a1d2a249c37909b508e611c84928e7307fc12282d505ba025a395c8dd06f6223237bc21b04891a661f683eb01460af40d545a38b462482333c4271081196e03281b9024119263588b328c8f1ae4450461b802604f455680968b7704cc469459786f621fa28dc37905860faa26dc2c307e512965d3890a891b19d41ce8aca81a702e406942cb85962c9a218c193033e1c920f4c1e90861121e3d78768883f123420f443198320c0a1f8c695178d0cbe50888e7070222da18ec89d06fa22ca12bca5911a60d9c45b42398c360982111c0d501b620b2110c0d501b6200a0afc7ad07d503160f782610c361f0202bc58b044500d6011848711d1008e011867b006a258c466867700ae21d4460867f11f203ec43640358046230433d867f11f2015c43a80fb119a19dc01a83cb066a1ce432e867105f20bdc1364035804619ec33b88c100ae21d433f88f9006a0cdc07d8b6700d6145409380df00b229443ee40358cf6008c48f8973004619ec457805710ea2304166896b063a1d941f889750b32224a011c02310f619fc02b8677006a2abc11c886480bb04f4062403584420174011887b0cfa015c322867710de25744548337043e057c1e58bf514561f4c56983290cce03cc07b8899065e19bc40181c515ae091c10a8a2d12ae00d42df86190bee1c1424d863880bb19fc02e867710f62abc02b8865004608e644f843d00d6175451e8aff08a211e458d854d0e55017643d86b3004619f433b805d04721c2c1e5833504ae2e6456983990fd2105c19782e3015a22a4183c0fb025109b607d8b671706109211cc15f04432e9402e415f80ba008c43d867d123222a44ad815f07460f544838365043e0cdc03585d50ee609340f382bb165609820afc67d004622a410f833710f6191c33b8a2b15a60ca43e980f301ee19bc4018899042a2d9430c895717aa230c2e685f903f22c6202ec05710f6008c42f867d0b7621ba011c05d0cfe057c11088fd004623dc55988fa8047008c43d867f0c8a0d8c1b88389070e23ac44188b9078a03fc0dd891111f620442e980db00ea05c42838c0b114e23dc2f782388443057c011887b0cee0f2c136867d00ba257432282210c9228b43aa89568443057c33e802300ba21ec1e5833515a6088433b826c844325743338389070e223446181bb0451057e02e802310f619fc33c805710ca21e421883cb06c60dc41c4838710ce217443086bf05ea24cc07f8ac112222b3c1108817060e077202ec02310f619fc323864902be129402e84db11ee17440fa83030f16266c2cb85ef0cea23ec3e8876f1541136e43d80230cee0f2c136c0fb0e7219c4136405d894a008c02b864900ba0e6443b886113861e2c4cd876f10e512960af887b00461c2c359867f06c6017412b85990dee220a12bc3cb066a2b4c4cf405d82be21ec011870b0d6619fc02b867710ca0f2c34c805d044219d460f42218022006c486415f90f6008c38586b30cfa015c3248aaf145a21bc1e5833515a62b441b183991186270c3c5899b0ede255a011c87b0cfe19f4252802302be246411088ec82bf008c252867f02be095c47e88f70eca23ea12bc87b0442095a187c6bb0d7a006a12bc67d12ba19f44ab876512b5057e01184a510f619fc33b86b30e12057c2a486fd0c4a) (ReplayFast.packedGroup 6 0x17a62f482b10c591576236855c8b97172c350455d80321572089c0e902250c3e35d86bd00220c3c48448a98a0627e2450c6910fa50bce2f48b7084a70bcc1298050913301a405b487d8d8221f244bc6c117fd136e0b7816b00f201cc26d489397ca01e429b448f98921e1214ec71f05da07ac3ae419f91c610f446e404393321e144c789a313c61e9c24780430cf20fac1f6819f03260a74169488f866e2a8a420c4e513bd1ebe34b87ae832f065c420478d928612f4217878c911b07d4185488b8c3e1252443c2c9116121ee06389988cb7196c43d487d8bca0d7a43dc7af05fa109243cc5090be9181623885168beb18142fa87c490830df45eb81f9122a207c15e88410f5a2d5a0cbc3b107660df45eb81f9103e21043d6878f07e62e5c0cb486f833a0334594486d819a1eca28ac19d019a0dec28a480b90161302435c0e102e121065eb82c7103e1c943c78b96904714a44f8880b897a250c06c84228b6f1ae42db43e981be0fa215fc6a706fa008c15f881f10523044365850b0dd611c42ec87bf03d2263c3d38a1b07c6116a340c03d084517ae06f801c8b1f14cc2908536808b1a0402241e38bd6078c2c7455d8022006c59d448785e21ac42ae8c1c8873121c21c41ad857a06b2017c461005d1f9634a87e48ff717dc60b45a38d0a168a20fc691083d13d635984f48fdf11ec23e8002835b0e040d6429380460a4a017c08d005d07ce17b81f28efb17043be47e58666253a118c3910461168e1dc85a280cf0e1c033461b8722186a3e0c69713791ece0118a4a8f53008c34f4739802a1ce220fc3371045091e332824682e70e740b941a9872a06a2023c047083d028617a80a08a6f0e4429b47978d72223a3bac675159513d633a84f482330bdc08c4771838a2e4a3b2c04b16991d1e011886a8e7b008c41c44758a4e11d239ac69112f91c763488a5c8de31a344a946418d1a1eca02bc69500ad077e15681de8c730cdc2df8a8313090bbe17783048b770b3c24cc19f07e5122e34a832888bb0e0416487e5065d08c607f85ba808b170430f85f70d4e055c22e82310c72204c16782c10916269c4f18ae10dd601140e983af0931073e29781ce832f065c5ac45bb82d605c409e8075003915761a4853f83ae084a29bc53f0d82006224cc4990421148e032812a892b0b245bf43ef86fe067c16383ee865f0e045e742318c3e17044e8422f8d2a27fa0e7c6b914c106b65cf8b248353148c60741738a6e04ce30686e280cf27043018bfa804f019c01388ff12e226c44bd40ef83fe08641244027804e019c47a89611362259203dcc131381017633a84af0c81009e03d802700ce01741188133075e05cc34f84e312ba03bc4ab417386fa1a7c271895c8267261c397405d80ce009c117817311ce234435383af0aba239c1d781a9110203743d4832f00ba03fc099880482e7019c013822f0ee205cc1d7869f035a1a9c0e741ad92de26c44bc417386fa225c45e872301ba03fc02e882d0267017c10080750ea903be0b9869d02ae2adc2c985610aae21ba013c06701de04cc46883af035a22040d18a7f07da23743d184ad1346278c01388e307a726a447041ad81de1664118413386c619d409988810b760dfc35c88b70f82147c298871d162104ce38a853501ba19d44f680030cd21adc35a892f162103be077869f0de2138c4ab89bb0b9a256a077c599095a04cc37883af0602068c5a089c50f4601144d189e301de009c49a89a9126103be264822f00d603ba099c37b06f20d9409985990d3e138c1e9413386c619d443f81330d7206b424a871d8c161c5432343d386c619d439589070a6a0f4a378c0670ee1157639781cf82e61b2c2ab85610fde2a1a0b9c813103e278c3d6855d150d03be1d78107029a068c1bd8b41138a1e8c3d2820913461e0c5b78ba1133226ec07280b903ce00ac0e980c70b7e048c38d82490e8e02c40778173039d12460358122891f1244247805286bb0b54604422f845e0d72149c9a313c60a4c43545b38b1a16ca117c22f153a228a317c3590c5e0d7a32dc58b0b670bec3d7454383460e0c1f64231888623720d4c1a30a2206a2013ca45087a009a117c22f0f2e1a72117c22f108221b4117c067095a08c4117889f11660ebc35388ad13521a7445785bf0d262b6421e8a4500c216cc07a8bf0845f30dc32c83af06fa150c117881f156e155c34f46598fc225ba327c0dd060108c625680670b3208c444f887d075e068c1bd83ed0f46268c5b780e5148a1d94457423180ce30dc1d7864f03460dec4e283ed0f4a1e0c5d082310d39193e2cc83008c5f061c0a445a38d6230744e986ec8a870ebc1178829150d14fe17e813d17fe006228dc13f00210a7614d829d0de20c5a28ac7e707d9009e0728026862b0a9418b40278d260c5418c82090c9e009c375853b0c3230e223ac51f08e90f8e161837f07d506a61c183e2833306640d443e393662ada021c043008a0c521e9c6b9035908be1be822e80bb0bf407a805c85970de43fd851a830706041f140db8922150a02ec4b500b9019e03380db12d2060c53f895e81b7036c0338ba5140e1a7a06dc067116a2e8c4bb40d583f20c2a033c0670d3a25942e6896080cf0b2c06d8067107603541e989190e3a27ba06ac9230d4e2354165891f01aa221c44b8bbf1026278c28a89190a7e)) (q (ReplayFast.packedGroup 6 0x12ae35382e90cfe26643c2898f103217cc3648ab70d3a18042c884ab0a2d135e1c883c102d9011e29d804709ad12d636588790d910bbe299842f1739032606482ee896701ac2ea824a895713b4393416380d60cdc34b80fb16ce29040b181268933008c25984d90e5a1534013414b8a06052a246c02305d61ac43934445896a03d426f4409883210440e2808283ab28fc1c487d11049014609f816f09b601d449d4009854600ac028834b0dd617740ea80bb0011100e2f8850b0bf627d44ed849887bf1954537434d886610bc344428f81d221b208ec4cd011e047429383470cea130433184b1097e10cc21786710aba1c244c885df039e27a4101c1650d39073e2df8a17130a2bfc2da8425043222b42e688be82cb008c33e88dc823b023c4f4897b12be25c433e87f2811f1334246808f0fb103561bc80d4811f031c29386750e12264436f81cf011e03744e48165073e080c236877b0e9e128c4aa8b85038e04742268453009e10ec2d687910dfd080e384828f036a047c0e3811502921c741018791106e0c2642a89b1109d0a3e2ef85e50bc22b742bf8579094e22a449f82030df21e4441b883b10aa20c4026884f106a1114517864110a1080e2ef86ff0cca2fba0b2c52707d219d44e487091322073c36f83630bde07241c788c508da17842f285df051e05941fa83390de21bfc10185c50cca2554215834d11360c2418582090f1607944cd859f0fa90d3647188b711ca2344470820d11390c262f788bd11360c2c3c5899b0b3e231c4b688ad058a2a9a0b2c1c90a4e2b7c38485790a9619d44e4828f020a15fc25384ab0252295c22489550dfd023e29386750e121b7c063808f09ea0c241a6846d02ca0f341fc891715c50d3627a88ab0a4e19d438486df0ef61d3c2518955097a10240e584b101c6002c016864d089a2e6421d41658a4e19d438486df071e22ac4c881cf06c6177c378828f0dfe2554215816510c2218c43b886710e621d419ecbeb133a261a0b2c8c102ca238c47288dd11c217045b04165918217bc45e8165067a2cfc46483050b82160c4a0878a861319d4293870913221b7c04784f5071e22ac0e783630bde031c202840307ea231423685e50bbe1bc414786ff1182198c4aa89430856038c0098ae3057208241848861118622dc43f88bb117222f453580e9143d0c261a6886310ee21cc43a88bd0b8207e42c18308869b0cf447188e511a2237446988e10b06170407482f10b2a1fac18d433d917a05940fc89bf0f16266c4c1859e82cb255c27386fa811f059445587091322073c29386750dbe0cf43488651132a023a0b2c8ab0e1226440e78165126a21820e7c7090a4e19d4295860b08d90596455816512320736490886909ce24ac48e416584d222ac29386750e121b7c4c8816510ee1ee443289b110e5059613488ab0a4e19d438486df13221ee455781cd073e05942bf8579118a152c236834d0de2073a1ecc4e70d490d362ef85e10df20f7c5ba84450c82073e4c286a509ce255c46e895b12b228bc47941cd8e1226442938675039e0734332866312aa250c21780e308da004c0608bef0df215b43c841cd8e1219d40e788ab0a4e1b7c4c8808f07b20f5c1a68913097a12c4071800b005a2b8c04b81cd0adb129c2ba41cd8ada0732489c42f097211b42f08672839b114c2df86a509ce255c3f9895a811f1c244c885270cea1c0437f854b0bbe11b43bd874f0946073404780ab1642114c2d6844c8f731a44328839f132a1c7458f87008ca31a440b280e101b215fc46284a708da177c37f8a75002a20d457487a88b1b19b42c6878c891b15542468b3d0e1219444b8448d8a4e12bc33a894308d6118426689910dbe184c1c9848d0fb2151c5b487b9096e038c0da81468fb325c44bd86518b2e23a2236c46d0036004400c8423084e12f22aec67500ba1304331855c8c971f64325865112251826358860880f70e1c03d49b383ce07e438c824e84f70d6c13d8360861328a418449af84d21c6460648b58d8219ca245ca130689010e1bd83af00850ef617a848a859f1a4445a417b877a0d2c0bd86ec85830b3c16081aa935b142c1f583ed0326276a4c3c2eb03f20db4181497f81061fda1e0c391035e096c1e044cf8046218a1ddc7e313c6269c5128b2f099e1a6a151c3bb06920a8c375497d923a23543f0c0230fc11dd659b877492ef248446a8597123925d6011869c92d3118423586128edf1ae436f45ff8bfe1b7a2e7c5cf0ef21dbc34e49638d8218ba3bec5f90ef92556331865512a7149c25e494f89d22aaa443c2170e71220e025888285870b0c44347dd8fba23d62e187d48fcf247c468410d8fce042c08687b28fcf23d41f681090fcd252e2738a18926b22dc46184e70f510a7614e81f7172d248e1d582bd1715247e27487a8923713a450c4915843e08bc33785b88a4314845f9490980ea2422486c39100ea00fc577825f051524260318754920703344cc4543874a29e44d68542840b08144db89b485db14845a5429d85da0a7247fc1f917410a7618280c9053923e60e981fc8227044c4cc48f587da26943a341fb83f62eba440c90b0b2f008c3f9437f86fe165c45b437f86fe0de444048f18caa19745ec8358815305bc054816a91d713fc2a948bd85d20bac47548b587aa0ca2457c9b30d9114ae295860d09a5) (ReplayFast.packedGroup 6 0x22542e2c0ed10ed13ee24184fb169510fe2418ab11695106e13e825b083508a63e5833e83af24840eb890e810b248404281d787160e3c30840858d7e248410381d704d202144bc85c50a062cfa042c921125a075c13e86bf010a106c4b2822911c9106e00589b9139d08a6005892103ae1afc56a8085045221dc17a87f701da22544998911035e2d2c00e848309d9075e11488770d7e081c49682f50fee2dc439a88e51796008c0eb8bab12c908a600582f5066a0b3c3fb892d16e20ab411441dd8046065e026869c8203002c23487d712ce037433340278016009440b83e708be119c23486e70cf2009c33a863a804b00942f4882c804b20143d4800b004a0df401181070852109454c8ae90d1a04043e786970d4e2adc4e688130a76278c374869d0c3216fc47a85bc804b002c0ee837d020e117c3d0843f0836108c23384690a0e1ea454c8ae90d1a11b425f81010f9e031c07187d5032e1f0c012898f103217cc30241dd80161aac1be8023020e109c21481dd0d96204c4f1869f0d3a2ba434685bf0f9e23d42ea41dd8046141c3ea869d0d2617443e340258016195c22f846708d229cc4468b070f8e077401281c105ba129c44c46058016141c08387a10836108c274868d097e1f3c0718157029a1812349c00b0046041c22f846708d21a7c34e8a9915d2170c236862b02011a360058427084a2a645d98ae88c77155423a846c8bd3201401181070bd21a7a162c2c50c751a2606684df87122662080c00b0846109c21281010caa208c07184c28203040426f45e98016108c2138a990cea254a2d0c5a11629078e2d081e28adb16842f443bd877a15b2259c4b30ad919de2d08b208cb724542b646538cb615b2328cbe70ad908be117856c81df03bc2b6464d974a15b21f8c3f10ad9190e453856c848f091c2b646418b42233202bc0570ad918b63f2856c842b08542b6462b8ca615b208cc1190ad9115622a856c8c5326842b646278f7615b2312ca650ad9175639f856c8b972e642b645bd95b615b22dcc7730ad90896112856c81fb03f42b645b595fe15b22d8c8210ad916be534856c80ab01542b6458b948a15b210ec21d0ad9086610c856c887b10f42b645898c5215b221dc6250ad90d06313856c8663162c2b6421f843e15b2196c5b10ad90c26346856c857f1a4c2b641d58baa15b208ec6950ad9024e2d0862c812316f42b6408f8b6a15b2045c5b90ad9013e2d0862a809b16844c2404b8b5e15b2024c5890ad901062d0843a802b0ba44df81f91589004e20a841305b60cfa005c309106e024c196834300821a44048804907c22b4c42d80150026002c34a856d0d2e1cbc5d1864d15d1012641a88370092010434b8849011620dc0208697057d012641b80410d2a15b434b8677002a002c0098333066a20bc57485ca8083010441a8837009e0054005804b0026013419a8048809b20d4027804d10562d9c424808b8c821ea2026c04f002a002c0258013020e01263d489e515d1010641b8041106a1ea400a801300161b9c438804f009627943448ae880830104024883500461a7c02780150016012c00989e510922ba42718883011e212a024c0491096047402040498aaa0054009800b106e01244178337106a2a643d44049845a0d0441b804f16ce29fc424404190b2010441d88350c8620dc026804b01160c9c1d183cb10b62124024804b057e19440908331002a002c00981d501ba1f5a328c0150016004c0e481bb107a07543eb46418092012c27183318252072442542bf80460afa045c023106e00540058013066a022a020c6430082212433e82bf802a004c005808b95d21a7a020c8350046190c42480150016004c328804d106e012c41a8859065a0f9c1a18093012220fc4228041002a002c009808b10b60f8443883a906620cdc5b5882f0fae30ac15f408b8116013441b88350046013c359882f083e19bc32089750b7e16e2359c02310722152326c337105d0cb641b80930122022c3c4864d065a190e025804f13c90cb6025804d0e6a216c19686430d130cdc4178ac710a9190e025804d0e6a190c42d464d906e1a5432646518c7a20f2326c6770c81190e00a800b00262ba43974641802a002c00987dd0d39180619c838f0812104c17080828bbb037c4a8430780d603ec1838a1d0fd1171634886b307961c2c38042298fd208a2004c6b1001115b62b688e2897712ec09545b7877e0bd41ac45ad87322ff22c8c39d08c915b64b5859712e5157633a85b68a870bac1b88302894304ec3cb43c183ea0e1c30185d10c950a4619c840882bb06bc1e0825b02ba0a42232c67513a90a7e2fe864284671ac44fb41d7878a1afc386877e835b02340568bf682a7106420983c90f950296356836b074a0bc433f869d0d3e14fc40f86cb0d9211c4000879313461d0c3d1834b06920fb427785db0ac2053c28b40018d5a0dac33f869d0a7e207c36486cb08e21a7c1d282f106320c5c08587a30f561d041a5834902f202f4277829f03ae176c09a899308ca27d42a1814f02a61d8c3e48001042620e411984a10149042e1d282f10cfe0c5c18c86ad06d61b24365847109c20fb414d86370466028c08581770ac20b4c0d5850b035914fe1d282f10cfe1eb4399879f09c20fb418b8349076e0a6c0518233176a14fa295c34b0dca1b22276c07510d5))))) (q (q (q (ReplayFast.packedGroup 6 0x96c1d183c307f623940a08389112a036430d414182ae204c40f89a30f1e1d1c4cc80e5018e05020c4c4b10311030632b88e50c22183c0118483090a11f424080c106be0d6c13e808307f602dc34e8069117d04de490802d00de016c09b865711ca1844307802308c2120c2408197003a03041af835b0502020c34e85bf179a22fa060c0c1097d065e00b825d01fe18ba09bc921005a01bc3078481090611844bc802d00b623944908137003a056c4bd85ef097a2e1425f866912b6106c0ab862f06b216dc40980dd074623ec4d182b310ed056e1c48387112a03fc465413780b6239403780170962051409b843f06b61b0c0ad8b4a826f12c409b81898906056e24084bc826f0efc47d83c3074625ec258897916961854361862106be0a0c0ad8137139221da0adc97b0a321cbc4b2871109d2102443b41378046283c26b853b112a0e24066848f1331030e4878921006200b4037897b018625b43368675030a016c09b801d028a110c4ad89371859051600e81450182056a09bc9a90661030e018897b121e248401686750cf2061435c805b0186110c4ad40c3895a19cc0cb82be80df016c4bd85e30bc217942db88fb00de19d44b681850d0a26a4042863d12b5021625682bf0ce501be4bc897b00de21dc02d87f7074621f438b85e50bc616dc47d868508d617bc47282e9010a007431780ff01ba232c1c381571026207c4d1878f0e8e270c07287711161021606080c30ee208a2037c97900b61fdc1d1887d0bca178c2db88fb08d617bc037813d112a239406683890dc22662037c97900b617bc00e862f01fe232c4728685070e055c409881f13461e3c3a3899902121a7a02dc2fb05fa0072016c5ef124200b403785e30b6e23ec02d835f11ca04dc4bc80850ce219740a1c433098504de03785e3005a016c1af89210ce219744bd8727180a061202dc921005a01bc2358463001a016c3058433026e052404a808d02fa01fc4b181870286037c43b8267030b19d44b28b390a4e1dba0a1c88902861b4c20a82e3047e090c01f4143869e22243698412826f14d4070814280b710cc2f785e30b6e23ec4bc88e5010a25ec353800d026e050c283852912ca1b1c40989a300b619743388c2680b723943fb8717074630143a3887701ca016a0a1c889037e1c5a09bc46b12c61974263408592f6038444a83890dc221ea037c02d12f624840eb806f06ae06240198039010a11840a181370c290216016892112f6075c037835711ca0624070800d004605240c280850b6e197c5298333045322fc34e408581c2021444a418986ae0624114865d0ce2222449784fd169508a61ac86570cd208a2037c8e501060efc042889501c201bc0df852109062d2a042c8fb010a25ea0ebc67502a61dbc59c81d707fa020c20085dd180a206c43b45dd81be0bb643b8267923e23920ebc6b90cea054c1768358826f1884145402d92f6248401686750bca054c35c800f001a075c230860d04ce0254157813702920d6c176c6711285075e2f281530cea2d2c257876f1672075c21984c483af037c61641538a62147c5a5402d8bca2484016815303ae120c17641d781c217940c484be805b17940c482f5077e10fc01641898902183a016c4bf0bca00b447280230d3a16fc229847d0c1d054e44a88fb0bca25ec472808592f217bc174838902ae207c3c78305019a21dc30784830bb900c6490890f0d7e0f140eb80850e161c344bc8965006206241ad865d0ce20bec17e88e5003a054c44a80ed0e4f127c43b41538bca03844978b4b0c2a0a0c290400b8016054a300c00b0c010c1e00583068523002c148415d8016057226bc00b09ad1c5e005897e80a3002c028434d80160d32340c00b0d011026005840889b7002c26d46fb8016202a37cc00b133d09e600582788de3002c3f4462d801618b20f6c00b03d9189e00586268dd3002c3e546e580162af2359c00b0e611a560058a9a8d27002c54841af801606ba346c00b16c508960058224828b002c0a24667801624ea310c00b0c41108e00584228853002c21444678016119a332c00b146511a60058468884f002c213463b8016211a22fc00b08bd0f1e00583c68c0f002c38b4605801629d22f9c00b0f2117a60058a568b8b002c527431180160c4227dc00b0e95020e0058082812f002c04b41898bca25941e2835503122444603813b1696120c27d801d01fe184227dc00b01c206fc04b825b0c2106262f283c5083613ec006818889f7002c00e81450032120c2408aea883709743084189912a25e420d80df0311106e00788a90bca0f1435f841b11e2183c13e8aef090612fa20dc5e504520ac62578b4b0906120425f41898b8a2392018c70b12f21c344b283c50d7e24a41ab88e50cba199433882fb05fa007401887070bbe062444a80ed10ee037c114c92f0c1d062609f8228806324a417e82fb003a19c432e83c506ae06244548c270016038401e80310c221884486408592420f1435f8981010a24a41ab865d0cca19c417d82fd0e0200744548503045303840adc92f1695021649083c50d7e021438187010ada0c22042c00b12420f1404282b11302140c0c48b4b0906120457584bf1152056c06e841304521052158c00b078a260435f860706b61bfc27d865d05f62394158876f151e25e420d827d0506259420a84d70fd2) (q (ReplayFast.packedGroup 6 0x22fc1438979061a0f9c46584c914fe19fc34e869f09ce21dc021897b10a6263c40c87a70f0a268c49c810b121e09ec1be81910d7e1bb42df82e9045a01341898625074612442d8855d15ea092213dc6ed15f60cec0e385f3117e01342ae41918bd61afc1f382bb07d60fcc1d1819104f62bec19d86ed80d622fa19dc12902460cec248804d0c4917ae32e8671093e016a2d8c20100b629222aec1c7036a025c26b858904b616c2248c0d70bd50c4e4c787a70f0a268c3a38a2701d60fac1f6829b01460b4a143c5bf00d62cf433a85270efe184436f86db07d200740268286808729fc3c289e31346232c33f83af16de1cbc2688a87046625e4487852700861572029c3af129621dc0298301054a037406d4053875e214c4ba8053018e036c152c63b12d9036e17482cb11620de44a588770f0a263c4d187a70e8e0fb407281910921014e1bc82e9075e19fc3d487b3060a03ac2688785131e268c4f187a7144e1bb402983ef0d5e169415280da808719fc34e894b0cea21dc59f8a17095e0c4c13680c700860c023c6c96d0c762cfa3c4c6750dbd1dfe29389c88ee70b64378403382d600cc0b6472d8666185400583bb036e1ba4208464b8c06192a221c333043e110a2ffcac90bfd0a0e33382828c9707e43254693804629c2103c3bf040e311c53146338d2e0f1c552869285c31ba4170813b0505176e24d86331719158633a85270db514362288479089d11d6011847489e3070404b442d8bea1432138c2710ffa2c5a1ddc3c70396002a098c2f10d620eec1a5876909e21ed4216412f825e04c4396445b874a19fc17886ad0f461e943a08815069215843658a091376176c23885c308b515861bb850a829f19fc17886ad06d60e9434e80010d3e14fc3c989a3103e1d0c3d186cb06920d2c1f6847109de176c2b0814f0a2d0abe2a484d883030604157460f88c211ac30744f9857e10f427c47718706272a3b7c679150d1b1e0db81cb012d19162fb87fb10321b1c32287f2821b0ebc086475d8c5a190a3a7c38d03861052157c2af012d1d2e34785490e0116765d0878b131e266c40c87cd0b39027e1c48511013d1cfe05580968d67181c60086b28e7711c42ec845a81531b0c09f80a88e6b03e42a847318e5e265a339c2bf095a19ca369c71f0e21029636980a482eb1b4c0ba447f8da611fa25ac6d3096912ae36984aa8a7f1b4c29f40018da60002085c6d302150b0636982c088071b4c20144878da6121a2fac6d30be91cb636989928e531b4c5c842d38da60b4a34cc6d30d310666369819888631b4c21841ab8da606aa168c6d305a11c9e3698b5a826b1b4c09a445b8da6116a28bc6d30a2d1c9636987c48e2f1b4c39447158da61cea044c6d301111c4e36987be8e231b4c392470f8da62bda386c6d311ad1c2604a8b028e0b2c3c00c801b0022009a27fc4ff12091b960db80968dc301ac0e48129082e03e43744445894e072c22246d3928e25342e6897511b11a1637387128ce710f426c46558c22190e29386de890f0e0c4d643bb8772121a1b4c5c107750a8e35882a282f71ac40bd411b8672046a148c369052110fe19c843e8063071401846098d0a1822119c68504650c1e19a830680170ccc005463b86f223fa2aac5550e2114e62aa85388afb155438a44a98aaa12a22a8c5550aa1153e2aa854e888b15f422245778aee11122bdc57b088915e62bc84448aeb15d4222457f8afe11120e3c1c70889072e0e58444836306c422241b5836a11120dbc1b7088915162a284448a3b147422245198a3211120e4c1c9088915c62b884448ae715cc22244a7894e11122b5c56b088915be2b784448a97152c22245478a8e11122a4c549088915a62b484448a4b1494222452d8a5a1112251c4a3088914a62948444837b06f422241c183821112297c52f0889149e29384448c5b1c24222461b8e1a11120e1c1c30889185638784448c2319a435a86b7069d0a1e14380ee8bcb0afc21e808a82731d741c381388bc70e144df45dd8c16190a262c13f180510d60708669177a14cc21a84c48a5719545cd44fd86d6138226bc2dd05aa025a08dc6f10436046c50e4445888a2592263c2bf087a2e1a054c0a909f605aa247c33701e61c720bac6ad0fda14ac45781750581121617c8c4288ff1a7c085869c88eb043434f444592c2165c46f4443823a2fd221fc1c50a45106e0ea806b0c5910261c3860303f2170c325440188fe11ec22943ff86722a021fdc38700461a9c54386eb173e2adc0ab84eb08e21ef2053c0a7049d0f0e1b8898c874f10f4222434f8cea11d43c642e38662047417b867285631ae423242a18b8625d2148c3a703260fb2137c2a104dd0a0e041835a85030ce41d187b301ca0f342f486f104fb01940944243871e0a4211fc3c7082d075e19c83ff0dd2062607b832682bb103c1ad813b0dd1056e19b822e828b0cdc10f84b2828303dc04b413780462822060c3e711961c641cb86e480df03fc0ae801d01b208c2018c2e10e0900b60188921121e00b402d806f018604dc06081410cae18443078461032d0506490802d026e23944bc80c102b6008c4bd806f0bde1a740ab881f0f1e0504063899911f60ccc45f4141856224bc2608b4b0c2a097431d40c192f201bc02d897b0bde007425880c1028a06245a586150d86081c1af835b11f6) (ReplayFast.packedGroup 6 0x36e07980d701b5046e06e8ac281b70cdc50e86f10241027604e811b111d027604e821b01b6058204ec0db0236002c19b809d0dd20fdc0c4416181ee0c8c3a8809682371dcc08d4117866e105c2cd86e881b7106c06d81d704361bc411f804103f6085c136811702c2257a11fc33701f609f43194161866e05843e080f3047d045e0eb821b03f61bc4136888f022e0cdc07b86e9049e16fc079841b0cf6085c137885d0c3509be06f87ce84db075c10d826f01ee025c0fd811701e6039413682170412106c06f84c90082108c234846708be11345a584a70faa138c26a426f83ae086c378888e84db075c10d81fb0de2085c19b806b025203cc07d823f81be200a0fdc6f1066e10fc0a0812483af0cdc0eb81e980d609120c2c95b12be2c5c483415589ee153a06dc33700d6036c122811b064204a206dc06b05ee0bd417c82e708360cdc37481b301ee036c090410b80761a3206dc0c705b6037c24888050ece1f0c3ea80d586da288204ec337048a046c032823e8113138c183895a80c70014490815500a70ce4561404b871e0612002c00512f201a433a805310ee1dfc02588fb0a4e008c1f4801d05ee1a740fd80c700c5014e02588fb000a25e403485270cea1ea4273895b0c2212b40ee894305c603f400e404b809600341bc83a500a611d443b405380960e94006800512f201a429386750112143c02e895b00a6036c4bd8b3d0f1a134a044c04b05d600341d282cb10a625d41bc8023018e03742488a73112a07443c2898f13461e9c18b829107d60fbc14d80890ed20134109404b801a00144bc8069121e1ae40258561167a027402989750216256a04ec069000a25e4487809d0a4e19d447d80d512b612b4260894304da038c0f480fc84db19d429384ad09821a5c5c280fb092213742d985450699035648788fb05ea027444a80d5018e033443b81fb80461a7445f804d00d60cdc31c815b0c0e04aa06ac90f11f60bd401187a909ce21dc34e8063801a0de44b688bf009a035431c815b131e0aec1d18758809725b404e800512f21ae4006826900d2149c33a802313521a742df88bf009623ec17a811d043e07ec3098461094610bc1a784bf08a612c4031806b01c507ee02485df010a0852025c023000a25e40348527001a07e434e88bf0b7e1a7c4d486b904d219d431d810b0f16256c4cd84e700a621dc4bd8b3d0efe0fa403583090096007431486510972177c22984a30c2502760028979001a01a40118945167a1a7404e88fb0216014c4ad409d80d200144bc86b9072a11944b686750eba0bd404e89a9023a00144bc80690a4e19d4011869d0b7e22fc328821f0df619b4047406784d225a2006c0230d3a003443b802303f500360068066800b0014034c0230d3a1a7c53f806884b32eac43b4249923e21da114c02316910016002887700461a740fdc69f09ce01a64ad84ad00d107a6150896c8053071c0da8096800b0df40028529037a03745ce842b12da0554561833711f6003454b81f90b39001600288fb005207a40aa833712da2a5c5eb8409078625ec10f890f07aa0ef20f4c00500cf23ec465815500ce25d20aac023045100a600288fb112a008c34e80291196019c45f40a58962109a033c5bf009a01ac19b85b9177208040ff801c8053008c34e85bf103e1e043c787ad06fa00a4026806b066e087c2dc824d12da2a5c0f382bb01aa09dc0aa83f280531e043c787ad1272214c45882c307c6124c0f7881103d205541378430800b0034002881f0f1e0a92002c00d06fa2e7c44a850b05d224e442981fb014a25b454b80670bc607e438685130f16263c2ce87b10e4a11643d3841d0eee248c002802904b209d20fdc00d081225b20e7c6750c8502662538096809725b433a805d0ac212fc1a384c10bde10ac3bd86630962167c1158b4b087610cc0e74043894e15fa01fc2c7057a1c42006c67f0d3a013445f810b12b60034487803f129621da01fc04304c2079c53980c71272214c0528979074a0d944ad85bf11960ba433f806b007e092410483170f261e543a1882714fe232c49c885300120a1a01fc67f0576135c01f812301ca1edc3a3403f8c7a06d2006c10b12b622fc02685bf12da010c46582e907ce24e4429830d0c4a252c43b806b04da22541bd89990606031c06581e70b2607ec13d800d003a12c407884d70492082410e8097013200fc3498a2701d60eac388403f92721e4c40a8a7f094e1144196804b0ca61c344bc400d8b7e00341f48433080200fc22988a500e212a428c857316960cec12f8afb020a062c1b0426d90ee09ec22a837d12f209b444284b10866109a22ac39105d2266418180c703ce242400e858f0152224a189c37b120509ee32e867100b610cc61184c3112a0dec43d410b895a2864034c5bf009a22fc02a843d057e162c26c818d01f217942de82b5012e01a422784510866129c00e84e901ea21da07cc04902161d9202ac33104321792021c8cb0cfe010c4ad869f0d3a16fc02a84e910ee12b402688bf057e10f42c583a700d6018407c801d09ae03ba02ac67f0d3a010c4ad8785134609ec5b78b0101ca082402a427b8cfe1a74021895b0f0a268c4bd868f0a9216fc026843d161a179422a819184120394349410b89f210f42258b4a80ab16fc0268054808729fc465867f0d3e1a7427388770086))) (q (ReplayFast.packedGroup 6 0x11142f44071895a131c02e807082c7185432a41618a4a12f204cc6c70af215fc2a5809880e30afc038415f834206541684135895a0afc149411787560c5205ec3ad0631000633f83a505e21e8c4d183190f4a20543a086ad06d600041a586c90d9605e405e845b09de11c409a41158cba2dda06dc5b705ea10340d782ad040d007e10f81d5003d01c6256807081ab231c45b8597119501560ea8054813b14d437d4071887a162c03889cc80ff012445a4071831a1542027c61b0d8e105a022c615008a1b9420b40458396185420b404192861cdc2604035882e10440e183a0803f0ccc1e483c70dd22a22007c8e100e200ec2648337001e037c06b80dd100a01ac02780f7022a221c45b837f003e00d42c185c300fe01043e9869111d20114473852707be10ac47285f90c3e2db2020c4a711c2170c2c18041116e23942fc844d085612ec2ca85770afe1de437a8801111623a203fc03b099200d4020801f001e035c04e4035803e01ac19b800f01be035c402804f01ee221c45b821700e2238401d84c9023a0cc410a88e50c3217342fc84950ffe1d4c25381d50966114c0f38c4c803f013c07b800f01be035c40282170076132404b801f023a0cc408c82b70429007e038803b11c201ac19b800f01be035c402804f01ee221c06e837f09920bdc20f803511d2025c00f804511ce149c33a85bf022a085c01880d507a21714469839f07460aa412281e700fe10ac25e866911d61b8c2bb85ef11ca126c138407f91a61ac403f88e081ab01c4470806b066e003c06f80d7100a013c07b8887116e03741bf82f7083e23a404b801f008a239c29382170cc20c941ef842b01aa091415381e481ab16fc0f381db0482282c15c87790c32200424a88e4809f01ac00780df01ae201410b82f700e2238419b804f0252285419383f1083e06d40c0866111d2221c0f288b703ce2394164877c801f01ac03888e1007613240188337024e05fc09580f3037a071c04b821b001e201417b8887083e0dfc01a88e9003e011447386750a4e12fc26083470856198c06a83d103e60adc46981e7042a1ac403fca0b06d22392022c22d03aa0114472400f866e01c40bf812b038e025c10d81bd024e03cc470803b0992003c03f81e70d0208042958b5f097e22dc1bf83d10a0e149c292851911a6239c00886ad0c061b3440c877904560d0410a407f866e01c40bf812b038e025c0de808107d2149403f875481ab19c433185c4803f086c01d84c9066e007c125824d03ce0aec26b82a911ca22dc3be811d042a19bc0ad407191c200ec2718070813b019419b806108a2201410b892680e328c4472404f80ca071c094403b82c600c448c803b009e0de446e404f813a0cdc018891900760354483871d01ee013c247880305ea107c35f83d506c6230c55f8a8d00e2080439582950442131413c84830fe903561b288dc809f00ec04e803112320cdc17b8217059e05844838367118500ee4ab804f066e027401d821705ee0b3c48381611186045c4ad404f80760bdc10b81611186027419b86910fa6255c01889190662256c16485cd02bd00ee06a842b12ae0274348803112320cdc0c480db090a013c340824504960aec2df895b007606141678329120e057c2c088dd03f21c8201dc0d5066e027434880db090a108c01d804f0d0209140c489570256256c30381c50651062604e833703120be420f80651771062646180d5013a0cdc02786810846036c1228b6509ae18140c440db81b6087a0e2c2f5120e045e08b88dc81ab03542df820282bf0e8c10a8619092a057c4034185843e19bc17a821511ba241c30c8987166212520b0c09d066e1a44242804f083e2f8c5b288871005045e17589fc81b72374150895681ab027403580db083e0be417b880301aa107c3378031066e087c2d784b3048e080417240db80d60cdc06d821f124e114a06dc06b01ab0104227409d91ba255c018891912be19e43f9800480bf0a144ab404f80be0194027880281131ac41d48b4281030b5437b404f85ee107a01cc05f17b500c603580310836058c02080db0c461bc419b80610b3619943748a548063106c33d809d066e16fc120823b060e010401c8bb90062113424d8081009e0354044885d1005022604e81e7083607fc08b83a3077e05840c281c503ae106c33d80890d35075e33d85f910ba230a0e2c9570d4625b20c2c22b12e225b4138890a82c319ec3f189e310ba061208bc1c5066e1d4420787d30aaa1b541ef40d5878e12a422f847b07be1f4a040c41b060e010422683371772072425384a3078e045c2b883df0fa60ca423484670cba11b2027c33707961a4419387d3065203dc234846708be109c32e816108da130c38580dd0a7100c619b8bb9060e027411d82410b7e10ac3408447085e07440ed81ff009e00c41e588a080630c1c20d867b013a079c186822d0062071437883c7052e0ae430c808110ba255a040c67b0b06282c3f189a70b4e16a434d821109c610e2018c307083619ec19b8ac3018e03740408031078e045c2078555071e1a6c04484e311ba255c461890705d60352027c41b066e0724090859b097603742bf85770102186c2a9803108d60f1c04b804f057100f62a985768073010401e803907d2048421f844d08f612a20b0c69107960cdc2f384170a9e0722090c1c90255) (q (ReplayFast.packedGroup 6 0x14bc34a8b7b08320b6c3748187031e05b4019857b094601f2016c23f10ee247c00a803503da243c01683e712f6070c03780d50e322d7201ac02d0d8a25ec2aa8529038600dc063805b121e0e3401a823111f60354174807a80b700dc063802d0d8a15540e1852912f61a9c11f887707ce0054175837100de035438c805b072e103c47d816b074604b4397834b02121e743ca800680b70f9c06a8719072e103c0b88073078d00de01686c50aaa070c294897b0d4e0f9c33c801500b6035438c8397081e13b41d1805f121e0dc44da80370f0a0f1c4f18b530381016e01686c50aaa25ec1c3803700b6243c037c2eb00f5016e1c68034806f00b44bd814d127223ec255896c806b036c32f88ee805b0a2400a823f10ee00b448781ed071a1afc06d861b123623ea016c4f512f200b400a823f10ee0d0c356805b04d20dd401b88e500460bac48f85290c360a544ad84e700de23ec074803507460fdc2f482b30f661e4c06387830e86150c1a586a103ce04b42df80a702d100d600a84f50686016c134823f10ee239448f8529005a186c01a86e90a9615e2037c61b07961a442f381bf006900de0168015047e21dc01b818880b7005411f8877018200de133861a805b08fc43b88e5004600144908bab0385005600a8289071a0f9c1a1802d056225e4472833311f60ba411f8877006e016c36186c1169614cc03b80d50e3201ba03bc6bf0131016e00a823f10ee0a24472833311f60f9c1c68343005a0ac44bc803700b60ba407a82e100be035448d874f078a026202fc3e7071a0d0c016805f0b1e01ba01bc38d123614a40e18037006601dc28d40f5802a0a241c6833311f608fc43b840b01ea01dc48d8529006e146c019407781c201dc11b40f5802a0a241c683fd16e60a4202fc0ff135e007200ac28907ce08fc43b80150736017c3ba867504d203d4602861481eb0e6c0938b3f01e9005600a80d901c20a4600e88e5047e21dc3d4897509ce256c0268054802b2394011823f10ee2eac48789790522035414488e506e20ccc47d82e90a520a4c2038015013325ec03dc07b12d9005606a8979066623ec472809915f2172c4b68a9700290a4e14481c30a522394199823f10ee05ac4f08292852b15242bc429380461a7c273895b095a07742c5429185122394011833311f608fc43b839704b214a40e1816b13c2252c4ad84ad12da262c2c5425991ca008c11f825885172a5c0ab423f847e0ce4144c8e5000a248211fc0dd047d0a1e3d9828381ca2a8a0c5c17f03162a8a11fc23f037a2b0a12dc97511c908fe03488e4824f1adc35440f587362fb436e86b50d6e2d2a00bc5350a3e14c429386750d720e3c07a801705f608fc00d40f5867212b412d84c300d6127c09380f50845096e06f80d709221094402825b139a1cd44f2425b826e0afa121c25b01a905fe0bf824284fb1c2c0d0427b85160352030c2bf074e10f403581d500aa0184332427991da00ec45142758d5e1872138c1c710c502fe09480bf025509be4ab896f0b3222420ebc1d712ad09b6136891903ae2492136c4cd0732073a132c5d10481098e26787f282c70e3c0b14253849a218a127c59710ed09360118a0084970bc41d2836b0d5a00041f684e10146091c1a483b705320b4a123c67f0f3a1d043ca881308fd0906267869c847f0994317423b9032100a0cfc5270dc5015e35285bf0e5e23a434f867b0cfa19fc0b288d10ce6067c2a685b500ae03f4588834d100a112c4a4850c801f003c468422b81c203643ea422181fe14a427687d501b2224a108c8cf02c30d340b042078ff21852101c2e9013d07ee1c586c30386147409f816d006601cc14141398bfa04e20f9c381173e07ca0fcc331085107ce25a86ab085a1c9a0c8c1910115079619c81e4809f186c02781bf0e01027633a809c83cb072430d841683c72e2c1638381173e1a6438b850b0bea312c39241db8cea149c5c2850f0c2212b426c89e5170e1514020810b069e27ec04e41d78cea149c5c2868f0a9218b44e684410ae90736256858b098e278457c811506b5071e0e688e9038e23820e6c4e711ba13a43478549139a0f4c0cf41c18382129c2bb41c78cf228320e2c38b01a906fe2a586e88363191c06a41af87ae0d620d0c33903121bc41e682d90821062e209841907ca062c1548096832b0e6406a4189882610641e786e8830329ac252416380620ccc35c85b70df2110c320872d03c6013434d82f5131212b43d7412f800a2392087c3730d622eec129812e80e306c4278405f80be0e6c4bb4063804618f202fc535021e017c61780030d6a184a02fc675029a017c0b186110eba17fc144892080bf25dc087805f00e206044728775185a06ec03141818cea14d428781650fe618f44ab407181ba06040388b47123e2c2a038c07101b2038406e867508ca184c2f084690312218c6028b3483130bdc3d484e9131225d443985c1010901c606e82ec80bf19fc18684f50ff2017c4b6895b0b32262c038405f89ea017c18685990b0a01c20aecc0510e5017e0ae87f900bd05764d88970821f057433a810f12320bbc0e6415d82c60bbc33a810f1312059434f40db8666036c1df82f502b9061635c890a83031f9c43240378d8214a40e180e102d605c40df813b006e025c444826282c719d40b1417f8ee618020bcc5490e96) (ReplayFast.packedGroup 6 0x125c04f829d0cba050c09d84e9037e11bc18e429d86f20f9c391837d06f60c041b180f9053602a441684ad184502a617e80a88537038406c882c84a301e40b981af0182094214ac3a5062d09ce33c864884a3025c2f984a0807f2f4c01f4249802e0c0211ec309087a0aba103c5fd05d2008c104820707460a5411e8af515f61e4c3ca83610eae205412e82510be21b2436782730d56092214ac0c701ba2664180898f04b90a4e17480230f461e944d1878310f62bd2103c489134a289a0d7c243035d064e1ea80c2822f1a9c33c83af0d3e05dc40f882918221b2c375876f08e2081c2ec84eb022e155c0c98516822f1a9c33c83af0dd60ba451381170b4a0fea0bbc3af0f5a1e3c39986ef07da26645d08747144e028c05c802b02ee0a6c0e986d285230ebc35386790dde2ad431887a2851f0f9c142828884671734144421d94f62e82002c597000908164b788b312ba080e2e883d883f715243ec402583f60df401241fb80460ea410187d8804b0f9c01281fb11ed00960118a090d3a2eac14082830a5203f40888024840704dc5d582810a9219ca0fdc4751239068635687a310260fb41f586cb07860b04284870e83172384011869d0c7a0134030895680ab0f9c22b88e100aa062c4b7838706e20e24485830103f608120c5c3e708ae0ce430a86010832242c1b6807680ab0f9c22b80310672015406b86e712de18540c540d781ae0c0402a811b80d600c447b88e106720f9c119811b08ae1bc410182d9138d046e035803111ee0ba419c8ac3017e031c06f87d5060a29544c7807710320a2a06bc3390376046a02ac7d90342186c470896d0466087406f80d712ea1ea43ea804d09c601544ab421d86722b0c20686f107fe04dc10e42338b7e07ba0ffc66b148d07be4ba88e083bf08a4470403d8c5a00f20b8c171060104e635381ef027105ee0ef85ec82631e3c0ff40078772001c60e817b0546182411984d10b4a04c2138c107026e09c2146c27112550a0e1f382890ba617342e388e1115a015401182818d3e1a7427388da84fb17344b7426d84e21a820b9c2fd05f605cc21186710cba037426141bf837e00dc13d42698d3a099e0118b4483c719fc0f1825f969222b20f1c80f136200620bcc03702f105ce32e8671093d02a60b980a883270e0c3c989a3102a1e8c49183ed0ee2064c0f141ad817e06b20dec1bd0601029605286fa84270a5c109425d8f4e206412dc9010bf6100c1d6848684770c4c28a898f075a0eac3d3823a82ff03840bf42598132004200fc01f0601082e166820b07561db20ccc2bf0331095e2cb8018828314a41804125805204ac0928065028109262398516847f0bac35681388387070c180423786722272118c0db0829088630a8560840f055c35386eb0ede13ac39d41ff835603ac38841f38c5a15820eac4ad0b1506660ea806b00aa0e9c33240eb87020a7205ec0eb0179047e0cc81f28037047c2bf4019802a22c2008c01b00320044012881683131ad40c440a9815207fa06ac26d01a9081611080d483f707ec06a403980720352040c08101a9080635980d4826704cc06a41ff912603520f6c2690e1107962ee80d4832f065c06a41c18b2203520dfc4d701a903be07780d48323189406a41898b5a0352009c01301a9061e27680d480a3014406a417f921a03520bcc35d01a905ce2c780d482c7136c06a4143912e0352097c26905e5049e0b980d4821709a412b41098e72035207fc53701a903e607f80d4805f00bc06a40f595e2035206dc62101a9030e55f80d481832a1406a407380e60352053c2d701a9027e12f80d48133182c06a407d84d2184a03ac07501a901ee12e80d480f30e7406a407785b60352037c07901a9017e30680d480b70a3406a404f84d20e82025c39301a900de10080d4806b07fc06a403385ba0352016c2df01a9007e1cb80d4802f0e4406a4015802e21dc00f8033025e248422188fb005a25e400a889511ca03341c487a912ea266427385bf0f0a256c4d1843d00aa0afc256858b01f20642016c01710ee00cc00f812f1242110c47d891b003e04bc0258920802f2394019801f000a248419c801712f200d435f83c5006e1ea401984e3005900de184861b0b96013a00bc005002d00d64bd8005124200c447d82e912ea005444a8389006a055c40f878f060616fc0028921067225b403589b2806b25d40028921006223ec17483390066007c00a889512da2a5c2c980d500d6027c31284910241005e490801f02c623ec0bf820712b60e3c13e86b90686030c33a80170dc5007e00f8033809a096a00fc8e5003e0924472801f00c2018c4ad401f806623ec01a801f0cba19c417b82f90286007201ac0c7006623ec487801f0cba19c408588e5097a141c293820512f1007e144803311f6239400f8974806723941448015112a00cc06380cd10ee0ce40e48ac28067243c00a889506de0bc414483050f0a268c01988770672072401a897b0506001a01ac0350502079201ac61b0342072416d86e90742152c2938578806700cc4bd87a90512186c083801509ce256c256854902f2281432b830f0a4a0102019c90f05e2005444a836f060a1e144f189a307723074003828f01ca256c256858b12ea1694304401f8666013400f822e805b01844ad40158512239400a802d12f20e6c12c81c30c2a)))) (q (q (ReplayFast.packedGroup 6 0xe54180417987360c02037c06f060104fe09f8300827704ec180413d827a0c020b9c6e707c105be373855082cf1b9c2a941638e0e1f620acc6fd0fb1055e38087d882871bfc3ec41338e061f62098c54b0fb1049e30d87d8824b10ec3ec411f87ae1f6208ec3cf0fb104461e687d8821b0f6c3ec410187ba1f6207fc5890fb103f61e287d881f30f2c3ec40f18dea1f62075c6f30fb1038e1ea87d881bb1c2c3ec40d986121f6206ac6bd0fb1034e35d87d881871a3c3ec40c18d221f6205ec6bf0fb102de31a85da807b00f42bf40b389ce0352058c4210b0d02ae2e982c481530ce437040a585e20a52050c68b0179027619b812481370e1c3254095823a196a042c2fb032d01fe33a865480e300bc5d040698cea1dfa032c2bf074d010600a88be807f008c0268b60804b0ba4006802f004607ac24487a30f4a268c3c1831901a6266200bc02f1742263c3d3890110321e2c22c82e9001a0b24244827710860eb404d811f035500462a387d8801b00140118bab004625b400684c905010036008896d002e24c4426800d0602255c012896f007e02543ec403f805e117419780a107620ecc40f81a5026100964ab84ad0a52242c33a8185072a027437182fb00ce16340ee8084802f0044083802f00461ea427484e712ae005c3ec83a9021a1a7447b869712da013422e827d087a076a00bc4e712ae13a404a401180462eac00880690f51004600287d9180a1f6400b896f002225b200bc1070c2200ca008c00d060214a43a688ad004a242c00b80f9045602a43ea8075030e05e4038400d820e00bc002803f00821f64397810d09d2139c4ab801112da1e6c03f800d0a0219ca020c005007e008c020896f01da01a434f403f800a00fc05280650fb1029601f8675000a0534083802f0e5e247c08684e70a4e23dc4b68957170a143c2c2843301fa038a01fc005126221340ce80cd005e25bc07687a909ce255c04a87d9007e207c0ab8b9f0a162adc238871301d6263c3d383ed07e60b1c394403f805e1eb43c783ed07e60c2c06483b303ee00fa050c32f0592279a04ac4ad047a021e2c2896c8023255c4b6867512de03b4498884d005e08ec47b87a904e201a431587d90e9a22b2006c00d002212bc28c84c11286021c07184b70b2e15144ab4087810e1bea008c00d002201fc1808111014a021e141897480ff21bc2cb895711ee242c256869705ea1e6c03f8210802314a42928301002221bc2cb80870f360122043c95711ee242c256869702b101a6273800512ae12b411e8585001900ce126803300830104032c7a909d2139c0eb40418b2e0032019c00d0b2e093401984e90e6100ce3ec8033049a0034257867500820174115802314120a0417184c68083147c2578675005e1cbc08684e7008223dc4ab8545010d00ce019806500d2004402f824d0602247c0f980950fb101a60328033060201a43ec848b012b21bc2524069813207cc034891f135625d2032c675009601440088099033e06c401183e7001a15f450481e480a319d42988132806719d404a81c0805f0d8c1bc837d06f60c0401780330cea14d403286b90562014404ac12704b101961bc836511020032028c0f900a203640708466806700bc1bd830106ca0de41b18033014202541bd8301006606e41bc8073005e0d9405081a90d720f9c032802f06f20d941bd83010066028435c837d12ce037412840a186c602845d480dd018100ce1b2803300461e62050c6b50132119204fc62d0fb100ce017837b06020de41b18033012b0264158403386f60c040b9802f0d720de41b183e7006604fc09d8097035e01963ec8675024e1c12019c37b060205cc01786b906f203e41be836306be13ec12180970cea03c44b38187020100be1bd830106fa0de41b183e70e4603e4017822302e6025404f803300ca259c0b1406581f204f409d882d012e01d412181be806703e4111807300ca03040dc803302ce02dc09f847b16a9027e18e837d0e7a25e204ac3e70e460dec180802f02e60df41bc80f906c6008c231846b013e050c07f813b105a01d40df8659063900be1bd830106f20f9c39180f906fa0d8c14d80a9105a01d4150802f092e027c0558095011a04ec050835702ce17cc0c140ab86f20f9c391837d06f600bc24b809f0bae09fc100895d060214a427281a70a0e0d8c07c829b015220b403a8857127a06fc18e897912de02ac2b388410ac61f6429e85410326127410588fc81570df41f3837906f60c0439180f905360d8c054882d005e125c04f8075037e0c744bc82cd0a5209fc3ef87ad0b92277447e83a3018500be100837906f60c041f3872301f20df41b1829b015220b403a827f030e05bc0be80ab016602c410280f9053602a441682a100ea148404f835506a22d54017817e840b0dec180837907ce1c8c07c837d06c60a6c054882d030e09fc100817d016201d414e827a82fb03e414d80a9105a01d40b7818702fa025c0bc82048543195c21a429d86fa0dec180837907ce1c8c07c829b06c602a441680370402081413f420186f60c041f3872306fa0de407c829b053a143c07c829b06c602a4416807502de061c32e8657040203e414d8363015220b403a816f030e05f4150827b02fe090c39f42a18d0212fa14ec36306f60c041f3872306fa0de407c829b015220b403a827f0a52) (q (ReplayFast.packedGroup 6 0x247400f81c3007e2474470801f000a23dc1dd803a800b25b4470800312de24740e180051216050400983a306e21ab4175801f126221343cd804710e6252c4ab81350af20d143c2853b142e26d418180c90b46033c47c40478282193c2bc816b031e052c281806502cd011639e88ac80270e8c001896f11c20dc435682eb003e0444039819f02e204b4063834b0ec20c12002c91d0386007c0028141008a020c20a80db0216197433882f5033a004a022c073033e05c409f813d01c202143ea403f882a01dc01dc229115900160e182490d861b04467806f030a05b41a9813b0461000e4b6800511ee00fc48e800311c2003443980230e7a1a7c456802b89c600ea002c03f123a172445688e1008e000e02288e1007e24740068873005e25b4001890b05d6001447b81ef0b7e285c2e388ad028a0cdc0f38303131e1e9c24483a302b6025429383e900b10016001890b007e2474022896d059223840068873005e008c498884d0b9225d42ac83a5115a171c3d187a500d6268c3c180a50e8e266403881d301ca031c01580b902461c6c01487630425000e362803f123a001404f84cd11c2003443981df115a000c02588f701820bd40718193066e17140ad815702a202342b6801101e6065a025c1df115a00fc48e804512da1b14002809f099a2384006887312ea16fc2e3806b00961584033807d069a11f4229404b81b200bc09280490286023c1d1811f091200a41494003807e247402286c5000a23840068873030e027c266817d0dbe197400181bd0af215fc09887ef094e01f404b811f0fed006e240847d003612fa022c96d007e2474025804480bf29fc01d404b91c21cf44568047801a21cc4ba85c700c2018a022c0450d8a00fc48e8005099a23840068873013e149c03481cf0ac2012c04c805f119e12bc00885050af206d40a340458d8a00fc48e88e1001a21cc0228a7f04dd011603c86c5007e247400288e1001a21cc04f81bd030e000c04c805f119e00442bc403f807e185406e8c05007e18544398047115a00c447b87f9008a255a023c03f12da2b1c06e4045837625b201fc04510e6238448f803e808b00fc0c581be807f06fc0dc88e100fe0d8c1c786d90dae242c01f804510e61ea44ba84e7009a255c28784ad0c4e131a022c8e100620ce40e488f707720a1c0638ac2807f06e403f86d1071e05e40ca8363037e23840e58873008e23dc19981a901de03e40fd813112ae1ba401f80ff0089011e485806711c2011c4ab84ad0362177c1a74047804606043c289a301ce1e1c06682eb09ce00fc0748a39022603641d183b50336011c0ab41cb837201fc36c81bf00620ce40e480690af207ec0988bf90dd2044420b41af887a06ba0dfc1df115906e6470802304be23840dc86b5044206fc0e0c91f10e506fe0dc86b5031608820ddc58500c106e633a81b9119e14c436d866909e506e635b86750a3e1b6a0d1c0110351066609288ce80eb01d43ea4191915a05ee313895682df072c5bc41518182038c195412f825e0ca208cc6ad0706092c000825b0b8e14fc40f410f91ee24c442686ad0eb6311429f814f103e296a004c0bd023e0022085c24902760d6a077c0f90182050a062c1fb02ad02ee00680b1838e015a044c2fd05f6201202ec0d9024a034c0bd80908067239c01887e11165009e07c8127082d00261218358800b19e400281b912dd001633c83e7000a0a2400480330d3a149c006848b07d201a401380890b2e013450b88ad00ba031c058405d8a4e003424583e900d2009c026802f0112165c50b88ad043216fc164867500ba130425f8663069a194430b834103ce027410e88f68163165c164800d091600bc32780b1131e1e9c24486ef0746046447b40b1844e0c2c47b81e70289022633c87f312ea013450b8191115900ce1f38089051100261f382890012042c0198089850a2382019c2c90a4e19e4006859709162134485806907d20ea439780c51626009c24488ad03a21e8c3d281990e82278c3c18957011209cc13a826114e602ec26581f701621232004c3e7051218442938679051e2134470890b005e00cc1d486b10e5e0bac03483e90f361a7456380270b7e22b4035803501de16e415d88f707d614fc3d1882913461d040034005800a301424540058012043c002880d0cea26a4256849f02de19cc03282bf0cce07e427f410f91c2043c031c06312ad043e47083e703ba06ea004c6750cf20a3c426893111c2242c397802f05d60ea435884e304de255c0d18b41095a2ca411c87a30f5a031c068874113c6143c26180890692002413985070856054412a826b0ab611dc08741bb82de10f415f849883730f9c119869c836307ec0618158835f07ec06189cc832703040c941ab81b2050a088c11d0222025a0d4c0c101f2055a0d3c33103c105be0ea816f0ce5042633a8b7c81ef085c0358109048a03dc2cd8607064d069606181fb13ad067e039816c833b193c0a084c0804307d40108bac832f05241b0419381c6050a0c6c64f028212fa03dc24900f6021409f835e82df06340b7414d887a131c26c85690ade05aa027c14d009d05260a68148828f05340a3416d82da0c020b4c169060105ae0b5830080f301e418041878a5e0c020c2c52d060101ce039830080eb01d418040e181c20c020c1c1bb060105fe29a830082fb) (ReplayFast.packedGroup 6 0x25dc05d8001000e003c1318014801f25dc0038001007600ac007403b800e00ec00040459362003a020c0150072000201fc06b0c7e2a8a01dc9b1002900e613387f2806b1734020402b8b2e0052014c0b30d41009633e867f04f1004e3f98000800f001c002c0050001001e4be8013000217440034003818202f400180e3025e0d8200bc00d1139004e05d82528017218c0e386a4800b001400c40078d3a059400b8266800b165c44e4003817a064a000c1bf000a000c4b788e1000203b40c58872800b25b44708005037e001c0188873004625d402686270501001e0038005037e238448e800d10e60cdc005800312de25b4043845d043e0e8c1d483bd1215001e00281bf11c200a448e40058016000c4b788e1000223dc003800510e6011434440058026002c47b80250009004e00380130015001e00588f7000a2384174800312de1a9c0008389004606fc116802b10e61a244ba87a90f0a263c27389a30e82278c40c8957000e2adc4858507038a013409a83a3039900ae0058025800625bc47080010712046a002c00312de23840008389004624c4426891d0d3a05dc0028291103e18dc608400b8002000c0df8025005624741998127005e009c00580770dd2013c09880bd035100be07c8127066600c406081b70d8e086c50e832903fe0be40d481fb020500ae01281bf005625b4001896f11c2003443983370b0a087c0a281e7047e242c07183bc805700940df88e100530034439833700d62ee401480f701021f5406f809c805300d401b87d4804b2384011869d009a036401288730f52139c0d78956804b23dc0148025123a049c0df800312de238400083890672035c22b806b1546013c05f80bd01fa02a40ab8131020900a64708025037e008c4b689750b7e01340148873035e0a02014c91d00ee0ce422b83ff00d600e405f82190fa9009647082e9037e08b4001896f00020e240118931109a0034439802512da09742c2898f0f2a1a7406c84df00e200ac08c80c701960344485806b03fa02f40e9831b144e03941d181230ade00a407f8162804b06fc012802b91c20034439800312de0ba40008389126221344b68a9704ba06ec4c7879512ae137c50180a1019603440f5871f0e361c3440f87ad0b76240438a402591c20034439800312de0ba40df822d00020e240118931109a25b412e8585131e1e5434e80d909be01c408c80c701960344485806b03fa02f40e9831b144e03941d18123028603fc014401781f60692000c001002e06fc012802b123a00c40ae402b804a06fc00b800111c20034397802b10e5009600081bf004a00c44398017010e1cbc273817a804b06fc00088e1123a003443981bd066e007a00bc00111c2005c0df802500620702012c1bf002e0004470891d001a017c43940178002030447081bf002e2474006814110e606f43278115013a043401f40178182049c0e180f90666105c374813102ae04cc008c66b01a616841174001805e23dc000891b10e5000600088f7002206fc00b8183004900be00888f7000200bc439814111c2000c4b786a7070e008c4b6803b1026207c4f1878f1332031c1408345010e12b42df83470ba901164c7881900772384001896f070e0a2a017c1bd002223dc0008013002e009619c801f8c9e2b0a00bc8e1000625bc498884d123a0ebc22e80048027238447b82e9000625bc456813912d9004647b801110e6246c43988e1001a24740a081c3024e008c2bc81fb176e255a008c0110ed6007a008c96d000223dc008876b115a2474001896f0c9e050408a8af9068e06340de88e1070e008c498884d059217f400b88090b0a1a740fb890b01b216fc0308025040e0e8c10a808b002603ac2208576803f062c45640118306193c4b688e10e7a014c4564005805e045c4ba4001800223843d48975123e138c50b804d10e6255c03088ac8003000c000800507ce1a144708005001a21cc3278141022a004448581bd000225b401d801f0182011401fc3370a46171200fc8f7074a007a01dc96d11c2003443981bd074603c42bb801f0202043404b80af02460c7c095401f91c20bac017800d000625bc498884d11ee1d6c0ba804d029d00464708005001a21cc0de814100210016000891d003e049c01d8873000a23dc470896d0f3625d43d48a1709ce064201dc91d12da007c4708055008900463278af9022a00ea002c87312da238418681371296255c25682bf0b1627840a6400191c2000c4b7802312622134002800d005e21cc0de81410c9e06342bc857f022a2be429d84790076242c17586ad007e000447b80110752192434e882913c61eb43c7879f07da0fac18183b70692028c14c8235008d00464708011119e03040a18125026e25b2000c8e1000a003443981bd0282193c08a8af90076242c1d28000807f000c4b788e1000a003443981bd0282193c08a8af90076242c35682eb0af214ec2bf802f07ce008c498884d0746063c00088f7007e19240b9869d1052278c14b87ad0f3e285c1f683eb076e028c023c1a105a500fe0c781bd0022043404b8073015e1d7c0b44001800625bc4708005001a21cc0de81410c9e045457c803b12161ab4175802f126221341868001021e13f41f6824704960edc160403b80f609240b58171027a01d2009c5c701b215e42bf81430022128c0cc400591c2))) (q (q (ReplayFast.packedGroup 5 0xfe4020803d0d0e170419e826c805b009c00d8003099a001c0938221005a105c37482d9026204cc0ab867701b100b600381270006149c02181108057009c00d8003000e049c12980310392149c2bc813103f600fa014c12702de044401440278036000c2668007024e0134020802b018206a40778131004e00cc15a803b0d8e010c04b4027800e049c00184cd005606a409880ef0036072401382ab012e02d4016403386522f7c193402d8a4e15fa015c007024e000c266804d0082000401a838f174e0654008802b0442149c33a806700660f64016895b0d8e0cf401ec0ff035500ce00184cd000e00ac093804d0082000444e820311b900b62668041007a00b2015c007024e000c266804d008200d40ca801b04a6072420b81ed0a4e01a4015857f020a025c09482ab08920f7c0a14029899a049c20980330266050c2b58a5e8037000c2668007024e000400d801506720ccc0148035071e0fd42028ba70442149c33a80670022099c136803d867a036402382ff08fa15fa014c003000e006c00081270672094c19983e7008a099c014401b800613340038127003603e40d481a301de0104098804b006a101401d82210bbe01f423e803c8077149c00140358006001c09384cd039d006e19f8003000e012c000801b099a049c06c81cf06c60e3c5d3803511f60cf4468403585e200d4110801911ca17bc545401b800e00ec001804b099a049c0a182210a4e006c2ef807c8097000c2668007024e06540e7403b800e000c266812707ea073a01ac20d067a08da008c0350001000e0038127000600ec07c8333005e009c3748131026600440d440458b9a0052020c0c3018900ee02080028067104c20881b7062100b61ec895a800700140168003000e049c34181a901aa0112001c001000600b40fd81650ba207ec35084e712b500b60018229020e0a340004003800e00040f1800304a600cc47e40038006012c42f4003805a078c0038127009e227c001803a809f001c01681e3009e014c00188fa80a71cf400188d0809f00b402788e507820002027c00703c6049c39e803b11a1013600081e3009a001a016c1e3000200b41278862805b001c000804d009e07240938053026623ec19a81a9004e19ac069802d014e024c11240538392049c09880db082e0cd447d404f8392049c2cb88d1066a009c01680db0b0a0894098866b0351013607c82670e91012e431873d10ed011e06c80d3024a050a022c6570cd2034c0b08b4a8007049c0e4833501f2105c20980c1009e07b405e82f514a6000c0d180f3029100ee0a081c30c9e0cd40c6857f08920482015c0ad0359003e2cb8044800f) (ReplayFast.packedGroup 4 0x79c0f482090b5616a421b80b7139a28ec29d815f0ac900560028001001e006413180190b2e060c00f889c801f0044120800512ea08da006c001001a009c00740139756000a007c00d002a239a006c6750016001406e8189032a042426680511622008c36e8013167d002e0068001000a000c0058017001e239a00bc5d101ba133447285f90b9e2004055861901de0762007c8e50ba207c42e7864510020a7c2af86a480170034000800511ca0044005889d006200e2006c001001a00542e8809b0b2e25e2006c0010046000c00685970032253c43b400d801e0e1400680050022133406e800101b2000c00a822d0b2e19d400b85ef0db6054c0248047024a03e408e815900ba10f40aa40178cea133406c86a509c6256c32684ad00ca10f447d849f05d200740fc8021034e10ac0488b85024a054a00ac2570001003e00280dd099a05e40bf8788801b26a40004005802e000c002800d09d2015a002c005002a005c0028001001e098a00bc001000a005c001891f11a9005e00a8869045a00943f94005800a006c00b88a2803700140368002800b006c002402980221a72013c7e111cd006e0008007800e099400085d117461a743268164800f174413440038002001c0938003099a006c0138015005200ac0ca838f174e041c01686c7005e)) (q (ReplayFast.packedGroup 2 0xc12b886280070034362800b000a000412b889d00ee000c5d380fd038a03d437881b30012090c04482fd06ae00dc0a4860f00b5000e0068001000600140058257113a00642fb80110062099c4688077106614441f383770d5a29e43a288131032207427189a70ef21f6c46e806b018601842c187f1041e) (ReplayFast.packedGroup 0 0x433c80288003000c05880008007008c00980018002001c0008015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2194559 : (runProg 6 (evenMask 217) (s2194559,get4 s2194559 0) p2194559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h90 h100 h106 h108 h114 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2194559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,Z902,Z1642,Z2770⟩,⟨⟨(R Z298 u69 69),(R Z3962 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1109,(R u101 Z1937 101),(R u57 Z3010 57)⟩,⟨⟨Z540,Z4050,Z540,Z540⟩,(R Z1309 u28 28),(R u101 Z2316 101),Z3260⟩,⟨(R u71 Z739 71),Z1515,Z2488,Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u37 (R u1 Z1678 1) 37),Z2813⟩,⟨⟨(R u7 Z341 7),Z3983,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),(R Z2032 u36 36),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z593,(R Z4075 u120 120),Z593,Z593⟩,Z1381,(R u106 Z2362 106),Z3322⟩,⟨Z773,(R Z1551 u90 90),Z2594,Z3613⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,Z1009,(R u100 Z1845 100),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4007,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,(R (R u106 Z2166 106) u108 108),(R u121 Z3149 121)⟩,⟨⟨Z637,Z4102,Z637,Z637⟩,(R (R Z1446 u90 90) u124 124),Z2389,Z3390⟩,⟨Z799,Z1581,Z2648,Z3666⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3941,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1060,(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z484 106),(R (R Z4028 u90 90) u114 114),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1225,(R Z2221 u108 108),Z3208⟩,⟨⟨Z683,(R Z4147 u114 114),Z683,Z683⟩,Z1499,Z2448,Z3488⟩,⟨(R u65 Z851 65),Z1603,(R u101 Z2732 101),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z1646,Z2776⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3967,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1121,Z1958,(R u57 Z3014 57)⟩,⟨⟨Z550,Z4058,Z550,Z550⟩,(R Z1313 u58 58),Z2332,Z3293⟩,⟨(R u71 Z746 71),Z1519,(R u121 Z2525 121),Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,Z966,(R u101 (R u65 Z1704 65) 101),Z2850⟩,⟨⟨(R u71 Z362 71),Z3991,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1163 71),(R Z2061 u120 120),(R u57 Z3110 57)⟩,⟨⟨(R Z597 u108 108),Z4083,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1389,(R u106 Z2368 106),Z3328⟩,⟨Z778,Z1557,Z2616,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3924,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,(R u100 Z1857 100),(R u57 Z2922 57)⟩,⟨⟨Z443,Z4012,Z443,Z443⟩,Z1197,Z2170,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),(R Z4121 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1469,Z2414,Z3425⟩,⟨Z803,Z1585,Z2654,Z3690⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3945,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1076,(R u101 Z1899 101),(R u121 Z2940 121)⟩,⟨⟨Z503,(R Z4033 u90 90),Z503,Z503⟩,(R u57 Z1239 57),(R u60 Z2242 60),(R Z3232 u64 64)⟩,⟨⟨Z700,Z4152,Z700,Z700⟩,Z1503,Z2464,Z3505⟩,⟨Z866,(R Z1627 u28 28),(R u101 Z2742 101),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z938,Z1654,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 Z327 71),(R Z3974 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R u121 Z3038 121)⟩,⟨⟨(R Z567 u28 28),Z4063,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1358,Z2345,(R (R Z3311 u120 120) u124 124)⟩,⟨Z758,Z1534,Z2542,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3902,(R u65 Z65 65),(R u65 Z65 65)⟩,Z974,(R u100 Z1751 100),Z2860⟩,⟨⟨(R u71 Z368 71),(R Z3995 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R u121 (R u106 Z2100 106) 121),(R u57 Z3118 57)⟩,⟨⟨Z609,(R Z4091 u114 114),Z609,Z609⟩,Z1393,(R u106 Z2372 106),Z3337⟩,⟨Z788,Z1562,Z2640,Z3635⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,Z1023,(R (R u100 Z1869 100) u108 108),(R u57 Z2927 57)⟩,⟨⟨Z457,(R Z4017 u90 90),Z457,Z457⟩,Z1203,Z2177,Z3193⟩,⟨⟨Z657,Z4129,Z657,Z657⟩,Z1487,Z2432,Z3445⟩,⟨Z811,Z1590,(R u60 Z2662 60),Z3742⟩⟩,⟨⟨⟨Z285,Z3953,Z285,Z285⟩,Z1099,(R u37 Z1913 37),(R u121 Z2944 121)⟩,⟨⟨Z520,Z4040,Z520,Z520⟩,(R u57 Z1248 57),(R u37 Z2291 37),(R Z3236 u64 64)⟩,⟨⟨Z704,(R Z4157 u114 114),Z704,Z704⟩,Z1507,Z2475,Z3519⟩,⟨Z877,(R (R Z1631 u28 28) u64 64),Z2755,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,Z1658,Z2806⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,(R u7 Z1132 7),(R u101 (R u71 Z2000 71) 101),(R u60 Z3060 60)⟩,⟨⟨Z575,Z4071,Z575,Z575⟩,(R Z1364 u28 28),(R u106 Z2356 106),Z3318⟩,⟨Z768,Z1541,Z2564,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z996 u28 28),(R Z1787 u36 36),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4000,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,(R u106 Z2152 106),(R u121 Z3138 121)⟩,⟨⟨Z626,(R Z4095 u120 120),Z626,Z626⟩,Z1437,Z2379,Z3382⟩,⟨Z795,Z1566,Z2644,Z3649⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,(R Z1049 u5 5),(R u37 Z1885 37),(R u121 Z2932 121)⟩,⟨⟨(R u106 Z473 106),(R Z4023 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,Z1213,(R Z2217 u108 108),Z3204⟩,⟨⟨Z678,Z4142,Z678,Z678⟩,Z1495,Z2439,Z3454⟩,⟨(R u65 Z840 65),Z1595,(R u37 Z2703 37),Z3759⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,Z1103,(R u101 Z1932 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z526,Z4045,Z526,Z526⟩,(R u121 Z1277 121),(R u101 Z2307 101),Z3256⟩,⟨⟨(R u7 Z716 7),(R Z4163 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1511,(R Z2484 u108 108),Z3527⟩,⟨Z882,Z1635,Z2766,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z912 u90 90) u114 114),Z1643,Z2771⟩,⟨⟨(R u7 Z304 7),Z3963,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1112,(R u101 Z1939 101),(R u57 Z3011 57)⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2317 101),Z3261⟩,⟨(R u71 Z740 71),Z1516,(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,Z958,(R u101 (R u65 Z1692 65) 101),Z2829⟩,⟨⟨(R u7 Z342 7),Z3984,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),(R u100 Z2048 100),(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R Z594 u108 108),Z4077,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1384,Z2365,Z3324⟩,⟨Z774,Z1553,Z2598,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3918,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,(R u100 Z1848 100),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4009,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1193,(R (R u106 Z2167 106) u108 108),(R u121 Z3150 121)⟩,⟨⟨Z641,Z4117,Z641,Z641⟩,Z1447,Z2404,Z3397⟩,⟨Z800,Z1582,(R u60 Z2649 60),Z3668⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3942 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1064,(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨(R Z487 u90 90),(R Z4029 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1231 u120 120),(R u60 Z2229 60),Z3209⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,Z1500,(R Z2458 u64 64),Z3500⟩,⟨(R u65 Z856 65),Z1604,(R u101 Z2734 101),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1651,Z2788⟩,⟨⟨(R u71 Z319 71),Z3970,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1123,(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z553,(R Z4059 u114 114),Z553,Z553⟩,(R (R Z1314 u28 28) u58 58),Z2339,Z3294⟩,⟨(R u71 Z748 71),Z1528,(R u121 Z2529 121),Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,Z1712,(R Z2853 u120 120)⟩,⟨⟨(R u71 Z365 71),Z3992,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R Z2086 u42 42),(R u57 Z3111 57)⟩,⟨⟨(R Z598 u108 108),Z4084,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1390,Z2369,Z3331⟩,⟨Z780,Z1558,Z2618,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1020,(R (R u100 Z1865 100) u108 108),(R u57 Z2923 57)⟩,⟨⟨Z446,(R Z4013 u120 120),Z446,Z446⟩,Z1199,Z2171,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4123,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1470,Z2418,Z3427⟩,⟨Z804,Z1586,(R u60 Z2656 60),Z3699⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3947,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1083,(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,(R u57 Z1242 57),(R u37 Z2278 37),(R Z3233 u64 64)⟩,⟨⟨Z701,(R Z4153 u114 114),Z701,Z701⟩,Z1504,Z2465,Z3508⟩,⟨Z869,(R (R Z1628 u28 28) u64 64),(R u101 Z2745 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,Z1655,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u71 Z328 71),Z3975,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R u121 Z3039 121)⟩,⟨⟨(R Z569 u28 28),Z4064,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1361,Z2349,(R (R Z3312 u120 120) u124 124)⟩,⟨Z761,Z1535,Z2554,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3903 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z977,(R u106 (R u100 Z1753 100) 106),Z2862⟩,⟨⟨(R u71 Z369 71),Z3997,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R Z620 u5 5),(R Z4092 u114 114),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1425,(R u106 Z2373 106),Z3339⟩,⟨Z790,Z1563,Z2641,Z3641⟩⟩,⟨⟨⟨Z152,(R Z3931 u120 120),Z152,Z152⟩,Z1028,(R (R u100 Z1870 100) u108 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z462 u42 42),(R Z4018 u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1205,Z2179,Z3198⟩,⟨⟨Z661,Z4131,Z661,Z661⟩,Z1489,Z2434,Z3446⟩,⟨(R u1 Z814 1),Z1591,(R u60 Z2665 60),Z3746⟩⟩,⟨⟨⟨Z287,(R Z3954 u114 114),Z287,Z287⟩,Z1100,(R u37 Z1914 37),(R u121 Z2945 121)⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,(R u57 Z1253 57),(R u37 Z2294 37),Z3245⟩,⟨⟨Z705,(R Z4158 u120 120),Z705,Z705⟩,Z1508,Z2476,Z3522⟩,⟨Z878,(R (R Z1632 u28 28) u64 64),Z2758,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,Z1659,Z2807⟩,⟨⟨(R u7 Z336 7),Z3980,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1135 7),Z2011,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,(R Z1365 u28 28),Z2358,Z3319⟩,⟨Z769,Z1542,(R Z2565 u58 58),Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1000,(R Z1788 u36 36),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4001,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1182,(R u106 Z2161 106),(R u121 Z3142 121)⟩,⟨⟨Z628,(R Z4096 u120 120),Z628,Z628⟩,(R (R Z1442 u90 90) u124 124),Z2382,Z3384⟩,⟨Z796,Z1568,Z2645,Z3661⟩⟩,⟨⟨⟨Z178,Z3938,Z178,Z178⟩,Z1051,(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121)⟩,⟨⟨Z477,(R Z4024 u90 90),Z477,Z477⟩,Z1219,(R Z2218 u108 108),Z3205⟩,⟨⟨Z679,(R Z4143 u120 120),Z679,Z679⟩,Z1496,Z2440,Z3455⟩,⟨(R u65 Z843 65),Z1597,(R u37 Z2710 37),Z3762⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3959,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1104,(R u101 Z1933 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z529,(R Z4046 u120 120),Z529,Z529⟩,(R u121 Z1279 121),(R u101 Z2310 101),Z3257⟩,⟨⟨(R u7 Z720 7),(R Z4164 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1512,Z2485,Z3528⟩,⟨Z884,Z1638,Z2767,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z915 u90 90) u114 114),Z1644,Z2773⟩,⟨⟨(R u7 Z305 7),Z3964,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1115,(R u101 Z1941 101),(R u57 Z3012 57)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,(R (R Z1311 u28 28) u58 58),Z2325,Z3262⟩,⟨(R u71 Z742 71),Z1517,(R u57 Z2493 57),Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,(R u101 (R u65 Z1698 65) 101),Z2843⟩,⟨⟨Z360,Z3986,Z360,Z360⟩,(R u7 Z1148 7),Z2052,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z595 u108 108),Z4078,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1386,(R u106 Z2366 106),Z3325⟩,⟨Z775,Z1554,Z2601,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1017,(R u100 Z1850 100),(R u57 Z2919 57)⟩,⟨⟨Z436,Z4010,Z436,Z436⟩,Z1195,(R u106 Z2168 106),Z3158⟩,⟨⟨Z644,Z4119,Z644,Z644⟩,Z1461,Z2409,Z3412⟩,⟨Z801,Z1583,Z2651,Z3670⟩⟩,⟨⟨⟨Z184,Z3943,Z184,Z184⟩,Z1067,(R u101 Z1896 101),(R u121 Z2938 121)⟩,⟨⟨Z493,(R (R Z4030 u90 90) u120 120),Z493,Z493⟩,(R Z1232 u120 120),Z2230,Z3210⟩,⟨⟨Z690,(R Z4149 u120 120),Z690,Z690⟩,Z1501,(R Z2459 u64 64),Z3501⟩,⟨Z859,Z1605,(R u101 Z2736 101),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,Z1652,Z2799⟩,⟨⟨(R u71 Z320 71),Z3972,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1124,(R u37 (R u7 Z1971 7) 37),(R u121 Z3036 121)⟩,⟨⟨Z559,Z4060,Z559,Z559⟩,Z1341,Z2343,Z3300⟩,⟨(R u71 Z749 71),Z1529,(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3898,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R (R Z1734 u36 36) u42 42),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z366 71),(R Z3993 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R u121 (R u106 Z2093 106) 121),(R u57 Z3112 57)⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1391,Z2370,Z3333⟩,⟨Z785,Z1559,Z2626,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3927 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1021,(R (R u100 Z1866 100) u108 108),(R u57 Z2924 57)⟩,⟨⟨Z452,Z4015,Z452,Z452⟩,Z1200,Z2174,(R Z3183 u58 58)⟩,⟨⟨Z652,(R Z4124 u120 120),Z652,Z652⟩,Z1474,Z2420,Z3433⟩,⟨Z805,Z1588,(R u60 Z2658 60),Z3716⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3950,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1085,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨Z514,Z4035,Z514,Z514⟩,(R u57 Z1244 57),(R u37 Z2281 37),(R Z3234 u64 64)⟩,⟨⟨Z702,(R (R Z4154 u114 114) u120 120),Z702,Z702⟩,Z1505,Z2470,Z3509⟩,⟨Z873,(R (R Z1629 u28 28) u64 64),Z2748,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,Z1656,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z330 71),(R Z3976 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z573,Z4066,Z573,Z573⟩,(R Z1362 u28 28),(R Z2350 u42 42),(R (R Z3315 u120 120) u124 124)⟩,⟨Z762,Z1536,(R Z2562 u58 58),Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3904 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z983,(R u106 Z1756 106),Z2865⟩,⟨⟨(R u71 Z370 71),Z3998,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R u121 Z2106 121),(R u121 Z3136 121)⟩,⟨⟨(R Z621 u5 5),Z4093,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1426,(R u106 Z2374 106),Z3341⟩,⟨Z791,Z1564,Z2642,Z3645⟩⟩,⟨⟨⟨Z153,(R Z3932 u120 120),Z153,Z153⟩,Z1032,(R u37 Z1875 37),(R u121 Z2930 121)⟩,⟨⟨Z467,(R Z4019 u90 90),Z467,Z467⟩,Z1209,Z2193,Z3200⟩,⟨⟨Z663,Z4140,Z663,Z663⟩,Z1490,Z2435,Z3449⟩,⟨(R u1 Z817 1),Z1592,(R u100 Z2683 100),Z3755⟩⟩,⟨⟨⟨Z290,Z3955,Z290,Z290⟩,Z1101,(R u37 Z1915 37),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z523,Z4043,Z523,Z523⟩,(R u121 Z1274 121),(R u37 Z2296 37),Z3247⟩,⟨⟨(R u7 Z707 7),Z4160,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1509,(R Z2482 u108 108),Z3524⟩,⟨Z879,Z1633,Z2762,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u37 (R u1 Z1666 1) 37),Z2808⟩,⟨⟨(R u7 Z339 7),(R Z3981 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1139 7),Z2025,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z583,(R Z4073 u114 114),Z583,Z583⟩,(R Z1366 u28 28),Z2359,Z3320⟩,⟨Z770,Z1546,(R Z2566 u58 58),Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1004,(R u100 Z1799 100),Z2882⟩,⟨⟨(R u1 Z398 1),Z4002,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R (R u106 Z2164 106) u108 108),(R u121 Z3143 121)⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,(R (R Z1443 u90 90) u124 124),Z2383,Z3385⟩,⟨Z797,Z1569,Z2646,Z3663⟩⟩,⟨⟨⟨Z179,Z3939,Z179,Z179⟩,Z1054,(R u101 Z1889 101),(R u121 Z2934 121)⟩,⟨⟨(R u106 Z479 106),(R Z4026 u90 90),(R u106 Z479 106),(R u106 Z479 106)⟩,Z1220,(R Z2219 u108 108),Z3206⟩,⟨⟨Z680,Z4145,Z680,Z680⟩,Z1497,Z2442,Z3456⟩,⟨(R u65 Z845 65),Z1598,(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3960,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1106,(R u101 Z1934 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z535,Z4048,Z535,Z535⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3258⟩,⟨⟨(R u71 Z733 71),Z4167,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1513,(R Z2486 u108 108),Z3530⟩,⟨Z887,Z1639,Z2768,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z916 u90 90) u114 114),Z1645,Z2774⟩,⟨⟨(R u7 Z306 7),Z3965,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1117,Z1957,(R u57 Z3013 57)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R (R Z1312 u28 28) u58 58),Z2329,Z3263⟩,⟨(R u71 Z745 71),Z1518,Z2511,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,Z964,(R u101 (R u65 Z1703 65) 101),Z2845⟩,⟨⟨(R u71 Z361 71),Z3989,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1158 71),(R u100 Z2055 100),(R u57 Z3106 57)⟩,⟨⟨(R Z596 u108 108),Z4082,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1388,(R u106 Z2367 106),Z3327⟩,⟨Z777,Z1556,Z2615,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1018,(R u100 Z1856 100),(R u57 Z2920 57)⟩,⟨⟨Z440,(R Z4011 u114 114),Z440,Z440⟩,Z1196,(R (R u106 Z2169 106) u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z646 u69 69),(R Z4120 u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1467,Z2411,Z3424⟩,⟨Z802,Z1584,(R u60 Z2652 60),Z3679⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3944,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1072 u69 69),(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z499,(R Z4032 u90 90),Z499,Z499⟩,Z1235,(R u60 Z2233 60),Z3211⟩,⟨⟨Z699,Z4151,Z699,Z699⟩,Z1502,(R Z2461 u64 64),Z3503⟩,⟨Z864,Z1606,(R u101 Z2740 101),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z1653,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u71 Z321 71),Z3973,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u121 Z3037 121)⟩,⟨⟨Z564,(R Z4061 u120 120),Z564,Z564⟩,Z1355,Z2344,Z3306⟩,⟨(R u71 Z751 71),Z1530,(R Z2537 u114 114),Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,(R u106 (R u100 Z1749 100) 106),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3994,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R u121 (R u106 Z2096 106) 121),(R u57 Z3116 57)⟩,⟨⟨Z605,Z4090,Z605,Z605⟩,Z1392,Z2371,Z3335⟩,⟨Z787,Z1560,Z2636,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3928 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1022,(R (R u100 Z1868 100) u108 108),(R u57 Z2925 57)⟩,⟨⟨Z454,Z4016,Z454,Z454⟩,Z1202,Z2175,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z656,(R Z4125 u120 120),Z656,Z656⟩,Z1485,Z2430,Z3443⟩,⟨Z808,Z1589,Z2660,Z3722⟩⟩,⟨⟨⟨Z284,Z3952,Z284,Z284⟩,Z1097,(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨Z515,Z4037,Z515,Z515⟩,(R u57 Z1245 57),(R u37 Z2285 37),(R Z3235 u64 64)⟩,⟨⟨Z703,(R Z4156 u114 114),Z703,Z703⟩,Z1506,Z2471,Z3512⟩,⟨Z875,(R Z1630 u64 64),Z2753,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,Z1657,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3978,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,(R u101 (R u71 Z1999 71) 101),(R u121 Z3041 121)⟩,⟨⟨Z574,Z4069,Z574,Z574⟩,(R Z1363 u28 28),(R Z2351 u42 42),Z3317⟩,⟨Z764,Z1540,(R Z2563 u58 58),Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3906,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z992 u28 28),Z1765,Z2872⟩,⟨⟨Z386,(R Z3999 u90 90),Z386,Z386⟩,(R u71 Z1175 71),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨(R Z625 u5 5),Z4094,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1428,Z2375,Z3380⟩,⟨Z794,Z1565,Z2643,Z3647⟩⟩,⟨⟨⟨Z155,Z3935,Z155,Z155⟩,(R Z1046 u5 5),(R u37 Z1876 37),(R u121 Z2931 121)⟩,⟨⟨(R u106 Z470 106),(R Z4021 u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,Z1210,Z2195,Z3202⟩,⟨⟨Z673,(R Z4141 u114 114),Z673,Z673⟩,Z1494,Z2436,Z3452⟩,⟨(R u1 Z823 1),Z1594,Z2700,Z3756⟩⟩,⟨⟨⟨Z291,(R Z3956 u120 120),Z291,Z291⟩,Z1102,Z1931,Z2999⟩,⟨⟨Z525,(R Z4044 u114 114),Z525,Z525⟩,(R u121 Z1276 121),(R u101 Z2304 101),Z3251⟩,⟨⟨(R u7 Z710 7),Z4161,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1510,(R Z2483 u108 108),Z3525⟩,⟨Z881,Z1634,Z2764,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,Z952,(R u37 (R u1 Z1672 1) 37),Z2811⟩,⟨⟨(R u7 Z340 7),Z3982,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1141 7),Z2031,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z584,Z4074,Z584,Z584⟩,Z1373,(R u106 Z2361 106),Z3321⟩,⟨Z772,(R Z1547 u90 90),(R Z2567 u58 58),Z3596⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,Z1007,Z1817,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4004,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1187,(R (R u106 Z2165 106) u108 108),(R u121 Z3144 121)⟩,⟨⟨Z635,Z4100,Z635,Z635⟩,(R (R Z1444 u90 90) u124 124),Z2388,Z3388⟩,⟨Z798,Z1580,Z2647,Z3665⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,Z1058,(R u101 Z1890 101),(R u121 Z2935 121)⟩,⟨⟨(R u106 Z481 106),(R Z4027 u90 90),(R u106 Z481 106),(R u106 Z481 106)⟩,Z1222,(R Z2220 u108 108),Z3207⟩,⟨⟨Z682,Z4146,Z682,Z682⟩,Z1498,Z2446,Z3469⟩,⟨(R u65 Z849 65),Z1600,(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3961,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1107,(R u101 Z1936 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z538,Z4049,Z538,Z538⟩,(R Z1282 u90 90),(R u101 Z2313 101),Z3259⟩,⟨(R u71 Z736 71),Z1514,(R Z2487 u108 108),Z3531⟩,⟨Z891,Z1641,Z2769,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2194559 ok2194559)
