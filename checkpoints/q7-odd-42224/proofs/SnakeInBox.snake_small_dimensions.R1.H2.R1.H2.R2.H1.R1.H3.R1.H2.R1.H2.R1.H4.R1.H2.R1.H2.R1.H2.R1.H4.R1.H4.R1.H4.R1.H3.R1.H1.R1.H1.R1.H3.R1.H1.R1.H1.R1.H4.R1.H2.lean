import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2295635 : Store4 := (node (node (node (node (node (lf 286739) (lf 102816082665643) (lf 68725987057693) (lf 3342675)) (node (lf 1812127763) (lf 1387139475112755220) (lf 7449960491) (lf 100067638165556)) (node (lf 88520954929289) (lf 69823350956063) (lf 8523833403) (lf 88520954929289)) (node (lf 106113677910169) (lf 15906480325) (lf 3408153) (lf 106113677910169))) (node (node (lf 10000375941) (lf 3154468903) (lf 121510330736797) (lf 3490145)) (node (lf 29139004465157) (lf 104465887019174) (lf 8389501005) (lf 29139004465157)) (node (lf 837756402579759250) (lf 105015911309487) (lf 17249050845) (lf 837756402579759250)) (node (lf 8265006124671624741008) (lf 14430150867) (lf 3227943) (lf 8265006124671624741008))) (node (node (lf 1155085) (lf 4362477615) (lf 1008928926708973726) (lf 3441009)) (node (lf 117108525670533) (lf 12953542837) (lf 16040935598) (lf 117108525670533)) (node (lf 1302559) (lf 141300197744817) (lf 141304359002305) (lf 1302559)) (node (lf 3557138469) (lf 5839151175) (lf 3408183) (lf 3557138469))) (node (node (lf 1433759) (lf 3557187603) (lf 15772442787) (lf 3506557)) (node (lf 100615985504407) (lf 12148121757) (lf 1859795) (lf 100615985504407)) (node (lf 18144022470681) (lf 1613961) (lf 3383707) (lf 18144022470681)) (node (lf 12282290339) (lf 6376087579) (lf 3522881) (lf 12282290339)))) (node (node (node (lf 1335443) (lf 1417261) (lf 105180088500219139439820828) (lf 3473749)) (node (lf 12013756563) (lf 34638441930803) (lf 16846282987) (lf 105565330604086)) (node (lf 84122707067016) (lf 69823216705583) (lf 16980599019) (lf 84122707067016)) (node (lf 106113677893785) (lf 6510223437) (lf 3244315) (lf 106113677893785))) (node (node (lf 7231862348606289805445) (lf 7449600047) (lf 69825498701911) (lf 3424613)) (node (lf 86321931657363) (lf 855784546461073558) (lf 68726792233005) (lf 86321931657363)) (node (lf 1286173) (lf 140200551833759) (lf 14093884496544902529086) (lf 1286173)) (node (lf 2886000675) (lf 14430134419) (lf 3391789) (lf 2886000675))) (node (node (lf 42334217805837) (lf 4362477585) (lf 6510338081) (lf 3391859)) (node (lf 7822122132367603810436) (lf 12550840493) (lf 202317522370640) (lf 7822122132367603810436)) (node (lf 4228112411) (lf 5704884293) (lf 3162371) (lf 4228112411)) (node (lf 11611185315) (lf 118211594469526) (lf 3391803) (lf 11611185315))) (node (node (lf 3288473613) (lf 12282405043) (lf 23891640356) (lf 3408255)) (node (lf 118209782145171) (lf 864793395117523100) (lf 8523800663) (lf 118209782145171)) (node (lf 35736342732825) (lf 1925325) (lf 3178765) (lf 35736342732825)) (node (lf 1368229) (lf 16846151899) (lf 3211591) (lf 1368229)))) (node (node (node (lf 2483101701) (lf 59926672416781) (lf 121510733455517) (lf 3227993)) (node (lf 29138736029715) (lf 34638307581975) (lf 1941613) (lf 1736788)) (node (lf 32437673631771) (lf 96114251522628260181950494) (lf 17114816699) (lf 32437673631771)) (node (lf 123708011454621) (lf 15101206673) (lf 3391773) (lf 123708011454621))) (node (node (lf 9731907717) (lf 12819226795) (lf 12913288357382577635358) (lf 3408231)) (node (lf 117110136283283) (lf 35737953542169) (lf 138554371571884) (lf 117110136283283)) (node (lf 10478164980977407000588) (lf 35738356228145) (lf 141304358756543) (lf 10478164980977407000588)) (node (lf 11476983971) (lf 12544200348022960848916) (lf 3178801) (lf 11476983971))) (node (node (lf 95118293082253) (lf 12953460909) (lf 123710025212065) (lf 3449251)) (node (lf 30238650343447) (lf 16980074669) (lf 1007735) (lf 30238650343447)) (node (lf 12819112095) (lf 14295801989) (lf 3285391) (lf 12819112095)) (node (lf 12148056197) (lf 6510272537) (lf 3277119) (lf 12148056197))) (node (node (lf 11879587985) (lf 12550856883) (lf 7449665575) (lf 98966247473176)) (node (lf 963870386419859607) (lf 35738356244535) (lf 7986667575) (lf 963870386419859607)) (node (lf 53330676293661) (lf 5436448837) (lf 3211535) (lf 53330676293661)) (node (lf 96768164659336) (lf 53332555816989) (lf 3195211) (lf 96768164659336)))) (node (node (node (lf 2483200005) (lf 8707655931444491223180) (lf 139103322218701) (lf 3293535)) (node (lf 29139004497941) (lf 93696104730988573316399126) (lf 68726792478765) (lf 2080894)) (node (lf 10404369013426501148690) (lf 106115691372703) (lf 208915598884956) (lf 10404369013426501148690)) (node (lf 123708011454609) (lf 5704933395) (lf 3522845) (lf 123708011454609))) (node (node (lf 10268844169) (lf 16040583343) (lf 123710025162911) (lf 3359083)) (node (lf 99516071190661) (lf 11585104751532957909018) (lf 1040495) (lf 99516071190661)) (node (lf 10805813397) (lf 1441187619047604256) (lf 1153061709118423230) (lf 10805813397)) (node (lf 29140078338083) (lf 117112082825364) (lf 3473717) (lf 29140078338083))) (node (node (lf 918828892453707908) (lf 1466419) (lf 1013431976714698912) (lf 3391869)) (node (lf 47832447049751) (lf 16980123829) (lf 1007667) (lf 47832447049751)) (node (lf 12819095703) (lf 1753287) (lf 3416479) (lf 12819095703)) (node (lf 3691307043) (lf 1794139) (lf 3408193) (lf 3691307043))) (node (node (lf 1204243) (lf 31339638464533) (lf 196820500791334) (lf 1277980)) (node (lf 2214797333) (lf 35738356211759) (lf 8389615707) (lf 2214797333)) (node (lf 87046200935750735069642768) (lf 5167947789) (lf 3326223) (lf 87046200935750735069642768)) (node (lf 58827831894059) (lf 68725987057749) (lf 3178833) (lf 58827831894059))))) (node (node (node (node (lf 141839281831940) (lf 129204361715875) (lf 68725718556749) (lf 3375445)) (node (lf 10134659219) (lf 12148056213) (lf 13355992209000642732074) (lf 105565196386356)) (node (lf 88520954912905) (lf 34638576148527) (lf 8255266875) (lf 88520954912905)) (node (lf 123705863954585) (lf 15906611405) (lf 3424537) (lf 123705863954585))) (node (node (lf 11074183301) (lf 4228243499) (lf 139103053717661) (lf 3514795)) (node (lf 46732801187861) (lf 104465887019158) (lf 8389500973) (lf 46732801187861)) (node (lf 981871590655615122) (lf 140200551866551) (lf 1153060609606910172) (lf 981871590655615122)) (node (lf 1335331) (lf 14698586323) (lf 3195179) (lf 1335331))) (node (node (lf 24740957921293) (lf 35737416605713) (lf 1144037465621479582) (lf 3457393)) (node (lf 117110136348821) (lf 12953542829) (lf 7449976913) (lf 117110136348821)) (node (lf 2214846491) (lf 17248559265) (lf 141304358772929) (lf 2214846491)) (node (lf 3020201989) (lf 103367511432038389123694614) (lf 3473719) (lf 3020201989))) (node (node (lf 11678236816) (lf 3959873587) (lf 15705333922) (lf 3539325)) (node (lf 118208171548823) (lf 16980025517) (lf 1728691) (lf 118208171548823)) (node (lf 35736342749213) (lf 114362498449544) (lf 3178761) (lf 35736342749213)) (node (lf 12282355879) (lf 8255135771) (lf 3547567) (lf 12282355879)))) (node (node (node (lf 10872832132) (lf 26941055131685) (lf 123709890978005) (lf 3490133)) (node (lf 7748434236364146507923) (lf 34638441930775) (lf 16040943787) (lf 1490998)) (node (lf 87971199107208) (lf 69823216705567) (lf 16980599003) (lf 87971199107208)) (node (lf 123705863938201) (lf 6510223377) (lf 3277083) (lf 123705863938201))) (node (node (lf 1122313) (lf 91277957943850287122169894) (lf 69825498701855) (lf 3457381)) (node (lf 99516071190675) (lf 35737953558581) (lf 139104127639725) (lf 99516071190675)) (node (lf 10477894764999764770828) (lf 7084410014100092207262) (lf 14093884496544902398014) (lf 10477894764999764770828)) (node (lf 10699336765825203077155) (lf 14698569875) (lf 3457325) (lf 10699336765825203077155))) (node (node (lf 9887797112474236461060) (lf 11215908654132681342992) (lf 6510321745) (lf 3424627)) (node (lf 1237015) (lf 12550840477) (lf 202317522370608) (lf 1237015)) (node (lf 6375596059) (lf 5704818693) (lf 3195139) (lf 6375596059)) (node (lf 12148056227) (lf 122060220711062) (lf 3440955) (lf 12148056227))) (node (node (lf 3288604689) (lf 12550840499) (lf 23891312676) (lf 3441023)) (node (lf 118209782210711) (lf 1135012671697289372) (lf 8523800631) (lf 118209782210711)) (node (lf 53328528777241) (lf 1925339) (lf 3195149) (lf 53328528777241)) (node (lf 11879637129) (lf 9224371956933029675162) (lf 3227975) (lf 11879637129)))) (node (node (node (lf 4630585349) (lf 11068532859376786292772) (lf 123709890928845) (lf 3490139)) (node (lf 29139004465171) (lf 93696104730989123407855654) (lf 893035) (lf 1753174)) (node (lf 32437539397651) (lf 106115691405495) (lf 2072701) (lf 32437539397651)) (node (lf 106113677861009) (lf 1728595) (lf 3440925) (lf 106113677861009))) (node (node (lf 10268778629) (lf 16040452267) (lf 123710025195735) (lf 3424615)) (node (lf 86321931657349) (lf 1531963) (lf 1957999) (lf 86321931657349)) (node (lf 10478164982626875768844) (lf 11806208975238511067168) (lf 140204578693311) (lf 10478164982626875768844)) (node (lf 15235113123) (lf 121510330671253) (lf 3375413) (lf 15235113123))) (node (node (lf 112711552868493) (lf 11879686289) (lf 123710025113761) (lf 3187075)) (node (lf 47830836387863) (lf 16980074653) (lf 974931) (lf 47830836387863)) (node (lf 14966595743) (lf 116561924366468) (lf 3293443) (lf 14966595743)) (node (lf 810742502000967812) (lf 6510256153) (lf 3309887) (lf 810742502000967812))) (node (node (lf 14027071633) (lf 12282388643) (lf 196820501119046) (lf 100065759117336)) (node (lf 963870386419851410) (lf 35738356244527) (lf 2056315) (lf 963870386419851410)) (node (lf 35736342700049) (lf 6241787981) (lf 3244303) (lf 35736342700049)) (node (lf 32438747504683) (lf 68725718605909) (lf 3244363) (lf 32438747504683)))) (node (node (node (lf 4630814725) (lf 1433647) (lf 123709890863261) (lf 3318163)) (node (lf 46731190542357) (lf 105015642841255) (lf 1024109) (lf 46731190542357)) (node (lf 87421711769747) (lf 140200686117047) (lf 1711436586065690716) (lf 87421711769747)) (node (lf 7084274890716363292816) (lf 6107619411) (lf 3178785) (lf 7084274890716363292816))) (node (node (lf 10268844169) (lf 1450033) (lf 140202833862815) (lf 3285391)) (node (lf 117108257235077) (lf 11585104751532957843482) (lf 909359) (lf 117108257235077)) (node (lf 14832378013) (lf 11806208975238511067168) (lf 1153061708313116862) (lf 14832378013)) (node (lf 3020202019) (lf 990909030104334484) (lf 3506485) (lf 3020202019))) (node (node (lf 148437157003280) (lf 3691421747) (lf 1153045214564941984) (lf 3416479)) (node (lf 10256777031044749778962) (lf 12953428125) (lf 1666398940255895602) (lf 10256777031044749778962)) (node (lf 14966579351) (lf 14027382981) (lf 3449251) (lf 14966579351)) (node (lf 3691372583) (lf 6241869907) (lf 3440961) (lf 3691372583))) (node (node (lf 1543675923) (lf 1387139475112869924) (lf 1612353545167224870) (lf 102266124582956)) (node (lf 3825475609) (lf 35738356211743) (lf 8389615675) (lf 3825475609)) (node (lf 88521357631641) (lf 6241755149) (lf 3178773) (lf 88521357631641)) (node (lf 58827831861283) (lf 53332555767837) (lf 3244369) (lf 58827831861283))))) (node (node (node (node (lf 1204357) (lf 1053937981860438178) (lf 68725718556701) (lf 3391829)) (node (lf 10403094675) (lf 99517749035156) (lf 16040960235) (lf 116560312827956)) (node (lf 720660063086346376) (lf 34638576148511) (lf 8255135803) (lf 720660063086346376)) (node (lf 123708011454623) (lf 8707854109071898083468) (lf 3522841) (lf 123708011454623))) (node (node (lf 13221666949) (lf 7449468971) (lf 1826911) (lf 3375461)) (node (lf 46732801122309) (lf 100617260679318) (lf 8389501005) (lf 46732801122309)) (node (lf 981886983952629915) (lf 140200551866543) (lf 2089087) (lf 981886983952629915)) (node (lf 2617548835) (lf 14295916691) (lf 3309867) (lf 2617548835))) (node (node (lf 42333143965709) (lf 4362477613) (lf 1843297) (lf 3482023)) (node (lf 117110136283269) (lf 12953542813) (lf 7449747505) (lf 117110136283269)) (node (lf 6375612447) (lf 1153027620231053472) (lf 141304224555201) (lf 6375612447)) (node (lf 3557072901) (lf 122060220809414) (lf 3522871) (lf 3557072901))) (node (node (lf 1187857) (lf 3691405347) (lf 7315431461) (lf 3359103)) (node (lf 118209782161559) (lf 16980025501) (lf 137454121795762) (lf 118209782161559)) (node (lf 35736342749209) (lf 181426532859980) (lf 3211529) (lf 35736342749209)) (node (lf 100067236438178) (lf 104576584825608357357961242) (lf 3178821) (lf 100067236438178)))) (node (node (node (lf 1089541) (lf 26941055131661) (lf 139103322218715) (lf 3359063)) (node (lf 1220629) (lf 65425170178103) (lf 15772442795) (lf 1523770)) (node (lf 87971199090824) (lf 69823216672815) (lf 17114816747) (lf 87971199090824)) (node (lf 106113677893777) (lf 1513262256791060496) (lf 3326235) (lf 106113677893777))) (node (node (lf 145136608681988) (lf 12819243183) (lf 12913288357932669026334) (lf 3539301)) (node (lf 117108257235091) (lf 31339772813337) (lf 139104127393965) (lf 117108257235091)) (node (lf 10478164982626875818004) (lf 9371810785588751483038) (lf 14093884496544365527102) (lf 10478164982626875818004)) (node (lf 11208532131) (lf 1744981) (lf 3522861) (lf 11208532131))) (node (node (lf 9887797121270329483268) (lf 11879702701) (lf 6510321697) (lf 3539315)) (node (lf 30238247673875) (lf 16980074677) (lf 1657385143260282928) (lf 30238247673875)) (node (lf 4228112407) (lf 1459212463857246212) (lf 3227907) (lf 4228112407)) (node (lf 12148121765) (lf 6510272597) (lf 3522875) (lf 12148121765))) (node (node (lf 10805715085) (lf 12148170915) (lf 195720318058532) (lf 3473791)) (node (lf 819742003801809042) (lf 1135009372759752860) (lf 974935) (lf 819742003801809042)) (node (lf 35736342732817) (lf 15705260236) (lf 3244301) (lf 35736342732817)) (node (lf 1450151) (lf 1810525) (lf 3342663) (lf 1450151)))) (node (node (node (lf 2483134469) (lf 11068532859376786292748) (lf 139103322218709) (lf 3539291)) (node (lf 46731190509587) (lf 93696104730989123407855638) (lf 8389501035) (lf 1835104)) (node (lf 50031738724379) (lf 140200686117051) (lf 1711436586065690716) (lf 50031738724379)) (node (lf 123705863905425) (lf 5839167571) (lf 3473693) (lf 123705863905425))) (node (node (lf 10268778629) (lf 12819226791) (lf 140202833862875) (lf 3457383)) (node (lf 99516339658901) (lf 11584834533905444192282) (lf 909419) (lf 99516339658901)) (node (lf 10805813403) (lf 1441187619047669808) (lf 1153061709118554334) (lf 10805813403)) (node (lf 8338730055520019054755) (lf 120960574963908) (lf 3391797) (lf 8338730055520019054755))) (node (node (lf 112711552966797) (lf 12953460881) (lf 141302345474209) (lf 3219847)) (node (lf 47832447000599) (lf 12953493677) (lf 974899) (lf 47832447000599)) (node (lf 10671579287) (lf 1630279) (lf 3326211) (lf 10671579287)) (node (lf 1368103) (lf 189122443133012) (lf 3350935) (lf 1368103))) (node (node (lf 14027202705) (lf 12282388627) (lf 196820501119014) (lf 105563317338136)) (node (lf 1253401) (lf 35738356244511) (lf 8523849851) (lf 1253401)) (node (lf 53330676293657) (lf 6241755205) (lf 3260687) (lf 53330676293657)) (node (lf 32438613270563) (lf 51133398294557) (lf 3260747) (lf 32438613270563)))) (node (node (node (lf 10000343173) (lf 3288719403) (lf 139103322218653) (lf 3342687)) (node (lf 29138736029701) (lf 100617327796375) (lf 893005) (lf 29138736029701)) (node (lf 102815008792731) (lf 140200686117039) (lf 1711436586065690716) (lf 102815008792731)) (node (lf 8264866511433774596240) (lf 5839151123) (lf 3359011) (lf 8264866511433774596240))) (node (node (lf 1187977) (lf 35737416622125) (lf 140202699612375) (lf 3375473)) (node (lf 117110136316053) (lf 11585104749883086422042) (lf 8523735087) (lf 117110136316053)) (node (lf 14832345237) (lf 1441187618644951072) (lf 1148555359906676926) (lf 14832345237)) (node (lf 3557072931) (lf 120960574849172) (lf 3522869) (lf 3557072931))) (node (node (lf 1302673) (lf 3959857203) (lf 1153045214564843680) (lf 3441021)) (node (lf 100615582834835) (lf 16980123821) (lf 2056403) (lf 100615582834835)) (node (lf 14966841503) (lf 1630405) (lf 3514795) (lf 14966841503)) (node (lf 1324087980348203042) (lf 6241869851) (lf 3473729) (lf 1324087980348203042))) (node (node (lf 1812111379) (lf 1387139475112869908) (lf 1925227) (lf 117659287601196)) (node (lf 84626873552489231146975240) (lf 69823350956087) (lf 8523833451) (lf 84626873552489231146975240)) (node (lf 106113677910173) (lf 14832771277) (lf 3211543) (lf 106113677910173)) (node (lf 10994736874783114616866) (lf 68725987057741) (lf 3342673) (lf 10994736874783114616866))))) (node (node (node (node (lf 1335429) (lf 1053944579064422562) (lf 68725718491165) (lf 3424597)) (node (lf 10403111059) (lf 1499191) (lf 16040943843) (lf 1474612)) (node (lf 87971199107220) (lf 69823216705591) (lf 17114833147) (lf 87971199107220)) (node (lf 88521223381137) (lf 1712209) (lf 3195163) (lf 88521223381137))) (node (node (lf 13221798021) (lf 7449468967) (lf 69825498701915) (lf 3391845)) (node (lf 83418980732527781374738436) (lf 104465886920854) (lf 8389500973) (lf 83418980732527781374738436)) (node (lf 981886983952621714) (lf 140200551833775) (lf 14093884496544902529118) (lf 981886983952621714)) (node (lf 2885984291) (lf 14698602707) (lf 3326251) (lf 2885984291))) (node (node (lf 24740957888517) (lf 3288702993) (lf 6510338129) (lf 3359091)) (node (lf 6641530511650192507012) (lf 16980123835) (lf 7315529777) (lf 6641530511650192507012)) (node (lf 2080595991) (lf 1613893) (lf 141304157438144) (lf 2080595991)) (node (lf 10773132750418740527108) (lf 122060220809366) (lf 3359035) (lf 10773132750418740527108))) (node (node (lf 2214731789) (lf 3691405331) (lf 23891640388) (lf 3383707)) (node (lf 100615985488019) (lf 16979959965) (lf 1040503) (lf 100615985488019)) (node (lf 53330676293663) (lf 1794253) (lf 3326217) (lf 53330676293663)) (node (lf 11879637157) (lf 14832853147) (lf 3227973) (lf 11879637157)))) (node (node (node (lf 872488965) (lf 26941055082509) (lf 139103053766869) (lf 3211609)) (node (lf 15944596496403) (lf 30239992635415) (lf 9224444023324234498218) (lf 1572928)) (node (lf 1269787) (lf 69823216672799) (lf 17114816731) (lf 1269787)) (node (lf 123705863938193) (lf 15101206733) (lf 3375389) (lf 123705863938193))) (node (node (lf 84122371432581) (lf 11745452199) (lf 12913288357932668993566) (lf 3359079)) (node (lf 99516339626131) (lf 35737953558553) (lf 138554371817644) (lf 99516339626131)) (node (lf 10478164982626875817996) (lf 1581121) (lf 14093884494345342271550) (lf 10478164982626875817996)) (node (lf 15235063971) (lf 6241820693) (lf 3457327) (lf 15235063971))) (node (node (lf 95117487743109) (lf 12953460911) (lf 12986944728738600452128) (lf 3252619)) (node (lf 47830433718291) (lf 12550774941) (lf 202317387923504) (lf 47830433718291)) (node (lf 10805829783) (lf 14295867589) (lf 3252619) (lf 10805829783)) (node (lf 11611185285) (lf 5839167513) (lf 3244351) (lf 11611185285))) (node (node (lf 10805715081) (lf 12148170899) (lf 195720318058532) (lf 3539327)) (node (lf 963857191877664914) (lf 1564735) (lf 974903) (lf 963857191877664914)) (node (lf 53328528777233) (lf 1679437) (lf 3162383) (lf 53328528777233)) (node (lf 1450149) (lf 68725987057755) (lf 3162443) (lf 1450149)))) (node (node (node (lf 4630618117) (lf 11068532859376786243596) (lf 123709890928797) (lf 3277149)) (node (lf 46732801122323) (lf 93696104703966975552176150) (lf 8389501035) (lf 2064508)) (node (lf 10404368998033204142098) (lf 106115691372719) (lf 208915598884972) (lf 10404368998033204142098)) (node (lf 123708011454617) (lf 6107603027) (lf 3490077) (lf 123708011454617))) (node (node (lf 1122437) (lf 16040452263) (lf 140202833862871) (lf 3539303)) (node (lf 117108525703317) (lf 11585104751532957909034) (lf 8523735147) (lf 117108525703317)) (node (lf 14832345243) (lf 1441187619047669792) (lf 1153061709118554302) (lf 14832345243)) (node (lf 1351717) (lf 120960574963860) (lf 3424565) (lf 1351717))) (node (node (lf 774704907479523460) (lf 864788446912544912) (lf 1153045214564942032) (lf 3375485)) (node (lf 47832446984211) (lf 12953493661) (lf 1007699) (lf 47832446984211)) (node (lf 12819095707) (lf 21878194247) (lf 3350935) (lf 12819095707)) (node (lf 3154436131) (lf 189121772027928) (lf 3375425) (lf 3154436131))) (node (node (lf 7674638256168252833928) (lf 1482805) (lf 196819963920422) (lf 1245208)) (node (lf 1677910037) (lf 69823350956091) (lf 8389615723) (lf 1677910037)) (node (lf 53330676293649) (lf 7315497029) (lf 3293455) (lf 53330676293649)) (node (lf 32438747488291) (lf 68725718605853) (lf 3342667) (lf 32438747488291)))) (node (node (node (lf 13221568645) (lf 4228259887) (lf 139103053717709) (lf 3408225)) (node (lf 46732801155093) (lf 105015642742935) (lf 892973) (lf 46732801155093)) (node (lf 120409073885339) (lf 140200686117023) (lf 208915598770268) (lf 120409073885339)) (node (lf 8265006124671624773776) (lf 12470404365078758055954) (lf 3309861) (lf 8265006124671624773776))) (node (node (lf 1253513) (lf 3288719405) (lf 140202699579551) (lf 3408241)) (node (lf 99516339626117) (lf 9224227823600260169882) (lf 140203773485231) (lf 99516339626117)) (node (lf 8117288054694580748428) (lf 17248559295) (lf 141304359002337) (lf 8117288054694580748428)) (node (lf 29140078338053) (lf 1761367) (lf 3359031) (lf 29140078338053))) (node (node (lf 1433745) (lf 3557187619) (lf 1153045214430625952) (lf 3473789)) (node (lf 118207768879251) (lf 16980123805) (lf 2056371) (lf 118207768879251)) (node (lf 1318945) (lf 1712327) (lf 3547567) (lf 1318945)) (node (lf 11745419427) (lf 8255168603) (lf 3506497) (lf 11745419427))) (node (node (lf 5570207763) (lf 1387137825643986964) (lf 7315742763) (lf 1409068)) (node (lf 88520954929301) (lf 69823350956079) (lf 8523833435) (lf 88520954929301)) (node (lf 123705863954589) (lf 14832738501) (lf 3277079) (lf 123705863954589)) (node (lf 10994736881380318601250) (lf 53332555702301) (lf 3227987) (lf 10994736881380318601250))))))
set_option maxRecDepth 524288 in
private def p2295635 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9842a74031806201da31ac51f0a2e0fdc20384f70be5188e26e83b88c37138c1dd461984b60a5230ac25b0525184e2a784a50be5175627d875e8a17142c3cb45a78baa169a2c6c5d50b19159e2ea856680b7186c02d40038c36000a308c61b0c310e7e327839e8be3193c30845a18c9e16822f5c64f0bd5178e32a85f08a9719542a5456b8caa15aa2b7c6530add16b62f185ac8b5f19442d7459d8cb616722e4c65b0b9115de31185768457191411546018c8a190a2ffc6450c69120e33384828357199c0d544db8c9a136a2d7c64b09b5167632484da890718e424143e58c2a0f922bbc61307c90e7e2ff839e8ae718041cf422b8b5e08aa0d5c59d0355016e2bb805a8adf15bc02d45538ae6016a001c55300051a8627786a08f2f0e8c3cb47c586461f123d0c2330f411f1e25c84748aff10dc22d45758afe15d402d47c58a2214f22a5c54b00051f0e01881f08f83172432d86688b9b178c2e645c78cce171a116c07104591cee129873a8c8f03a415145a38cce191a2a6c117000615342c44557872211621b2c3650aae169a2c3c0330215000632a85870b46045c00081fc8f7f03ac15147bd8a321b2414047bb891214e40f187b989be0a823dbc4370a791d6e0e781f08b6f1d6c2db459b80b615bc329859a8c7713d428c45758c7615d23adc75b0e491ed606f83c68f670a8c15080e10e651ec60f182a08f5f00fc08547ad811a1eae01f810c8f530c6418b80628e2f095438b44898a7614e424484c086530c9c19480628f4f039408547a5807204323d1c01f03e11e8624582048f3f097413f45e789ea14aa2a4c6530a92000a221c64f0bcd0e9e1e483cb074e110a3cec4fb0f37100428c45f78bee0d9236dc27d0db603f23ccc25b052d1e5e20783ea8e33105c1de4235854a0a8c11a87188f2b0a1427183b88f270abc178826306661afc315479184b609ea3c7c0d1019a1ad23c6c2b105011c8628b86f98dda133a315c0d509e20a52125c1e10df1063e125818f00b516fe390862a8b0b126c28b45838ca2160a2afc55f0b0915c62b8805a8ac316fc2b085d7066d1e2e05e83b68f131ac413f478789ba0eda2fcc05b0bf2194c2b7478581d20a923c1c5070d3117ce2f983648f0303941e44779810e1de23bfc24506791df617782a08ef7039415146178072042a080c10103e117d60f082a08aa3185c117c3650aa217d20d8c22f0362081a3bcc155024d1ae635c85828da7060c369477781ca0a923bac24509461dce27d82f10bdf145c360833480970e241c58365009617bc32985688ee3027c140460d8cce18323b7c1930ba309541a2457b80b60c442ba863b0ba1029e00180a70a92194c2bd443388660e9c1e2476d81c2018a36cc6d90b8d199633286670b651dae05d83b88ed312e4214852c8ecf097413d476584921d8e1c584ce8ec313d428b475f84ba09fc3aec6c90a2d1d6e328865c82af055c090452f83aa139c23a452d8a5e134429647598a020ada3abc4d509b214aa3aac6b104f51d4e27d82f10a321b0419c46078ca2181a3a8c2510e891d3e26c85188e9b0e5c1f983b08e9712e426445f18be20d922cbc26305e20ae22aec55d0b2d1d2629f8747886e14e23a2c1c903e11d0e05b874188461cfe1d083b68aaf155c2fb473d885214aa39dc24d00c51ce619182a28e6f13841db45098a12142c1b64735816e0412399c1e300c51cc605b86788b23196c2c8472f8e160a02396c32905451cae1c0837f0a451ca628385228b6b0a042acc5590b691bc628882be8ab31564378472789ea129c28b46c38d8611ba392c4fb0a311c8e30386510b251c86322865e8e3f078413982a48e3b0c6c29b446b8d6211aa304c62b0c8a182238dc1e3062e0a9a116c22d0e33054403145998abe16622d5c6450b551c5e12780628c7f18fc313c65b0c4d1c561d183b68e2710040994711886e0f1a2bec57d0e1f19542c345a98cb616a2386c0b10e051b0e36186268e1716c42ec4709815a0422383c6c30b211c160c080628e070e9404546298ca218a20cbc1970d291c0637083388dff118427246fd897612d437dc05b06ca15c432a85f08df30a84152815901dd1bde1a383b88deb10541db46f38d820cf2310c6230c411bc62ec833c8ddf0e841e446ed8cb218fa375c6e70c791ba6058800a8dc31b8433246338ca218ca2e2c55f0b891b9e33386648dcb09bc136800a8dc70e841e346e18cce175a36fc27d0b7b157c2de46dd87420f1236dc5b50cb6160236cc6670cad1b5e05683a5076d1b5620285188da7065403146478c8e136a368c05b005a15bc32985628af3016c2ab85788d9f070413d46cd830a066403146cb84ba147413e86c98ab61972305c55d0c151b1e12e827c8d8b1b0419b46c38cb61762360c5d90cb3196c32c462f8cce18ba35fc5d70d7b199c2df46bb835e118a35cc6510bb51ade099812d008e044c08886b58006016c2a586550ae11ace099812d009a044c2b6854f800615362a7854c8d6316e4357c6450c551ab612d827c8bc3157c2f046ab881e107c1b646058cb61812354c00306ca153432785f28d4f1054291455b8ab616da352c4fb0a2d155600185570aa916c632d85b4831f15bc32985b082ff063c0bf80628d47072c0e8800a8d43076c25d84748d3f091419a469d8396002a34dc2ab0d0d19c615582af0ce1) (q (ReplayFast.packedGroup 6 0x1e5a46dc3a50015236606e82a491af05dc2bc48b784c622da46ac2430df5193e155825b05fa193a3c9c1690f25234e04683bc91a309143e548cf84b60aac3aac89303821d523e5c49f0f96224a466c25b055609ea465c6750642018a464c70b0d59231e2dc86af08d1231604f86769187126c34b48c1882e116245fc4f509d122f612d862a91770d3c21083b491730d4406083b890cb219413e45b5813205a42da48b7860e193a3a7c5b10cb21d3c13e48b5814218e2025c04b099d22ce0df86389117097444548b186be1b723dac3a90f6922be1fe851e915b05d4437459b8cea0a840da8231065905e62cd817890e30bbc17885390a221a3240ac4eb10291fa627388708deb0ac43f444b187421bd2257c4af06d212c241fc249107d092e004824a8fcb0ac43f247c384a61f0a3f8c397073215542f685f706ae1fc2455c0b903a20a12079c86101e522a601183b88ac3158430a48a78d92147a452c05d007203cc085442d8c3a10b2262c4c70989228e34883a10d252286128867e913f0c4c13882a08f87073c3e1489d87a21a4a44dc0e907520f1a44cc69710fb0b7433f475b84a21e1443e800b006e1d6a43ec5f510fa1d4244bc1c9001518fe24f88930c7e1d2a44ac7a90f7e018a190c27103c60c8415048938382127c23448918d0e0ab43454681836e19ca33ac2a502b20a82338c6810ce219d23c4c49f03821e24234488f84320bb2446c1bb0d51222e0e0827e9113134428b4887884a113a442c3a50d46138c142483587720edc1a383ed106a119a441c1550c8522060f183270541201e24d88070ce521fe24384e48beb09cc2fa4155810e055243ec03d0f511cb6073872c90f7126c405456b8b3215aa43cc65d0c5211b242bc49b10ae19ca374c6e9076d19ce24d84688ce319c43394515893613d428a487786f21bea341c2750d05145628a868989ce21e2341c7a910ed1a0634086830d111a06158868090ef21dc03148798972195c31784748d071a0c156867490ef039c15146818ce21a02262c65b098a120a43ac2cd05b21a3417b868e82ab055407741f98be607e42a94873886a143c29c48718cbe180432b86e709721d2c22385268ca713d427384b90ec2202c32b83310ca51e6e27a879a90df0ac419b478584ea1e121d5c3ab010a0faa436c255049e1ea4031886b81c20a9a434c0dd0e11213e1fb884e90cf0704253827b10cb136428b45e58a9217941a6486381c2042a430c10d029e0422235c3b7076a02341a3846b0501217e0de81c50c72152c049827c831b06f42a7417d831a05f4031464b85f6192c1f783fd107d217627b84990a2d192e28c851f09f2192a42dc1750679216624d876090af16fc3b048558ae2198c2a585bd037a09ea424c2490c97128432543c584fa212428c40ed886e0f141e584dd075203b40ac853890a7023c2a74851816e0ef2427c4f90a312136250851e90970cd419e881b05f205dc37d4849811a211e1f683b68f1b1e3413d809d0c71211620b845a908715c42a9854b0c72024413e46f98df2147a420c07306c520f624a883c907f090432586fb107b13dc28b483b84920904069857a90730fb41da483789ce12e423948358b7e147a3cac0bd0f2920ce1b18831868e119a301c3f90a3d136e26d85a30b7a180c32b827f0762119428e43a7810603b20aec3cb07920e9c271815d0f7d20be086808301e51e2e1d0878a905313f441447e389261f8a416c3a1076920ae25c875f0a5a13f4378482989fe1bea413c0bb0772007c0844825881e0eda411c4ff0a4d1dae1a8876a8cb70e2c32d4821844615ea40fc49f09951bb62d185b2849709b4125451b8a361bb4266481d8b5e197240dc2fb02ce0cda40cc15f0219205e12284a306721b0428b481584b60bf414a456b825a04cc0a4804d0ad615c23bec1d50ef9204e0a780ec8b8717fc2e1437f8c460dfc3c3481187360e74354480f84e609d4005426584ca099c2a5480d886e1b72379c6f30a3d202e3b088098dda132a403c6af0cbe145a402c5170dda1322401c5170d9209ea400c2b901020adc15c847f022e16362c685f68fff09a414241618222058409646fd899e132c1c583890df91ff618283030aa51fe617a87f9066d1fee27d86d48ff3050c15c47f7857a0adc0a481168feb05cc19e4551896e14a2204c55108111fce18d82a2828f051c15c47f1896a11ca3f3c1730aa51f763ee87e7093a178a3f7c26906360a822fcc4cb099e089c2fc838c861b0c3c18685708fdb18e42f947eb82e20cda3f4c09f0d8d1f6e280842b0fb512f62808309097a14a23f3c7dd08de0d242f147e5813e1f523f1c49d0be51f8617b87968fbf12e427385268fbb124c23447db861614aa375c4b90f2e1bac26547d98e1609ea2b6c4430ad91f5636382f70fa915662ac86c68faf1b1c0ba87d58e160cda17fc2ff0602154a3e9c50105ee13a23e8c48509811f3e15082a502b21f3604180ee8f9718fc26547c98a0213a23cbc5010ebd1cf628082f7066a1b843af44e989d21cf23afc4e7097214a20d7c1af09c91bc6213842b0df502be05f80af0015199e04f827c8cb70e2437d4655800616940fe457d822e15f406d46538dce14a2328c3e10a99193e27582928c9b10040b8812c8c97090424a86fa8c93096c30c827d0c8b16c42e0464384e20c8c378463984be) (ReplayFast.packedGroup 6 0xec437883770e9508c6476819f054d02a601f80a90dfe1c8c05b84230ada00ec430810d076e1e1c39b8351069e018c0af84e30746002c0f183210f660db42cd82ef046208e40db848f092215b41a3846f0c4a18b437385e106f21d5e12283388b2b03941d087090b291bfe072867b0e3e1bfa054c0dd015204223a2c4b90c5e1b9c23a877d0ed11cce19b85d70bb21b9c2d8875704f50576072815c8e47188c349467b81ca01bc01a81088347068c0fe4035806a203a037c0e50212041c037823486f31d0c173867a865b072439d81f0833f05440cf832c820b078c0f840b3806602cc082417b85de0bdc2cf868c820b04140bd83788e3b1ccc153467d916a09ea33dc67d0fa619ea38cc0b900151c1638587668dff02cc00546e18fd61b843e94147828e2002304c0b1018a002a2cac0e5104e002a071c76f00c501e60718716804301e42738699004219dc277868b09da0c6c07282a3101e0a9c2c3819303021cca2c7c3cd0d2514ce0c9870489ab143c21e853480f301e4277868a88cb0b9c33c43e585f2090419a4379830e018a03cc905004219dc34784ed01ca0954010867709da03940f181f70072042c0ca869500f20cc626f84dd054614cc1e341f9816602a400541f781ca0e0c03184e308d501e6010867709da039401f810b02be042404681e103aa1ce4346806500e6061c33c8079038a07040de8379001605fc05683a905de1a443c083fb06aa07dc3638331093a1acc0fc85c70b1d0de60de81c1038a0234010867709a602ec012869106c60fec1aa81f70d8e0cc424e84650d661c8c1d8433187f6134c268837906921acc2c785950b32171c317860108ee12cc0fc82ef06620bd429e86fd084a04541f241f989a2135415c82b702260454088854f03f10de626984670c120ec20fbc4d30b6616ec317855d0c1611dc0968133076212ec25a8115022221da03cc0210cee039401f810b030e19e4039806502be042404681e103aa134c26884d504fe16cc2dd85b90b8e18bc2ae860b0d5e1bfc005817f00f202b4177869105720adc1fd811502220ec40998379002e07e42a781f703f61bea37fc08d007e02ec012869106c60fec1aa812d08ee045408884bb0fba15c2366c34710f2145a311c3cd0d2117463e182530e8a002a2b6c42310a1103e37f836c881b018c19487be87070ca43d942a58e160cca0cfc05f033d00be017810c807700ec0c3810c84f3202428b4255854a0a9c10ec80f040f00cc2c38109045a008c0f8413987da100439883b68183196431d402184ee139c09c82b111221a64347831b09da00842a1874709be220444a86cd0ba1008634a88eb018204e413b889109ce1a64158868f09da08741d0831b0bea05fc1a8827909be1444286850f0c46220444a88b911ea081c1b68021004609541c1888e84f30c6c2fa817f006e14e438e843f09661c5c34b84d1118620144448807070e195c0db83630c5e07c41aa890c843b04e4158868f09aa0b7416f867f0cf2070404c890904fd030609c869505621a3c273869909a2150434b88c30a2e198c32e85990c520f4c233834709da0efc09c88a30d220ac4347827709ce1a642a0869709a2224440381c10cfe09e40db831b0bea05fc00680370eb6078c10e843f00c601940278029018219e40b5871306f201342b6834c843b094436e83c706be03ac031804f068600c20bfc80f0c8e002a09cc139081e139c34c854309da10dc277868b06361eea09cc1390d2e13540bf86910cce156c32e88fa82ff04e434b840f09aa230c47d86630cba16f4314827d08ce023404c83470e3219e209cc4ef0d161a3c20784e70d3213b421b80f504ee134c26884d50a0e14fc09c87470d220bbc19183270652027c333868d00ca16cc2dd855b0b8e157430585db05720adc1c8845d08ae057c0bf83ed08321034199867907620db410e8161022a0d2423e86fa92270b3c34649118a1a0db2487c5070a7e14d2485c3cf0d25103e20786df91d61a52207c4ed081e242c36f490d83aa11da36fc6970742135446186de9217135416f82dd0cf219fc04c827d121316e4357889289db13b4349490785de14f2478c4ab0cfd196e16d867888d710fc1e3440f8d2a103c235808d0cb520d6286850f06d9196e44e83a10a26230c41a446b8a26134426a827d0ab6197420fc8c30a2d103e3478695075a13b4451869309de1a5c0ba84e701ea09dc26884d50e8223c413e867f0b6616ec2ad85c70aba18842ed833d02ee0cdc120840f076e23d423581bd038a0b9c16880c70d1a01e43fc86b4881f1a5c1d683ed11de107c207812d06da052423e857b0af2045430e84318862196c22748f183820914478490589ce1a62481c2df0cf11ce61388738827314fc09c44b1918e09ea09cc4370742105425883c711ea116c0418139018d240604180c691ff0d441de48fd8a2209c427248fb89a2161247cc24510b51b7e44488350cc6023436f48f787a61a5247ac3b5004a0eda3a0c08d01321d0433c48f3804a0d8a478c4d50fb31f6419e48ef8d2219e4211869691db09c415248eb87a61a42474c5a105fd239e0de88428b3f09c43bd417782ee092419e41c7812202742aa40038006167c0e348e391c61462405c4b91015239640381b70ffd238e15c833511c30f7442448df89422376203851e916b22d414047018e02))) (q (ReplayFast.packedGroup 6 0x904035c33700d61a32307c081033e095419a82450c1d1946040869d0cf501ae0bc806b0a02097429587c10ff105160a5865081031b4c04085d70dce1f8434640818cf61b4c12a819f066a091409c84450d1a19fc17180810d0d01ae19b833500d60512269c39509a5158615585608b6b0ac42da44d389a61fc226dc02109b5158601085608dc30ac43c6464980421922045c2750115186601086188c2b008430a46d38cf6067c12a86d28dbf00e40f846d3859a0b44343867f01461a7c2ec85b103820a0204bc09704c209f200bc01700991ad607580628d3b0b4c33c419f8cf60bdc3468875033e1a1a33ec24902db05b419e419f85a2067a33dc1a50d2d19b613282948cd30b3c33c460f8c1e1a1a2f3c2cb0cf115d60b285748b43096c33340ab8bc216f419a83370492090405541a58972126c27a876110ae171432b8249048218bc37387c70a52069417e85e683bb16840ee4145828a05e2332c1650fcd194e04f83f30f7a027c1f985190cc619742de86070cce1d3400d863887ff196441e83fe8c7b1b0436a408184ba0bdc04045e791d2077227fc72b06a5095612a85e705621a1c171867f048a144c27f82e50cf205a431dc2f70e01046e00e81f081cf1e14485408b81ce046c045417f8bea05fa2f3c63b0d2d095612a85e70c7a1a6c345463d8c76194a2e6c2e10cfd14be122881e84ab18f433b85e7007e04e4343825501ca0374070869306b20e5429785010d1a0c842e681e10bff0cb40cfc19f0cfd14be25c875f0cd219b4313859d0bfe224c12c825d0a5e19fc34685d11195095612a810b03c61b4a31ec5e70c7a194a327c16d0c9d194e34b82e30cfe0914166868d093e1baa327c243067118f62f384f50ebe19a432c86d50e4e183a31dc49b0ca5183e33f860585c219e22f9c3f30a31179e17e868b05ee1a3417782710cee0a8417782f70d1a167c09c81e103c60d642e6c6d3007e218c086810b00c6020c1c888f30015171625c887a8b1f218c031457d859219fa2bac1730ae115b6131868c89ff1a5c274c2cd0d19123e05786788273149419783ad0271113619e870702591126171867e888f217446a439f8c720e7c2d143998732168a1ffc5b10e9e09f41f987ec87af0ac437a82f70ab6176c34f43c58cce22cc3b8426d89b209fa09cc0450dbe19da060c6cf094e229a022c0450d3102ae0b180da810314043f0873d0cde092412085e10b7a173419b827d0ff20202022c0450d2902a613780ab05090206051817880f70e8c41240458d1e0204054804500f609b4345869705fa02f43498885117e04e40608668827722141db407b808a0204054813b0d0e0eb407a868b05fa0aac34b86930ada22fc33785bd0b8a01ec466413b8d0e02041d080a9008a1a2c17e82ab0d2e15b433c80b7078a1af440a803f01960edc09d8734878b13d4155825b0b66195c1e24045810202a4022868b05fa09b416682e50d2619e4346817105c61f4c33f866f0bc21d5a136c3a10cf6111c136876b001504be05e87aa808b1a1c34e82fd05560f5c3498429089205c437087eb0ac2175c2ec86bd0dce16442d8881509d214b406b80d909fa13fc11387330d5a0694050854b0a9e15c42c485f302320ffc022812e889319e4173867f05a61a340e0866487af1a7415582fd010203d43a1867902e21fac2b085d90b620efc15583ad119a1ab40d280930142152c30783d680f7193c40a86ad00f6123a06dc5710aa6217c33e40818d22036c054868f01021a2c34b868705fa0fe4224867f05c219e42b688c30ca508f640c8338810303d413b83cd0d161a5c17e83f9047a113422480810aab0b3c33f444d82e20eba224c2fd0c76195c33186e70bc2179c224875681030aac34b84f507f2146434680810cad0ebe1558604846317dc008855481b71a44347869d05fa036c1728679059a0b8c0b8868d0cfe091419c85d70a020bf4118423d8d3618f433c40db8d0e163c34e82fd0d3618f41df84650cfe036c1d7844d0b350206280825b05fa1af42e386e7102a0ae43ed852b01020f842be40db8d360bf406d85b30bae1ab440d80970d69036e34d82fd01ea1af43738815038223342dd855b0c16176c19a83371036036c121823d0892025c1cc852b07620d2441440db866a206c121823d0aea036a332c7670cca1f4a31ec1710c791ad615585b30bae1ab44668335014a06e4121823d0d691bc625c87ca8d3b02a4345467b8156037c01f81088adb05c4200856c8cd706dc234463d8d221a1c302c0a30b37232419b459581461ab20b3c16711ad15b6362863a891f00640d280a6815302a434c43c184d200fc1bc8446815300fc054826906f20f04223c0bd050a22ac34e43c181520de41e087230d290f06072867b0e3e1c621bcc0ab06ef037408440a98d2a02a434b84f511861fa43b042318dce1d7a054c0a90d1d067e25c88d081531a1c0548693033e1a34280825d0fa619a4336859d0bfe0f0441b419f84e21d14312889302f70b4433f415d8e3e042438481538176002a054c0a901ca00fc085823103c6075438f859502be05741aa867b011a05ec348867907f60de40cf82a309c60f1c0a9837700c50de601f80e50e3e165434883fb02f6042c0af808d04e208d41bbc06508f218dc318862f0c6612e42f086050c7a19ac294852d0672135c27e84470482) (q (ReplayFast.packedGroup 6 0x19fc27d80fb102d066e0cd83e711ee19e41e2819b05a60b9c34686f50ab6176c020867f048a0ccc0af890b083a15fa0a8c749086e15fc0a8890f04720caa1f3c53f11ed0f161e2868687b3054419543c58676066e0cd8696862313ec25e419b86221a1c33c809f033617642d886590ee21bd4201868d07fe06fc2aa419b80820cdc19a869f02ca090433f819b0ab61bd4489436f8d0e1684345436786460a82188c697008219e4165868d09f60b8433f8245094617ba15fc6c50a2d0a8e122867e848705a404d812c8083010410842338832086e256872880830f3c02041dd8a7e1102020c00100821e0c177817387a61a4c3a486948083010434b414d80861b420a0c46309c904e624582330981047e02782188083084402088f6823b05940b988208083010408e85110d1a0bcc17a81dc823b0f3c17784450a1212cc3498437029a226c08f836b097e122c10d813902820bd43468643023a048a10dc041013e0ac40a6821f05e61a34321811d0cf205a4202833d026b1d3c2ec411d826a047409b855700c504e6020813903bb1bd42ad819b8cba139c121413980820ac4222814d050e0004346857b0622190c0b982490b9e174c087833d0bd618442ef8357085e04e40ee411f886e053444d82a309660104143832f01ea0db426083d90866086c02f806104660d540ee82f50d1a190c08f83e703360d7c22c41dd8562008400082430ab618cc33386f504be0c4423d81dd0b9d090e15885db0cba090a151c14d06ce0da41c784c10436018411982a305ea1a343218123026e04d422c42a386de0d9c020809f0562053414382bf0cf2048c0b4864305461a341248558857f0dbc04f82b1050e000420d845902be0a8c124833d0ab2176434683110b620b3c2e783c50cfd0a8e04f82b10002154c2bd84fb0dea1564329855b04cb197441f404180821a1a0a6c041065e03d4338868b00820be417d86870b42156c2ed865d04c902fe1b6836f0df50106000869912160bbc15f804109be0a8c44085f5029a1a34179850d0a1e144c19786b501d205fc1b680650d4600341b78285011a02fc24782eb02d21fec20282090ad6198a15fc14d0d1a0bc4345426589ce090e41e84030df620fc3fa40418082084600086988083053434682f105de01020e8c1d10ffd010634684fb0d16090c33c816901361fec20286630b3204cc1e7804111ee1a4c1348445042214240e68881081a1304129848509160862121c8f70d1a0b8427d890b042319fc22283bf0a1212cc251824504f108360aa8738829b05340b485e6829b0f4c000857d029a06ac2f383f3079e0832107c7a10a6d0836202809b041209ac17784a30a3e198c2cc812d021e0afc2bb85f50f4106ae157868a829b179c202857d029a129c379414d8afa087c12185e7080a026c15980010356139c36a851f088e135c1088145029a04cc2b385930b06181c07e84e9076106ae10f84050136195c331855f0b3204b40998149041a083c02385710ade15ec1328563005a03f414881ab0f1d15de34c85098d2a1edc34944a98e8e1a4a223c4e7088e12a428f44e9802600b21f9c5110d3104e627c83f30271100e201884c89cf13e42f944bd84ba1bb436341b98a9e18e40dc827a872f09a43bd429385260a540ed81d90f1d06960e081a485ef0b9c33f4001897a19e4273868700020ac41cb82d305ce1a3417b867e89cf0e5c25e833a881f20b4035834f0a12103a25ec397000205a425e86870562026417e87d50cfe0b4434644bd872e00040b484b7059a18ec34644b7848a112224cc6690d190f860f0800a87af026435643b5876a0d3c1b6430180d204ca17fc11902550bde17b81c10e0a1a7a17ec245038216d20a9c3ef028b12a424c85f68177026432440ad856205a404c859a81030ac40b480990e5e0cda035c8f50dd1011605681528003020434385250cee0e5c05d8021065e011400081c10cfe1a2c17e869b05a21a3422287e10e7a19bc12482410bc202ac03540bb81021a1c05d868b0d360bfc3468767028a16ca17fc39701021a1c05d868b0d360bf4466855b0bb61a7c0bd40bb872e000633b803f0002020434380210a4a0cbc02284150dae02ec00581e10bfe060c43140bb817623fa12ac027001500060008690834b1a7c38588cc805f02ec01740818002149419780810cee1a4434580bd09d601140d28697082a04ea0d2c0810d1613ac0d24081800219dc1e0869080030954010830105fe020434686f50fca14041eb825d0b6605a40b285c70dce1d6415c84bd0a5214ac1f08575096e000212ac2550d0d0c0617f82f70d190bfe17f869d072d0bfe040809b04aa139c34384e90bae176437385b104fa13643af82550d0e020427384e90bb216c42c88397056605ec1808097013605a41e2858905fe010c095813307ea0462274c08102d2139c19e8397048a05ea273c25501020ac434341b3891a06cc231433b85ca19e212ac4e701020e5c172867902d215dc171867f048a095419d85d70dce1e5c274457785ee13a21cbc4e70cf502062738080833f136414a41458dce1f8209cc3970aed02961a4849d08cd02060cf80810ca204e42eb85d90b8e1b9c2d886d304aa025c346850104ba1b1c3b3852b056e0ae405281a702891b4e33d860f8cf20b94343413984aa067c3078651010204e422283350492) (ReplayFast.packedGroup 6 0x1f41ee809d0c25033626e850f0a1a22ec1b6406d80821a4413481cd05c20a1433c808d018a02c40b4800b03c21c7c2fa867501960bbc196802b00da03f203dc04300f61a2c168868d05e20b9c33c82e3015a1a1a03dc68b008601ec34980cd0d0e1a5c12d80d5008603dc0b481650cf2053416788bd0d1a170435e84fb0b9219642eb88e30a2d03de34b818d05f6053433c80990d5a156c2ed865d067a213c42488dd107d033634b868b0d260354278860502d20344066833681a30bc4068407b8d2e1a2c021807b0d0e03dc34a88c30239053602182f1122504760ba825b096207140de811d031a158445681db0bba1e3c3008764823b096c25881bd038a0be417d81f30bb217742d886010eca210a07bc0410d2205cc21b8871031a02b40af88450cf101ee34b868b118618140b480f700f61a5207bc04102e610dc438819e80f701ec068c2c90d1901ee178879d0d821faa021c043023a01ec068867901ee1a1c04c86870cfe0704484828081ef0104348869301ea092c304888501ee04ce1e8869481ef105403540d180f6047433c81690cfe01043488043065e03d434b80f70d0e0a8c06840f784960bac190873902aa18243218885040a123447e40d189460cf42da85d9037e16c432c81b90c6901ee08e804301ee01ec02086910a420e8441688f502fe14c41ae86dc80f7047433c867f01a219fc08e804300821a4407b81330d2a09a4440840d00ba010434882cd0d1a19e40a6808d00f60a1409286a301d21c0a0a6c8f90bba18042ec8591048a01043488169093e05341f6844d02c2045437e414d87421ca420787d109a904ce13488810a0e10dc35387d1121d03de0208691074219e40b4867f065e1a5c12284a3067a17642d886590a3e0fb407b86870132219207bc06b05d60c8c2fa40478e4a1b2436340438086047433f80470cf1034617e8686808f1a2c0a68695113a23e42ee86010bb6160c2ec86270b22175c31786bd048a05a402086910742127c29784cf0eca13bc25d80d1008e023441883b8808f05a407e844b0266011c368802d05f619b42b240d189de032c06886ef0dfa0d541f8847901ee0a44147829302650536122816900821a4434585070a7e05cc353849102a20b34343825b013208440e085b90db619242d582f905f605320a8c0410d22105429f868b0a0e0cbc34681510f261a4a021c11d0cfe1a2c33c80430d2d053610b80470299010e2538169008209143ba833d0de61764200840707ee16a432c8695107a22240b985f7019a169c17c82fb0af2010c10b8215037607fa0cfc3370bae176435e86591112067c28b411d8cfe0474172868703ae1a540e082d30d1a08b43b341d78382010434885070a7e1a9c16984910d1a231c3b3411d83ae19fc34b822b0d0e0704253811d0d1a13ec3ae8766823b1a5c159867f04561a1c0e084a7050e149415182230b72156c2d585db04260cf408e83348447070425388670dc2198c2f085ad067a0cd410982230cc906e631c81b884871bcc19e85d90bba19643008517107a133427c8373081108ae0208691059609a4061868d050a221427d86a3094e090c287850d06da108411542438116010434884e504560fb420b8421082204dc28e869506da1c0c3318175090e03a42f083370882241a115c1b70d9a0eea0ebc1d70cfe1a2c1728687042208ac34a822d8ab6176c47c422b808204a428988ef0d16141c197853f05a60b940a8868d0d0e1a4c17888bd0b8216c4108c1c1119906e613e8091037107ce17d82f902ee07cc33185bd0d5a233404e88e683e7216c0bb864a83af1a2c34b867f03ae1dd434641d78d160b2c34388cf0cfd066e0e08806831b0cdc35f861882e7032c06a869311461c4209ac1c5031904660f18327055103ee19184c10a6d01060208210819b175c2ec86bd0cb20a5426c858480db1ae419b4049826a0cda020c8f701f60124066806d05621a1c1348881013605a40948041075a03d429f8697080a0f3c3498437081a226c03286a3050a032400688c30a3e198c32e85e10b3218a419c8133014a0a8c1228241009a0b242b4868d02c215ba066c0cd11ed03b60d382b6819b026c0208169066e176432c853f0d2e10143fd851f0e9e1a34251857d0d0d01b60d583e70199012607d8129075a03d402482b103561a1c1348881079e23dc3498437081a226c1c8803d0d46117422b828500e201b41f68489019207c4191800d004a075414f868d06c60cc41aa85350966130424587d108ee11f410c86370c6219fc2cc8627093e090c052846902260454446404991ee000407d80ed02321e0c04d8169025201041e781730d260c9c1918329072210dc44d868d00ca14d422e845709661304242848b045a01b41f6847d03360ccc2ec85dd0b2216c40b0824302661bd408981150d0e0b8c33f8049008e1bec35481f303ae08aa0cdc32f096e0ba410c81cf112d04660b480410d2e066c27984fb0d1a0f3c19184a881db242c00080fb019a1e0c3a48437121e08e40b4832f02320f6421b80f501da0d7c22e411980820b44166867f06de091415240cd82d201043458697080a0cdc0cd85d70bb2136426884f709f213ec35e85910cb20a54121840301a203342c681188527011c149419b8c7a0cda07dc19b056203ec307869681f7066c15880410d0e19e416582e10d1a)))) (q (q (ReplayFast.packedGroup 6 0x9e061813b004e030c442402784d2030c14280c3077204dc2108411082e108c16b8269009a009c023800b06da1c0c28680e909ca010c2a384870a69013641a81ae8093053c07740478116002a021c44107d20dac0a0402d8a22083c321401588e21322009c2750c8d003e0218015001e14fc34a8013113a1a1c02086910e821a1c168868d0a7e1a543eb868700821a44168868d077e14fc34a81750a4a0bcc17a8465005a0fb4355847d0ab21b1c12485bb0af21574310861d025a0454218402d8a7e1a1c01680410d220e841db869505a21a3423282f505e60bbc09480410d220e841df8687004205d407a85590d8e09242d985790c5e17b447a8357101e031c07482a903aa11e2016c0410d220e8429f86950a261a2c168868d005a023404c88ef076d00b617887d68027003c1718042802310f4285400f801e1a5c021801300da1a1c008816902ca19e4167868d01f20122008c00f0d2e010c009806d0d0e03dc437868d0bb216c432c80510d2e020413e400f8086004c036868700821a44007815f02d205940ba86790d2a0b3c34682f30cca15d43878011011a0274048854f005a1a5c27d8693083e097401086570cc6171c2de80690ecd00b620b880d086e0ef41ad88c0802302fc34b400f80861a5c009806d0d0e003c287850d0a221a341b684f300821a4408e808d06fd003e00a832f0a8e1a5c021801300da1a1c14382090a4a015404c804d0d260044331883d109e01ec007833d0b6a17642ed85b10e9e160c13e840701fa097c1308230801f1a5c10480110cc620f4427807b0132011c124805f0292021404c86db04fa16ec2ae812b025a0dec00785f70ace00b2042c6970103136420f407b8132011c06780d300be0cf42da85d90b2216c43a7827d080e097c09940118132011c2f0801110760cf202fc241049215ea026c69700da1a1c02a8099008e1a3402086910a4a0e8421b83c701960132023c6c705ea011c2ac855b080e0fdc132404d877e11140368687050e082415986970022198c02088c30c6a17c41ea4011813217842de855f0b320cf4140827d01fa0904124825f04c200442bd8549029215a4096812b080e013202ac69700da1a1c020867900aa0274048805f0d260b3c34684fb05e60bd420f825d0042195c33185c70bc216f419e827b049215c4421870f00d3069c2d182bd0736045a02fc679088a0bbc34b83bf0a120b3c46184b30d1a090c27d825d05e60bd412488550b09015616780bf0d19004e34b80430d16004c020816902ca05d433c869502e60b3c34684fb05e2098c17086870092186404e80910b8216c42e48659119a0ae415b8725034e0f742a640138d161a5c021801300aa1a1c07b80ad0931015634b83370bb21964164868d09f61612009c68b0d2e004c34a804301a21a1c178868d00a2010c178868d0d5a16ec2ad855d0bb6197419e864b00d21c4c33440138086010434580d10d0e0bc434682fb05f205cc0098051813219a2009c25b0d5a1b6c2dc855b0d5e176c19e82490da2004400988c308dd005602086910086005417182e70d0e19e416880990d1a014434a87d7008601ec00a80410d22014434a82ef113a141c29c8537074210f421f80550956122c25f848700c61394129880f039e047a02ac6ab04360db2028c50705a20b9c20a82330d4e12ac1b683a3086a21cc2858157010a0eda00ac07b00821a44021869700da1a1c02f801502be05a40b281750cf21a5420b82cf0afe1a3434984fb04ba012404680890572043c09f805100aa0ca443989110101022612e84fb0042172c2e385d70cae0cd428b8849073616ba040c68d09f621cc29b8539087602241b68055027e1de4093827502321302024c25d09f61b1c02385b30ab6171c2ed865d05720cd44708516802b010c03d805f0d2e01b434380f501ee0cdc34685d90a220c8c2c885b10cb214dc29c883d019a0534167867901320204427827d0092097c130840701f61aa424580150c86043c09540cd859e10dc33c869501321004024405f80be05a433c82cf0d1a1a5c036868701f202fe27d811c80bf1a5c036868700821a4402f8693017e1374288850f0a1a1a341b682f5019a023404c867908420d3c1dd40bf80be1a4c34b806d0d0e02fc33c809902aa0bd4066415581ea1a340a682ef0a6e03ec2458151841a190a0a6c2710402220c08c4133845e1aa42c5801505fd02fe177805f0d261a5c036868700420104167868d04ba0bcc17a80cd013a024409986970d1a13ec29c85370876022443984450d1a04a429b869709f612cc46182430a2e092432b85710a9605342d1839b017d033627d80210d8e15642ad865d0a2e21241cd831080bf1a5c0368687050e017c33c8099019a13cc288811d0d19033617785250a721d1c212869508021d3c02385d90c3e05dc19e844f0482131c2bd851f0292198c2cc864c80bf01043488697019a017a08ec6c70ab619742c2405f80821a44177806d0d0e0cbc07a85370a721d1c21e843f0d2a0b3c34684fb05ea0474046805f0113122c24284bf00c601441298219036e201a02fc36d08420154044805f0981053627d883d092a07ec24186568113018c0d0813f0ef2049c0448118823b1b1c02385590ab60ff41f7826481ef097427d83370bae17642e385b10cb20adc15c86c70ece1c9428b81a708fe) (q (ReplayFast.packedGroup 6 0xd434780010d3200941df8359009601cc1c18195024e087a039c4e304d209c43b586870d1a1a44069808d01461eac029c18b0cf1012e01283bf09da003433f80350d1e0914000869900a60e0c12c84e304d209c43b586870d1a1a4444987cb0382034c24f83950c4a18b431484b50146168c2d686410a0a012c10b4053804a0efc1ac80330c4600be1a88841005d00a606880b300a6002c01981cf01c609ec039804506a22184014804f00c501ce311802480a700d434780010d32050c13a8383016601cc01283bf029a0d64129803906c604140f480528167034401a868f00021a64059827501ba185c1c140d1806a1a3c000869904e6055c06840b3801600cc0e780e30b1e009401980b3005e188a068c00904e607842e883828167094c02781d700ed01be15a84d90575009634980e50e3e009403780d1001501be349802501ca1c7c0058133016601bc08183790eee037c11a818700ca02340ea815f0256046400086870d221a6433c873907f61a3412e802106aa11e431b86310b7a1664313827f038206f40e280a50d6500960998693016601bc081802501ca08d4039836302661a4c059806f017200343bb80df01ca08d40c38065011a07540af812b02320d5400086870d221a6433c80210e720fec23c868d0c6e18c412e80d3023902ce059869301ca0a6c10e41338d2603943d7412b8d260394095880f026608d43d7413380720654085412b8d2602cc0728587040e065414d823481671a4c072877b09c602cc40783c70b0e06e40ca871c81671a4c2cf868d072e039406f811900020a9c0f181d50ef6138c12c80130e3e1a1c00586910d32008400680b30cf2028c0b883fb0f0207dc1aa806501a611e431b8631023b16f42cc862704fe02940844119806a1a3a084c1bd0d65041e1bc81d2820b0014434835280a70da41c0805302a9040624d84fb023a119a071c24d0209038609c853d0f8a14340d840d384ba1e2205bc1970f5500d60708189016e038401a81010d461a1c08c86930d220e5407181f9039219fc4498625020e0c6c189869901a61a32083c11902561a4a071c10901c300d408086a30d0e0464349803f036e19e4070868d020e1a441ca80a30f3e16cc0698699079a0c6c0714107806a0404351868704ba0eb4083808d051e07243c4867e820f1eac083814b026e0c5c3b5880f0f650386080803501c2002c0118321020d04ae311803f01c7065c07140e184e200d40db81ad06ce0b1c070410181ba1c6c29987ae81c700d40db812b02d205cc070c69710ae1a6201ac10101c2042c0718101006a00e40f5813281c3038c0f1803501c1038e01a886d05010386070829f01c50406127810082570a441a24035806a04ac0f181e10a66041c12f8693053a0a4c0b9429d8d3204ac0ea81e103c6041c14e8169051e07e4152c697054719e42028514853b04ac0f081e3020e00d4299825f0d260a4e1e6828e8523218c38b425f81ca185c12f41078a66052c3b68106825704ac0aec03f03e100d601a815d03e2040414e810a851f0114348415d806a057438b428183e2040401c813284f706540c18062816f02dc3d5426f832a075c107426d83ae0802132c1810dad093e127853284c300843cc425f8f521ec444a424b870e130c41942498302148a0a2c145115d090e0c281b9041d08ce106837d041d08c608981150d5108be0c2819900c508b627d86ca825b23342dc86af08d9023e089808f025908ae39f86d700850896462869084470004347421f83ae0d8a10dc18500c501e601f8197021601e41a2421983ae0664107421584d2072c0f085f50cea1ea438b803d03e103de27d80f680ab140402a407b8a0201ea0d2c2ab0349084e1558594805b0c8c016419d888a0672108c4450881083e22e8694841b116c34a420588ae1a52100c45f0d2906560ca86948333066434a418383061a520c2c1850d2907fe22a869483f7102c34a41f388a61a520ebc3910d2906fe2288694837310e434a41af88761a520d3c4350d29068621b8694833f104c34a4191871e1a520c6c4170d29062e0c586948303105434a41758a7e1a520b9c5430d2905b60c8869482d3151434a41658e2e0d120b0c0010115040629981e302021c6a0aec18110c5050e06e873880db13ec3b980f7057e050c036415780720e0a0aac1b10431054e13e827b012604d20a6c27511b102061b8834d01020e32044c2630111052e0c987a4829309c41b3414186aa11ca09fc2550f4504ee2908344826f138c2998193062e1eca099c7a9068904ae1a0886b0e2d049e012810c823f0824257411d8b7e161208cc03f01ca1e9c38d8532822f141c18d85410a7100662808018821f0ecc086410983121eaa07fc021073d03ee137870c81f309cc0f086df070503de15c86d90a2d03ce28c81530a2d037e01f80e502b9034e010825d0a02168a068c3a901be0f2203ec4010109006602a80190eb20ae42948481034e01f432a40cf8a1a21fc29b40cd907a213c46f86fb107e05b2063c0ff0106204a05fc8930d62017a056c4e108c20ed2045c00f0d31022627d85a2810b128c28f4081888617ea03dc30b0572052c295406d849209040bc4069909e0cd419b8163107d017e12e86ce80ab0c2415b82250a51014624d8807118e09b2026c5270a5a087c414404784d2191a021c0f30211) (ReplayFast.packedGroup 6 0x2a610482ec813f072433f409d85b619fa048c46103be080c0da408b837a071432a4087844e08a430a408389fa154203dc10b0106043203ac2d50cfd01ce281823080e30c0c35e85c70c2a088403740658946200a02ec5b70ecd016e42e80f309f20514425404f84c60c1c3ac404b858619fa023c40102e21bca01dc54b061900ce1a484d28063109c411402f848e1d8a016c8910ced009e005868a803f0d4406283b8803b18bc350401985f60a52009c5bd0bc202ac33e83e505f6036a008c267073100363b380190d8d002e013800b002200340ea82d9005e1a5a008c00d001607840f180270022002433b831b003a011c351831b00661a441e98012803b00b400f805d004e0034008800b03c60c6c009821105820dac0d8801c805b009c006831b0022002c0f1801304d2078420686830d261a8c0198622803f0174013800d0636004400581e300260784004867701c2007402386a3006623aa00ec027001a0b6434b82690fe600243e681510d1a13ec472400d8016078c0138011001219dc00f869100760c6c006869307a2004e0b9804a801b078c1d0800d00c61ad4235400d80ca0c6c0bf800d0d0e004c10482dd05b60b0c02786970cf21a3404c801d0f760d1421281a102be10043ce86630cc216f42cc86210f3e113c1c48108803b05cc1a1879d02d610040188661070e188422784251161004e02e868703c2078c33f80130a8205cc34b801d058a01cc346401d8cfe1a5c343867900fa19743148892802719fc18d80130d0e1eec1a2843d02fa048c33c802d0039012e117834480770024013800b03aa00bc34b82dd03aa00bc34b82df058e19fc34386790cee007600e868c805f1a64011c68910b1007e34381d50cee027c0118697005e1a6401d868d054a0b6c00f403b858a0a8a017c67703c601c418d834507a608ba011c67703c6008c346831307a600ba011c0230ced00be0b4804b04360d12011c687013e0122005c0270022002401d86870016089401182a106261a3401780498d0e034c43e402f86261ea401e81f1036e00ba011c03b00161a1c00482250022203c138868d006e07c40e7801f81a619fa005c03b004e0044004867700161a5c00f82a700b60a8413a8273101e0124075813f004604ec211819d0301012613a84e3054e012409d82df010d016e33b801f007a07c415084e304ea09cc40782551151012e0cc81690689007e34b868706261a3416f82dd0cf219fc00ec09901a5002e01d8687004e0044004804b003a0bbc3d4831b0626007c0058199067e09b2005c67f0016100432d400b8cfe1f0c032800a803f0fb4189868d0e4a195c373807480171a3412e869909ea008439286570b8e1b9c03d82b70f92015429484810d26016c3c285a50346002a00ec04b0cfe0a84271880f039e07c400e801f0771021e47a8901076d01d6177831b0f2e1a62025c687075a008433b84a70096227c346825d09f601d4312862d0c52171c2d185bd0cba222c28e8099013a02441ed80ff0ae616240e381f50fed01d634381c108d1012e33b86870382082428983d110ae1a6418d814902e60d140b682ec8077009c3f78699007606dc0e686a3039619fc02586910c120e9416082d90d1a1a5c28084a700ea147432e86290dee11b203ac3a5108d012e01d86a30f0a1a4c00483cf0ced00ee1348011001207c401d828500661a4433b80af003a039c064403b842a009e01d80090cee1a3c014868704d2010434880010d32078430481d1050a002c39681cd001219dc34780410d2200a434380010d32009c35183a500960bac39c88fd010e06cc321404b874a009c1348507059a139435d836b090e049407d829f01d2033c0ee853c8077002433b868f00521a1c000869904d222040208691004e00440a4867500c600f40f881cd0d460a0c1758785074a141c27286bb06d6121c1db81810a42084429a4011801219dc025868f0002010401486990d221a1c134803b004e19d41b3873b05d600440f782848023141c13483670cea009c05887cf0c1204841d0801109ca118435580ac809707b402587170632094433f823b054e056c08b869905b21bc4343404b8e2e0c64128867f047607b4153867502b6012a039c4fb0335012e138868d09be1a5c25184fb10161a64025853c80e30f4c0b9403b83c2079c019c6090ffd008e407861b0046046a017c68d0d2e230c23485bf0d4900a600082b10115002601a868f00021a64019800904e207a41b34009805219fc012800909c6203c039876b0c45002601480350d1e00cc0008699070600e40178009000a041a017c0350d1e000434c8383007200a433f868d00661a8c343803b0016008c08680350d1e000434c8383007200941df81870cf20d6406980a3005e1a4201dc67f093e00d4347868700021a641c180390d1a06dc12285f505de11a4069862d011a178411e4033805200cc01283bf06b219fc01a868f01661a3403883ad00021a644078383007200ec34380a901f201d41b1834702021a5c28384ff079a05d2054c0a9001502ce40780350d1e000434c814307c20d9a01dc0d3011a028c01d867880e300d434780010d32203c1c180390cfe1a4405981f1029201c434687ab078202340698686816700d434780010d32203c1c1803903c2002c1478376806700a4019404b896609e2019c0330cfe))) (q (q (ReplayFast.packedGroup 6 0x1438b80e9021a009c34980d509e200f402182b304c601641e781250d22017c07d83450d46057c0df80c50b82160414b81d503e200ac1b088d301f9017e15980a880b3001402184a702561a1c0e088c700bd010e013868d05821a1c12d8754807b0024002805b0d26009c27880d500ea02743438099079e096c07585b30b721af4357829700961a340ec8089073a230c234822d08ce071420385e4800f016c07a8117001203c4002871701d204340808105020601840218693112204ac09283cf0d2203ec351819903ae00f4100807703e2067c0f2800700b10186002805b008601d44484043800a040434684fb020a066402d8009021a1a4c013804303ae170410088c30cb20fb428e405b822e0014086805b000a045c031800900c20412031c10d01fe03bc0b240618332033433b405b82ca065c33b4053833e0192021c2ef020215b431540258196035409c8692803b002409c80c70419005e0018676800b009c34780050cee003e1578160800b0a1c002800f0302005c3c58142802f003c002868f002e233c34340178f0601b41248513026e054c0bd88f1015e1a1c072836d01d2053c285400f804e003c3478287002b19dc02d8160801f00140058157001e1a1c05e8885076e0ee4068803f01ce043c056827b03fe041a002c015004a1a3c34880410cee01b43c1800b0d1600144678687059a0552002c0250d1e1a44020867700161a2c00a806d0f061a4c27888cf0d0e0b34346826305e200fc00284ff002e007434786910082009433b806d04de005413d806301621eac3d78283019605640ae811903aa12cc14c85c308e900760368783024608e408e4017807e002c08b815b03e60542002c0050172010a00ac0250d1e1a44020867700da1e0c001800b0d0e008409b80a30d161a6c10985b30c5e00540048141023a12cc1778649019604a200ac0410cee002c09b80030d0e1a2c34d8693042616cc010825b072a168c00e86bd0032156c2ed867d002a15e41ef842c802b084c2d9802104b60e542d1801d0d7a0064051855b0bb616e430086af0b76182c2ae860d0cfa15e42b785530bfa15a400a8493093a1bec1fa83e30262005c1d84015872a00842348467026a0d2406b838d0786005413040258d1e1a4405586910182018400487b5077e0094347868b0d2e003c34386a300f600fc2778053080a129c12280850df2195c331865d0cbe18bc2f086290c02119c29783490966092c093835505de11e419c864f02c617e203dc4df07e60322030c00b0d2e1a3c2538245001e1a1c349868b072a014c20280850cae198c32e860d0c5e1784314816700c2057c3a983390d1a0bbc1f980850cbe180429784b3024d018601f86930d1613c4253807b02b622943518061016207c40ea835908ea092c37c4167807e13c4212811702b6057c0f986f306720a2c1e183551065056e01f882f0f5d030634780c10016055e0018687001f1a5c007868a820f06fc0838109023105560048141023a08e41ec832b02b21eba0a7c18104ca053a029c053016a1eaa0a9c4490d2d039e0cf80e682a30d641b140ef81fe043401a8185045e078c38d82a10f7209d409e800901dd053e10681830241053635482310a0a0ae20a4c3030ffa214c35b4147822e1c5a0a2c0ff021a0d120a1c0bd007e099402141418012048a09fc04b0d190416082810300c5016e02d8676827b03fc08e413b85b21a1a09cc0090dc5034639880d1076d04a60a083ca801b195c33185bd001902b609480ac815304a405440598252016202bc12900ad04960948124824304a4090413785ee19e2099c13d0cf104b60c4867882570b5c33c40b5816a19e2093c53d0d31048e29a8698823b14e434c411b8a6e1a6208cc53b0d31045e0d78698821b05cc34c4109897e1a62083c3250d31041618f869882070c7434c4101862a1a6207fc31b0d3103e62a0869881e7143c34c40ed8a1a1a62009c2ab0025022e0e0808a81d70ab41eb401989e20062033c8db0dd1016e0d5868e805323342ad85db07ca19742dc85ab04b600a4122869f042e1f6417d806700b605e202ec8cd0ab619742d985c70d7a096c01082f109f601742cb86a5052a0f74250814681b30f9406c40e9834e1a62073c1fb06d90396014867681831a44055c0410ced01b60ba8698801b1b9c2e3825d0042003200dc81d0a2d00260d0869880070024345827708921a5c2e680750afa19e4347868d05e2098c27d849b0202201c2c280f70036195c08985c701da000a034c8b70c8a1652032c20503220db2007c25b0a2609dc111868f0d321a6c461800f00da1a3403481c10f22069412280c100ca04b42dc82fb05f21f6427c84f706ea16ac37d8067042d01b612d82f10d4a01b4055866280d31a3c13b869b0a26230c12d80e50cc6155433c80690c6a156c0a940e584ee1a6c00980e38aaa19e2070c2b7057207f408a836481bf07ec38a409b8136026434240c7829e031c39f80f08187030c33c40dd841610ac26240cd807201ec45240698bb619741f288df019a0bec034409d813a19e206cc81b0aa503460c68678819f05b433c401981b2006202dc16700b5032614280b5015900ce1a58032818b1964313849b1062098c27d859d0a3a0e4c41c40b38ea219fa02cc20900b1015e10480568163082412b40af895a19fa056c20905d5) (ReplayFast.packedGroup 6 0x91c01d4009804e001c00284f500121612003c697000a000434782d90016009c34b800500021a3c343825b000e0b1c346875501a600b404680b680130014275865f0c02197431486570dce18bc27a849f097219cc3ef86a10996132401880dc800f1a1c0e08021000a127c31f84b908d21bc41c583890c4a08fc31786e7106e00c4415800706ae10a4026830f004d001e2f485ed0bc615e427e842b0fbd0016003800900ea1a1c0078013000a0054200849b0a3e198c2de80eb004d003e00a86870cee005c0048007027e001c00480050026008412e800f0d2209740108343007e009c27d84010936147c32e86290cc6166432b862f0d7a0cbc3d5810b011a011406580b303aa11e423a82990d420d5412583050e42063c0b78300801f004c0038009000a100424d851f0cc2188432e86290cae18bc35e80270d22228401f800f02be064c29981050ce606dc0f881d5046e11e423a811906aa092c443400f91421eac007809f0089005e0048007027e004c002849b0c06197431486570c5e028c2ea81bd038a097427d8401014a134c26d400f868a0bbc082803903e2003c08540158012027400340138d2e002443e80068013005c00a8009000e00140958677002605ac24f8697004e01f420084fb04c6195c331865f100e18bc2cc86010376070c350808f005e05242a580f7022215c200bc00705b200560048687004e096c005802d0ea9003e06580148013127c0028007001200d434584ef001e1a1c09d869700fa195c32e862f0c5211a423381b703760d1c3ca869100660224009c2c10d19003e01a868b001200fc0e0889304b618b431485bd0cba09fc03e808d01461a5c34880f90f061eac0a5822b0a660414355810902350026481812d0d2e00240958686801307043d68050800f1a3c0078013000a001c004849f048a009c33b8697055e011a004c00f002e004c0038005093e006434880bd110a02b41dc826b0d2e0d1c1428009036e21e200cc007048a001424f800f002605c401386970012011c32b86630cba197c31785e10c52180419c8289051a0bec24f867308ce1bf40dd803309f2006a007c019001e19da00cc007048a001424f8017002605c400c8691017a221400f82cd004e0ee4372868d068e0a1417881b70d860ce200cc027059a1a34122817105e20ce42ee86010bb2189c2c885d70c5e171c13183fb093e11a435084670376070c297802f069212d435b80950299005e0098007000a1a1c0e08171004e0aac466855b0bb61dfa009c0130676009c34780070d0e004c0d282f10d3a1a3200ac1d50531004e013868f050e005400980190186001c34785e70d1a0bc434b84fb002e205a00cc68f0d22010433b869100261a3c0038245000a02d42f3868d0d2e0fe43a9801782be1eaa009c0070d0e009c0e0868f093e0aac0148696800f009c3478005000e005c224817b0d1a098c17881710d0e008415583af0fd6158434885d70bb2177435e85c70b62180436388cd011a028404981bd026a0094355873f0d260064009801d0482021c0388221099a0adc1c48072804b05c417882ab0fd617642d888cd0ac211f40ed87eb0bb216c43638093026a177430085d70b8e022c037811502221f8c00ec76501b5005e09b80068027124c24e87e3102214142ce40078d1e001c007c00f004d001e00386968013100428f40078d1e005c34380050012005c343849b0026005c343849b003a009c071868d000e017200ec0270936180c33185bd012e17840bb88cd026a0362009c4010a3e198c009802680130aac0134007838a06f4010825d09f61a9432b86630b7a09f4053807f0b450016002800705b2002443e82c70d1a00740778891017e1a1a00ec0070f060014086801d068a1c5c08b811c803b0014003801d00121e0c01582d912060bbc44886870d16009405d401d800a001c00e80088057043409e81470289007616c890301360b1c024868c80130014003810d0cee0b1c481868d032e21f401a813b003a1a440c0820d022e00240b280cd0209007605180d2800f1a5c002810d000e009c01b8119007a015c00e869301aa00ac03a82c1094e1a3427d83cf0d22010c0c2822f02120164029836c80b303cc0fd83a301be0eac09083ea8087043408c84b3068a0834107823b07da0e1c28d402b821a002c01386871122096c04c80eb008616cc2dc80a90d7a1abc4508261068a07540af86db00561a040f8401d80ae00f407a8037000a001c005810d023a137c26e84f301e603b41b6805900ea129c00e8691080a147432e81910c520f1c12183a70cd60a1200ec19f003901660028007006e043408e80ed01e60db41f9868d00ae00f40058687112202640c888c3040a0fb41164043821a010a02bc005019e00dc003810d023a03cc0768058807b00dc0028007004e043433b8197068a228425380790d2600f402b82c10d1a016c097869080b713ec2788395080a1474044865680b308cc1b64057821a02a4021c3f3023900f60cb87ab0266083201bc005000e043410c8104800f001408b8717000e03bc0a2400780b603d400281170e2e03a4004810d01e2001c01e8345019e08bc0cc81bf03e61a4c4488075058204941e7869101f61a8c08f803703be1824442806a806f07c401b836100ae1b94033838501220db201ec00700b603d408b800901e2)) (q (ReplayFast.packedGroup 3 0x3a009c007000a000404e868e8013001c00280010d1e02740048011800e0014000804b0d1d00263468009080a004c34380a30d8e08b42d98497094a171c008802680270014000868f000e01d2008c25d000a1404003830700d2013c11081a901c1003e3cf811301150036002800d044600fc0038005032e1eac44c804501660754011400d800a088c00380050cee009c00580750d0e224444c849b00961a3435283070019002600280010d1e2264003c00f075a001c004800509ea161432e8629093e12e440385c5100a119c0e182470101003e0038691004e001427584f50b0a195c37388070b8a1d7c00881bb0386) (ReplayFast.packedGroup 2 0x5868b000e0014111887d00261a5c00080050f36195c37384f500221a34183875e80030034348800300120014000868f000e002c03a802c80070014000868f000e226400380030d0e009c00980a300221a34002830704b6008424d885901ee195c33185c70dce16f402780550106)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295635 : (runProg 6 (evenMask 217) (s2295635,get4 s2295635 0) p2295635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h94 h100 h116 h122 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2295635 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1051,Z2345,Z3706⟩,⟨(R u1 Z398 1),(R (R Z1314 u30 30) u58 58),(R u37 Z2716 37),Z4017⟩,⟨Z577,Z1563,(R u57 Z3118 57),Z577⟩,⟨Z790,(R u101 Z1937 101),Z3433,Z790⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1141 7),Z2373,Z3762⟩,⟨Z457,(R (R Z1389 u92 92) u123 123),(R u56 Z2767 56),Z457⟩,⟨(R Z646 u69 69),Z1590,(R u94 Z3200 94),(R Z646 u69 69)⟩,⟨Z809,(R u121 Z2093 121),Z3501,Z809⟩⟩,⟨⟨Z247,(R u56 Z1191 56),(R Z2430 u103 103),Z3828⟩,⟨Z484,(R u94 Z1527 94),(R (R (R Z2855 u103 103) u115 115) u120 120),Z484⟩,⟨Z705,Z1641,Z3294,Z705⟩,⟨(R u50 Z882 50),(R u44 Z2172 44),Z3574,(R u50 Z882 50)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1245 57),(R u121 Z2532 121),Z3878⟩,⟨Z525,(R u94 Z1543 94),(R u121 Z2942 121),Z525⟩,⟨Z759,(R u116 (R u100 Z1860 100) 116),Z3341,Z759⟩,⟨(R u84 Z945 84),(R u37 Z2291 37),Z3619,(R u84 Z945 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1076,Z2351,Z3712⟩,⟨(R u65 Z430 65),Z1342,(R u101 Z2740 101),Z4035⟩,⟨(R (R Z596 u92 92) u108 108),Z1568,(R u121 Z3136 121),(R (R Z596 u92 92) u108 108)⟩,⟨Z796,(R u56 Z2025 56),Z3445,Z796⟩⟩,⟨⟨Z87,(R u7 Z1149 7),Z2388,Z3778⟩,⟨Z467,(R Z1393 u123 123),Z2773,Z467⟩,⟨Z652,Z1598,(R Z3233 u64 64),Z652⟩,⟨(R u1 Z823 1),(R u121 Z2106 121),Z3528,(R u1 Z823 1)⟩⟩,⟨⟨Z267,(R u56 Z1202 56),(R u44 Z2442 44),Z3835⟩,⟨Z488,(R u94 Z1531 94),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z488⟩,⟨(R u7 Z719 7),(R u50 Z1729 50),Z3317,(R u7 Z719 7)⟩,⟨(R u84 Z891 84),(R (R Z2220 u108 108) u123 123),Z3591,(R u84 Z891 84)⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z1265 121),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3882⟩,⟨Z535,(R u94 Z1547 94),(R u57 Z3011 57),Z535⟩,⟨Z770,(R u101 Z1892 101),Z3372,Z770⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u101 Z2316 101),Z3644,(R u116 (R u84 Z1000 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1092,Z2362,Z3727⟩,⟨Z443,Z1358,Z2753,(R (R Z4137 u60 60) u124 124)⟩,⟨Z602,Z1579,(R u121 Z3144 121),Z602⟩,⟨Z800,(R u100 Z2055 100),Z3452,Z800⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1169 71),(R Z2408 u39 39),Z3786⟩,⟨Z476,Z1406,(R (R Z2805 u114 114) u120 120),Z476⟩,⟨(R Z677 u30 30),Z1611,Z3247,(R Z677 u30 30)⟩,⟨(R u65 Z849 65),(R Z2142 u58 58),Z3545,(R u65 Z849 65)⟩⟩,⟨⟨Z287,(R u84 Z1219 84),Z2465,Z3861⟩,⟨Z499,(R u94 Z1535 94),(R u57 Z2919 57),Z499⟩,⟨(R u71 Z739 71),(R u100 Z1753 100),Z3324,(R u71 Z739 71)⟩,⟨(R u84 Z904 84),(R u44 Z2230 44),Z3610,(R u84 Z904 84)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1274 121),(R u51 Z2613 51),Z3942⟩,⟨(R Z544 u67 67),Z1554,(R u57 Z3015 57),(R Z544 u67 67)⟩,⟨Z774,(R u37 Z1906 37),Z3384,Z774⟩,⟨(R (R u84 Z1017 84) u92 92),Z2333,Z3663,(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1125,Z2369,Z3755⟩,⟨Z452,Z1367,Z2762,(R (R Z4166 u60 60) u124 124)⟩,⟨(R Z625 u5 5),Z1585,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z625 u5 5)⟩,⟨Z804,(R u57 Z2074 57),Z3458,Z804⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1175 71),Z2415,Z3801⟩,⟨Z480,(R Z1470 u30 30),(R u56 (R u51 Z2811 51) 56),Z480⟩,⟨(R u94 Z690 94),(R (R Z1630 u30 30) u64 64),(R Z3260 u123 123),(R u94 Z690 94)⟩,⟨Z869,(R (R Z2167 u108 108) u122 122),Z3568,Z869⟩⟩,⟨⟨(R Z298 u69 69),Z1235,(R Z2483 u108 108),Z3874⟩,⟨Z512,(R u94 Z1539 94),(R u57 Z2925 57),Z512⟩,⟨(R u71 Z748 71),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3331,(R u71 Z748 71)⟩,⟨(R u51 Z932 51),Z2276,Z3615,(R u51 Z932 51)⟩⟩,⟨⟨Z387,Z1302,(R (R u51 (R Z2618 u49 49) 51) u52 52),(R (R Z3977 u60 60) u124 124)⟩,⟨(R u44 Z559 44),Z1558,(R u57 Z3111 57),(R u44 Z559 44)⟩,⟨Z780,(R u37 Z1912 37),Z3390,Z780⟩,⟨Z1038,Z2341,Z3689,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1062,Z2346,Z3707⟩,⟨(R u65 Z415 65),(R u94 Z1331 94),(R Z2722 u49 49),Z4019⟩,⟨Z583,Z1564,(R u57 Z3123 57),Z583⟩,⟨Z791,(R u101 Z1939 101),Z3434,Z791⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1143 7),Z2374,Z3763⟩,⟨Z459,(R (R Z1390 u92 92) u123 123),(R u56 Z2768 56),Z459⟩,⟨(R Z647 u69 69),Z1592,(R Z3205 u122 122),(R Z647 u69 69)⟩,⟨Z811,(R u121 Z2096 121),Z3519,Z811⟩⟩,⟨⟨Z261,Z1196,(R Z2432 u103 103),Z3829⟩,⟨Z485,(R u94 Z1528 94),(R u56 Z2862 56),Z485⟩,⟨(R u7 Z707 7),(R u94 Z1648 94),Z3300,(R u7 Z707 7)⟩,⟨(R u50 Z883 50),Z2196,Z3577,(R u50 Z883 50)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1248 57),(R (R (R Z2537 u97 97) u114 114) u115 115),Z3879⟩,⟨Z526,(R u94 Z1544 94),(R u121 Z2944 121),Z526⟩,⟨Z761,(R (R u100 Z1866 100) u108 108),Z3351,Z761⟩,⟨(R u84 Z948 84),(R u37 Z2296 37),Z3620,(R u84 Z948 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1077,Z2356,Z3713⟩,⟨Z436,Z1347,(R u101 Z2742 101),(R (R Z4047 u60 60) u124 124)⟩,⟨(R (R Z597 u92 92) u108 108),Z1569,(R u121 Z3137 121),(R (R Z597 u92 92) u108 108)⟩,⟨Z797,(R u56 Z2031 56),Z3446,Z797⟩⟩,⟨⟨Z141,Z1151,Z2392,Z3780⟩,⟨Z469,Z1395,Z2788,Z469⟩,⟨(R Z673 u30 30),Z1600,(R Z3234 u64 64),(R Z673 u30 30)⟩,⟨(R Z833 u49 49),(R u121 Z2109 121),Z3531,(R Z833 u49 49)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1203 u20 20),(R u44 Z2446 44),Z3837⟩,⟨Z493,(R u94 Z1532 94),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z493⟩,⟨(R u7 Z720 7),(R u50 Z1732 50),Z3319,(R u7 Z720 7)⟩,⟨(R u84 Z892 84),(R (R Z2221 u108 108) u123 123),Z3593,(R u84 Z892 84)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1268 121),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3883⟩,⟨Z538,(R u94 Z1550 94),(R u57 Z3012 57),Z538⟩,⟨Z771,(R u101 Z1901 101),Z3373,Z771⟩,⟨(R u84 Z1002 84),Z2325,Z3645,(R u84 Z1002 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1098 u30 30),Z2366,Z3739⟩,⟨Z446,Z1363,(R u56 (R u50 Z2754 50) 56),(R (R Z4144 u60 60) u124 124)⟩,⟨Z605,Z1580,Z3158,Z605⟩,⟨Z801,Z2064,Z3454,Z801⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1171 71),Z2409,Z3787⟩,⟨Z477,Z1447,Z2806,Z477⟩,⟨(R Z678 u30 30),(R Z1627 u30 30),Z3253,(R Z678 u30 30)⟩,⟨(R u65 Z856 65),Z2161,Z3563,(R u65 Z856 65)⟩⟩,⟨⟨Z289,(R u84 Z1220 84),Z2470,Z3866⟩,⟨Z500,(R u94 Z1536 94),(R u57 Z2921 57),Z500⟩,⟨(R u71 Z740 71),(R (R Z1763 u97 97) u114 114),Z3325,(R u71 Z740 71)⟩,⟨(R Z915 u114 114),(R u44 Z2236 44),Z3611,(R Z915 u114 114)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1276 121),(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3943⟩,⟨(R Z545 u67 67),Z1555,Z3105,(R Z545 u67 67)⟩,⟨Z775,(R u37 Z1907 37),Z3385,Z775⟩,⟨Z1025,Z2335,Z3665,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1129,Z2370,Z3756⟩,⟨Z453,Z1378,(R u56 (R u50 Z2764 50) 56),Z453⟩,⟨Z626,Z1586,(R (R Z3182 u30 30) u64 64),Z626⟩,⟨Z805,(R u57 Z2076 57),Z3469,Z805⟩⟩,⟨⟨(R u100 Z185 100),Z1182,Z2418,Z3823⟩,⟨Z481,(R Z1471 u30 30),(R u56 (R u51 Z2813 51) 56),Z481⟩,⟨(R u94 Z694 94),(R Z1631 u64 64),(R Z3262 u123 123),(R u94 Z694 94)⟩,⟨(R u50 Z871 50),(R Z2168 u122 122),Z3569,(R u50 Z871 50)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1239 57),(R Z2484 u108 108),Z3875⟩,⟨(R Z515 u3 3),(R u94 Z1540 94),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z515 u3 3)⟩,⟨(R u71 Z749 71),(R u100 Z1845 100),Z3333,(R u71 Z749 71)⟩,⟨(R u51 Z935 51),(R u37 Z2281 37),Z3616,(R u51 Z935 51)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1310 u30 30) u58 58),(R u51 (R Z2620 u49 49) 51),Z4001⟩,⟨(R u44 Z565 44),Z1559,(R u57 Z3112 57),(R u44 Z565 44)⟩,⟨Z785,(R u37 Z1914 37),Z3412,Z785⟩,⟨Z1041,Z2342,Z3691,Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1072 u69 69),Z2348,Z3708⟩,⟨(R u65 Z418 65),(R (R Z1338 u92 92) u122 122),(R u101 Z2729 101),Z4025⟩,⟨(R Z593 u92 92),Z1565,(R u57 Z3124 57),(R Z593 u92 92)⟩,⟨Z794,Z1957,Z3439,Z794⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1145 7),Z2382,Z3775⟩,⟨Z460,(R (R Z1391 u92 92) u123 123),(R u50 Z2770 50),Z460⟩,⟨(R Z649 u69 69),Z1594,Z3211,(R Z649 u69 69)⟩,⟨(R u1 Z814 1),(R u121 Z2100 121),Z3524,(R u1 Z814 1)⟩⟩,⟨⟨Z262,(R u56 Z1197 56),Z2435,Z3830⟩,⟨Z486,(R u94 Z1529 94),(R u56 Z2869 56),Z486⟩,⟨(R u7 Z714 7),(R Z1657 u92 92),Z3306,(R u7 Z714 7)⟩,⟨(R u50 Z884 50),(R (R Z2217 u108 108) u123 123),Z3579,(R u50 Z884 50)⟩⟩,⟨⟨Z334,(R u57 Z1250 57),(R u50 Z2560 50),Z3880⟩,⟨Z529,(R u94 Z1545 94),(R (R (R u121 Z2945 121) u122 122) u123 123),Z529⟩,⟨Z764,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3352,Z764⟩,⟨(R (R Z969 u67 67) u115 115),Z2299,Z3632,(R (R Z969 u67 67) u115 115)⟩⟩⟩,⟨⟨⟨Z35,Z1079,Z2358,Z3716⟩,⟨Z440,Z1348,(R u101 Z2745 101),(R (R Z4062 u60 60) u124 124)⟩,⟨(R (R Z598 u92 92) u108 108),Z1571,(R u121 Z3142 121),(R (R Z598 u92 92) u108 108)⟩,⟨Z798,(R (R Z2033 u36 36) u39 39),Z3449,Z798⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u71 Z1163 71),(R Z2406 u39 39),Z3783⟩,⟨Z470,Z1397,Z2799,Z470⟩,⟨(R Z675 u30 30),Z1603,(R Z3235 u64 64),(R Z675 u30 30)⟩,⟨(R u65 Z840 65),Z2117,Z3534,(R u65 Z840 65)⟩⟩,⟨⟨(R Z270 u5 5),(R u84 Z1209 84),(R u44 Z2448 44),Z3841⟩,⟨Z496,(R u94 Z1533 94),(R (R u56 Z2883 56) u64 64),Z496⟩,⟨(R u7 Z722 7),(R (R Z1734 u33 33) u36 36),Z3321,(R u7 Z722 7)⟩,⟨(R u84 Z901 84),(R u44 Z2224 44),Z3596,(R u84 Z901 84)⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1270 121),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3884⟩,⟨(R Z540 u67 67),(R u94 Z1551 94),(R u57 (R u51 Z3013 51) 57),(R Z540 u67 67)⟩,⟨Z772,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3375,Z772⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2329,Z3651,(R u116 (R u84 Z1003 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1100 u30 30),Z2367,Z3741⟩,⟨Z447,Z1364,(R u56 Z2755 56),(R (R Z4150 u60 60) u124 124)⟩,⟨Z609,Z1583,(R (R Z3179 u58 58) u64 64),Z609⟩,⟨Z802,(R u57 Z2067 57),Z3455,Z802⟩⟩,⟨⟨(R u100 Z182 100),(R u71 Z1172 71),Z2411,Z3789⟩,⟨Z478,(R Z1468 u30 30),(R u56 (R u51 Z2807 51) 56),Z478⟩,⟨(R u94 Z681 94),(R (R Z1628 u30 30) u64 64),(R Z3258 u123 123),(R u94 Z681 94)⟩,⟨Z859,(R (R Z2164 u108 108) u122 122),Z3564,Z859⟩⟩,⟨⟨Z293,(R u84 Z1225 84),Z2477,Z3868⟩,⟨Z503,(R u94 Z1537 94),(R u57 Z2922 57),Z503⟩,⟨(R u71 Z742 71),Z1765,Z3327,(R u71 Z742 71)⟩,⟨Z917,(R (R u44 (R Z2244 u36 36) 44) u60 60),Z3613,Z917⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1277 121),(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3945⟩,⟨Z546,Z1556,(R u57 Z3106 57),Z546⟩,⟨Z777,(R u37 Z1910 37),Z3386,Z777⟩,⟨Z1028,Z2336,Z3666,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1132 7),Z2371,Z3757⟩,⟨Z454,Z1381,(R u56 (R u50 Z2765 50) 56),Z454⟩,⟨Z628,Z1588,(R (R Z3183 u30 30) u58 58),Z628⟩,⟨Z806,(R u57 Z2080 57),Z3477,Z806⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1184,Z2420,Z3826⟩,⟨Z482,(R Z1472 u30 30),(R u56 Z2815 56),Z482⟩,⟨(R u94 Z697 94),(R (R Z1632 u30 30) u64 64),(R Z3263 u123 123),(R u94 Z697 94)⟩,⟨(R u50 Z873 50),(R (R Z2169 u108 108) u122 122),Z3570,(R u50 Z873 50)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1242 57),(R Z2486 u108 108),Z3876⟩,⟨Z522,(R u94 Z1541 94),(R u121 Z2940 121),Z522⟩,⟨(R u71 Z751 71),(R u116 (R u100 Z1847 100) 116),Z3337,(R u71 Z751 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R u37 Z2285 37),Z3617,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1311 u30 30) u58 58),Z2700,Z4009⟩,⟨Z567,Z1560,(R u57 Z3116 57),Z567⟩,⟨Z787,(R u101 Z1933 101),Z3424,Z787⟩,⟨(R Z1046 u5 5),Z2343,Z3696,(R Z1046 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1075 u69 69),Z2349,Z3710⟩,⟨(R u65 Z424 65),Z1341,(R u101 Z2738 101),(R (R Z4031 u60 60) u124 124)⟩,⟨(R (R Z595 u92 92) u108 108),Z1566,(R u121 Z3132 121),(R (R Z595 u92 92) u108 108)⟩,⟨Z795,Z2011,Z3443,Z795⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1148 7),Z2385,Z3776⟩,⟨Z462,(R (R Z1392 u92 92) u123 123),(R u50 Z2771 50),Z462⟩,⟨(R Z651 u69 69),Z1597,(R Z3232 u64 64),(R Z651 u69 69)⟩,⟨(R u1 Z817 1),(R u121 Z2102 121),Z3525,(R u1 Z817 1)⟩⟩,⟨⟨Z264,(R u56 Z1198 56),(R u44 Z2440 44),Z3833⟩,⟨Z487,(R u94 Z1530 94),(R u56 Z2875 56),Z487⟩,⟨(R u7 Z716 7),Z1712,(R (R Z3316 u120 120) u124 124),(R u7 Z716 7)⟩,⟨(R Z885 u20 20),(R (R Z2219 u108 108) u123 123),Z3589,(R Z885 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z1251 57),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3881⟩,⟨Z531,(R u94 Z1546 94),(R u57 (R u51 Z3010 51) 57),Z531⟩,⟨Z768,(R u101 Z1891 101),Z3359,Z768⟩,⟨(R u84 Z997 84),(R u101 Z2311 101),Z3635,(R u84 Z997 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1088,Z2361,Z3726⟩,⟨Z441,Z1355,Z2748,(R (R Z4076 u60 60) u124 124)⟩,⟨Z599,Z1572,(R u121 Z3143 121),Z599⟩,⟨Z799,(R u100 Z2048 100),Z3451,Z799⟩⟩,⟨⟨Z178,(R u71 Z1167 71),(R Z2407 u39 39),Z3784⟩,⟨Z472,Z1400,(R (R Z2801 u114 114) u120 120),Z472⟩,⟨(R Z676 u30 30),Z1606,(R Z3236 u64 64),(R Z676 u30 30)⟩,⟨(R u65 Z847 65),(R u44 Z2130 44),Z3540,(R u65 Z847 65)⟩⟩,⟨⟨Z285,(R u84 Z1213 84),(R Z2459 u64 64),Z3854⟩,⟨Z497,(R u94 Z1534 94),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z497⟩,⟨(R u71 Z736 71),(R u100 Z1749 100),Z3322,(R u71 Z736 71)⟩,⟨(R u84 Z902 84),(R u44 Z2227 44),Z3609,(R u84 Z902 84)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1271 121),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3886⟩,⟨(R Z541 u67 67),Z1553,(R u57 (R u51 Z3014 51) 57),(R Z541 u67 67)⟩,⟨Z773,Z1905,Z3382,Z773⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2332,Z3661,(R u116 (R u84 Z1009 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1102 u30 30),Z2368,Z3746⟩,⟨Z450,Z1365,(R u50 Z2758 50),(R (R Z4165 u60 60) u124 124)⟩,⟨(R Z621 u5 5),Z1584,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z621 u5 5)⟩,⟨Z803,(R u57 Z2070 57),Z3456,Z803⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u71 Z1174 71),Z2414,Z3792⟩,⟨Z479,(R Z1469 u30 30),(R u56 Z2808 56),Z479⟩,⟨(R u94 Z688 94),(R (R Z1629 u30 30) u64 64),(R Z3259 u123 123),(R u94 Z688 94)⟩,⟨Z864,(R (R Z2166 u108 108) u122 122),Z3566,Z864⟩⟩,⟨⟨(R Z294 u69 69),(R Z1232 u120 120),(R Z2482 u108 108),Z3873⟩,⟨Z509,(R u94 Z1538 94),(R u57 Z2924 57),Z509⟩,⟨(R u71 Z745 71),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3328,(R u71 Z745 71)⟩,⟨(R u51 Z930 51),(R (R u44 (R Z2247 u36 36) 44) u60 60),Z3614,(R u51 Z930 51)⟩⟩,⟨⟨Z386,Z1288,(R (R u51 (R Z2617 u49 49) 51) u52 52),(R (R Z3957 u60 60) u124 124)⟩,⟨(R u44 Z550 44),Z1557,(R u57 Z3110 57),(R u44 Z550 44)⟩,⟨Z778,(R u37 Z1911 37),Z3388,Z778⟩,⟨Z1034,Z2339,Z3670,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1137 7),Z2372,Z3759⟩,⟨Z456,Z1384,(R u56 (R u50 Z2766 50) 56),Z456⟩,⟨Z635,Z1589,(R (R (R Z3184 u30 30) u58 58) u64 64),Z635⟩,⟨Z808,(R Z2086 u33 33),Z3495,Z808⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u56 Z1186 56),Z2427,Z3827⟩,⟨Z483,Z1499,Z2847,Z483⟩,⟨Z700,(R u94 Z1636 94),Z3293,Z700⟩,⟨Z881,Z2170,Z3572,Z881⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1244 57),(R Z2487 u108 108),Z3877⟩,⟨Z523,(R u94 Z1542 94),(R u121 Z2941 121),Z523⟩,⟨Z758,(R u116 (R u100 Z1850 100) 116),Z3339,Z758⟩,⟨(R u84 Z944 84),(R u37 Z2290 37),Z3618,(R u84 Z944 84)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z1313 u30 30) u58 58),(R u37 Z2710 37),(R (R Z4014 u60 60) u124 124)⟩,⟨Z573,Z1562,(R u57 Z3117 57),Z573⟩,⟨Z788,(R u101 Z1936 101),Z3427,Z788⟩,⟨(R Z1049 u5 5),Z2344,Z3701,(R Z1049 u5 5)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295635 ok2295635)
