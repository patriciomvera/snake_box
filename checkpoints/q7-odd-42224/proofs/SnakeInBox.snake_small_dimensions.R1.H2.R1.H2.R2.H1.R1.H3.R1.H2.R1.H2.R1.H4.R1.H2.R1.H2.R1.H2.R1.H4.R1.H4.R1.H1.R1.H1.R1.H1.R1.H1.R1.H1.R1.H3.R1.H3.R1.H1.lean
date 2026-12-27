import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2293097 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 131955757547606) (lf 141839281831940) (lf 141839281831940)) (lf 99517413499043) (lf 1941645) (lf 3178765)) (node (lf 82209907429036952849055752) (lf 4228243499) (lf 136903762026649) (lf 3424567)) (node (lf 963870386419859607) (lf 12148056213) (lf 6913024035) (lf 3375457)) (node (lf 14966579351) (lf 106115691372719) (lf 62129856946225) (lf 109961632350236))) (node (node (lf 78582687194285503361908741) (lf 10846928735012546469922) (lf 6107603027) (lf 3326231)) (node (lf 29138736029715) (lf 62125695688749) (lf 53332555816989) (lf 3506497)) (node (lf 10805780629) (lf 12953510057) (lf 1612349146650951718) (lf 3391851)) (node (lf 53328528744465) (lf 5704851525) (lf 203416228479026) (lf 136350717116456))) (node (node (lf 9740205143287027277828) (lf 1333088032240467976) (lf 120960776315028) (lf 3244321)) (node (lf 83418980732527781374738436) (lf 91882494649641645491191824) (lf 6510338139) (lf 3162443)) (node (lf 51129505521685) (lf 864791196094234776) (lf 136904835670185) (lf 3252619)) (node (lf 7084274890716363292816) (lf 15436792007) (lf 25636487262) (lf 126455917625396))) (node (node (lf 385055) (lf 90671650296583557193433100) (lf 122060220711062) (lf 3457325)) (node (lf 1237015) (lf 3691421747) (lf 1585320401457348688) (lf 3539285)) (node (lf 8117414157133615890572) (lf 12953559221) (lf 1957999) (lf 3506559)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 3260675) (lf 1835104)))) (node (node (node (node (lf 10872832132) (lf 136355548954736) (lf 10872832132) (lf 10872832132)) (lf 810740302977712260) (lf 53331750363153) (lf 3244303)) (node (lf 11879587985) (lf 11879702699) (lf 136903761928345) (lf 3195197)) (node (lf 13745439023113) (lf 34638307581975) (lf 7315431461) (lf 3514795)) (node (lf 35736342749213) (lf 35738356260897) (lf 1657386792661942320) (lf 131951865233436))) (node (node (lf 13221666949) (lf 127004935774371) (lf 12470404365078758055954) (lf 3473689)) (node (lf 46732801122323) (lf 35737416605737) (lf 1567303803656110108) (lf 3195205)) (node (lf 7969714099905612644488) (lf 16711606441) (lf 1071984270166769830) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 1459212463588810756) (lf 3080313) (lf 105564659515436))) (node (node (lf 110512261243017) (lf 15637815465) (lf 47834326425623) (lf 3457315)) (node (lf 117108525670547) (lf 132503030849705) (lf 6376087639) (lf 3293515)) (node (lf 85835946946058649289785356) (lf 1116998272919339160) (lf 7449960547) (lf 3449251)) (node (lf 1335331) (lf 44535120437257) (lf 17249018097) (lf 105565330604086))) (node (node (lf 1433759) (lf 90673421238059478307602444) (lf 119311441764505) (lf 3260721)) (node (lf 30238650343447) (lf 3691405331) (lf 141302345441489) (lf 3490135)) (node (lf 6375596059) (lf 12685058221) (lf 7584211047) (lf 98966247473176)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 3350935) (lf 109964048269376)))) (node (node (node (lf 2483101701) (lf 30239321546787) (lf 1513271053890756624) (lf 3457297)) (node (lf 3422740499) (lf 12819226795) (lf 9150593986187843141784) (lf 3326269)) (node (lf 1261021641035644936) (lf 1396149973036613654) (lf 1603340847549022244) (lf 3457381)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 9445818464107210014928) (lf 100066832859176))) (node (node (lf 22541666164741) (lf 127005875364007) (lf 51132995510293) (lf 3244315)) (node (lf 29138736029701) (lf 62126769446957) (lf 1843421) (lf 3227975)) (node (lf 1270064574955216914) (lf 16711688373) (lf 132506789404873) (lf 3408241)) (node (lf 123708011454623) (lf 1630279) (lf 17249018073) (lf 131952938975276))) (node (node (lf 24740957888517) (lf 58826892337187) (lf 1540278906820018198) (lf 3309863)) (node (lf 117108525703317) (lf 106114751766673) (lf 123710025162911) (lf 3244369)) (node (lf 85837127663781805736230924) (lf 35738221977629) (lf 7584194667) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 1477224663142154248) (lf 17248952513) (lf 123157516910646))) (node (node (lf 3288473613) (lf 8707655931444491223180) (lf 136903762043081) (lf 3375413)) (node (lf 47832447049751) (lf 29140480991253) (lf 9445746397716005191840) (lf 3178845)) (node (lf 86441664369572614550798358) (lf 1564735) (lf 7449960495) (lf 131951596797976)) (node (lf 3557105701) (lf 1712325) (lf 3482023) (lf 116561655005256)))) (node (node (node (lf 4630618117) (lf 56628540153895) (lf 16175079633) (lf 3277077)) (node (lf 10403111059) (lf 16040583343) (lf 6241869851) (lf 3375425)) (node (lf 10268893333) (lf 12953510069) (lf 61029808136231) (lf 3424615)) (node (lf 35736342732817) (lf 17248559281) (lf 9445818463007429755056) (lf 116559507521576))) (node (node (lf 40133852274697) (lf 26940786663433) (lf 1531274456545656852) (lf 3522845)) (node (lf 46731190509573) (lf 62125695639569) (lf 14832803997) (lf 3408201)) (node (lf 18143888236565) (lf 12953395353) (lf 128108608430249) (lf 3506545)) (node (lf 123708011454621) (lf 179227241136199) (lf 1941693) (lf 105565196386356))) (node (node (lf 11611119757) (lf 1417261) (lf 999917878962077846) (lf 3457321)) (node (lf 117108525670533) (lf 132503030800529) (lf 53332690051153) (lf 3391829)) (node (lf 8117288054694580748428) (lf 1423172670715232284) (lf 1639371844329750572) (lf 3383707)) (node (lf 93469629776035) (lf 114912455614601) (lf 3187075) (lf 1572928))) (node (node (lf 5435957257) (lf 1433647) (lf 136904298930389) (lf 3506485)) (node (lf 118209782161559) (lf 1387137825643986964) (lf 843875) (lf 3211615)) (node (lf 14966595743) (lf 4362592287) (lf 16108085422) (lf 98966515908636)) (node (lf 3020201989) (lf 1941701) (lf 3178761) (lf 136352864600136))))) (node (node (node (node (node (lf 1204357) (lf 136353804124246) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 1062970472298741900) (lf 3244301)) (node (lf 9731940489) (lf 4228243495) (lf 136904298930377) (lf 3473719)) (node (lf 963870386419851410) (lf 103366241058964) (lf 7181459491) (lf 3408225)) (node (lf 14966841503) (lf 106115691372703) (lf 62129856716849) (lf 116558702215196))) (node (node (lf 13221568645) (lf 10847144907794660253730) (lf 5704933395) (lf 3375385)) (node (lf 46730922074131) (lf 35737416622121) (lf 51133398294557) (lf 3522881)) (node (lf 14563877013) (lf 12953510041) (lf 131407143297191) (lf 3178861)) (node (lf 53330676293657) (lf 46734143692805) (lf 2039929) (lf 98967589650476))) (node (node (lf 9740205152083120300036) (lf 1333091880732508168) (lf 118761551593620) (lf 3277089)) (node (lf 86321931657363) (lf 97318524526761) (lf 6510338135) (lf 3195211)) (node (lf 51129505521677) (lf 1116998272919437480) (lf 1117024664621465768) (lf 3375481)) (node (lf 8265006124671624773784) (lf 1646665) (lf 25636487230) (lf 131953475846196))) (node (node (lf 148437157003280) (lf 90673421238059478307651620) (lf 123709622509781) (lf 3522861)) (node (lf 17044108140563) (lf 3557187619) (lf 1585320401457348640) (lf 3359063)) (node (lf 2214846487) (lf 106115557073053) (lf 62129856929895) (lf 3539327)) (node (lf 29140078338083) (lf 7969930299079227113608) (lf 3285391) (lf 1884262)))) (node (node (node (lf 1089541) (lf 810742502202318980) (lf 62128917192721) (lf 3260687)) (node (lf 1204243) (lf 11879702695) (lf 9150593986187843240136) (lf 3244349)) (node (lf 18143619751945) (lf 1396149973036711974) (lf 195720318304324) (lf 3539297)) (node (lf 53328528793629) (lf 35738221944865) (lf 1657386792527724592) (lf 136349911810076))) (node (node (lf 13221798021) (lf 127005875314855) (lf 1744981) (lf 3490073)) (node (lf 15944596496389) (lf 26941055115281) (lf 15101305045) (lf 3227973)) (node (lf 1269787) (lf 16711606425) (lf 127558852591782) (lf 3309935)) (node (lf 88521357631641) (lf 14295834821) (lf 3080313) (lf 109962706092076))) (node (node (lf 756688309946753156) (lf 8560081976655523119240) (lf 52232641372183) (lf 3178789)) (node (lf 117110136283283) (lf 106114751766697) (lf 6376087583) (lf 3342667)) (node (lf 85837127537679366701088780) (lf 1116998272785121432) (lf 7449960491) (lf 3473785)) (node (lf 2617548835) (lf 1477224663142154308) (lf 17249018081) (lf 109963377180726))) (node (node (lf 11678236816) (lf 103915728511117) (lf 123709622509769) (lf 3309873)) (node (lf 47830836387863) (lf 11289650596080848748562) (lf 141302345441441) (lf 3539287)) (node (lf 4228112407) (lf 12685058205) (lf 62129856897071) (lf 100065759117336)) (node (lf 24741763391493) (lf 8560262142083443753096) (lf 3391749) (lf 117660629778496)))) (node (node (node (lf 4630585349) (lf 56627600613411) (lf 12396716473473078722576) (lf 3490065)) (node (lf 82814444134824463330082835) (lf 16040452267) (lf 9150593986187708924056) (lf 3277119)) (node (lf 1261025489527685128) (lf 12819292311) (lf 195720318058532) (lf 3506533)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 9445818464107210014896) (lf 1376296))) (node (node (lf 40133852209157) (lf 819750800968704162) (lf 1531274456545771588) (lf 3277083)) (node (lf 46730922074117) (lf 62125695672337) (lf 15101304989) (lf 3260743)) (node (lf 10604478619) (lf 12148088985) (lf 132506789404841) (lf 3441009)) (node (lf 88521223381137) (lf 56630687899719) (lf 16712016089) (lf 136350985551916))) (node (node (lf 1206980094371930116) (lf 1342130966160039970) (lf 1540282755446259734) (lf 3375401)) (node (lf 117108257235077) (lf 132504104607917) (lf 15034212510) (lf 3342673)) (node (lf 88521223348365) (lf 35738221912093) (lf 62129722712109) (lf 3219847)) (node (lf 11208532131) (lf 1477224663142137864) (lf 17248821441) (lf 126456051843126))) (node (node (lf 5435957261) (lf 8707709976289488486540) (lf 119311441666201) (lf 3391797)) (node (lf 10256632915856673923090) (lf 33538661720085) (lf 9445746397716005126304) (lf 3195229)) (node (lf 10805829787) (lf 35738356211759) (lf 7449927727) (lf 136349643374616)) (node (lf 2751766533) (lf 1810641) (lf 3514795) (lf 117661166649416)))) (node (node (node (lf 2483200005) (lf 30239724199971) (lf 132506252353737) (lf 3211543)) (node (lf 84672462880915) (lf 1450033) (lf 12765570287955625000986) (lf 3408193)) (node (lf 119307280507029) (lf 12282405033) (lf 1612349146651181126) (lf 3457383)) (node (lf 53328528777233) (lf 17248559265) (lf 811091) (lf 117659019165736))) (node (node (lf 40134926016521) (lf 26940786647049) (lf 119311307415701) (lf 3440927)) (node (lf 46732801187861) (lf 62126769446929) (lf 1810589) (lf 3424585)) (node (lf 51129505521691) (lf 16711688361) (lf 136905372803273) (lf 3539313)) (node (lf 123705863905425) (lf 127008023060679) (lf 1810621) (lf 109963242962996))) (node (node (lf 774704907479523460) (lf 33538393350181) (lf 122060287959190) (lf 3522857)) (node (lf 117110136348821) (lf 132504104607889) (lf 53332690051105) (lf 3424597)) (node (lf 8117414157133615939732) (lf 1423172670715166748) (lf 1974509) (lf 3408255)) (node (lf 1351717) (lf 128107668906183) (lf 3195139) (lf 1638472))) (node (node (lf 3288604689) (lf 3288719399) (lf 123709622493337) (lf 3522869)) (node (lf 118209782145171) (lf 11363464594523139899412) (lf 876643) (lf 3277151)) (node (lf 10671579287) (lf 4228309039) (lf 16040902830) (lf 100066027552796)) (node (lf 3557072901) (lf 1613965) (lf 3211529) (lf 117661971955796))))) (node (node (node (node (node (lf 1335429) (lf 131956831289446) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 1712209) (lf 3162383)) (node (lf 11879456909) (lf 7449468967) (lf 123709622395033) (lf 3506487)) (node (lf 1253401) (lf 1499191) (lf 7315677221) (lf 3440993)) (node (lf 1318945) (lf 1581121) (lf 1657386792662171728) (lf 117658213859356))) (node (node (lf 10000375941) (lf 10847144912193109426215) (lf 6107619411) (lf 3408153)) (node (lf 29139004465171) (lf 62125695688745) (lf 53332555767837) (lf 3547567)) (node (lf 14563942553) (lf 16711688375) (lf 130857454854342) (lf 3244397)) (node (lf 53330676293649) (lf 4899512325) (lf 3080313) (lf 100067101294636))) (node (node (lf 110511187370117) (lf 1333091880732491784) (lf 120960574849172) (lf 3359011)) (node (lf 117108257235091) (lf 106114751783085) (lf 53332690001951) (lf 3244363)) (node (lf 51131384602653) (lf 1116998272919437464) (lf 1117020816129196200) (lf 3408249)) (node (lf 8265006124671624741008) (lf 44535120453701) (lf 25636356158) (lf 136351522422836))) (node (node (lf 1302673) (lf 90673421184014633310388236) (lf 119311441764553) (lf 3178801)) (node (lf 30238247673875) (lf 3557187603) (lf 1585320401457250336) (lf 3408215)) (node (lf 4228128799) (lf 12953559213) (lf 7584211051) (lf 85772107743256)) (node (lf 3020202019) (lf 8560226109437932765320) (lf 3293443) (lf 1966192)))) (node (node (node (lf 872488965) (lf 1368103) (lf 1513262256791027728) (lf 3293455)) (node (lf 1543675923) (lf 12819243183) (lf 9150593986187843240088) (lf 3277117)) (node (lf 10330320810210796666888) (lf 1396149973036711958) (lf 195720318304292) (lf 3375461)) (node (lf 35736342749209) (lf 1441187619047702576) (lf 132507192107185) (lf 94569274638376))) (node (node (lf 7231862348606289805445) (lf 100617059360931) (lf 51132995625029) (lf 3522841)) (node (lf 29139004497941) (lf 62125695672361) (lf 15101305045) (lf 3293509)) (node (lf 1270031589472165906) (lf 12953493673) (lf 130857387475110) (lf 3342703)) (node (lf 123705863954589) (lf 13490495621) (lf 3080313) (lf 117659287601196))) (node (node (lf 1155085) (lf 1400875) (lf 1540282755446358086) (lf 3211559)) (node (lf 86321931657349) (lf 97318390276241) (lf 6376054815) (lf 3178833)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 13355938164705535475754) (lf 3506553)) (node (lf 3422855203) (lf 12101424440460528091144) (lf 17249018049) (lf 116560447045686))) (node (node (lf 1187857) (lf 6936768500368374268044) (lf 136904298930391) (lf 3326257)) (node (lf 47832447000599) (lf 1482805) (lf 9445746397716005191888) (lf 3359067)) (node (lf 6375596055) (lf 12684992669) (lf 7584210991) (lf 1245208)) (node (lf 3020234789) (lf 876635) (lf 3416479) (lf 126456722931776)))) (node (node (node (lf 1409392645) (lf 30239724216359) (lf 15101206729) (lf 3358995)) (node (lf 10134659219) (lf 12819226791) (lf 6376104027) (lf 3309887)) (node (lf 1261025489527668744) (lf 12282290327) (lf 1892455) (lf 3539301)) (node (lf 35736342732825) (lf 12953559217) (lf 8892402629997261095088) (lf 105564391079976))) (node (node (lf 40134925950981) (lf 1384489) (lf 1531274456545771540) (lf 3391773)) (node (lf 46732801155093) (lf 35737416572945) (lf 1810645) (lf 3342663)) (node (lf 10604470418) (lf 16711590057) (lf 136904835915977) (lf 3457393)) (node (lf 106113677893785) (lf 179226167279687) (lf 140754200363224) (lf 100067638165556))) (node (node (lf 1206988890464952324) (lf 11678351531) (lf 122610110881991) (lf 3408169)) (node (lf 117110136316053) (lf 132503030833297) (lf 14967029918) (lf 3277139)) (node (lf 103914654638229) (lf 33538661785629) (lf 7315742765) (lf 3416479)) (node (lf 11476967587) (lf 128106595147973) (lf 1157561459784024256) (lf 131953610063926))) (node (node (lf 2214731785) (lf 8707709974640019669132) (lf 136903762043033) (lf 3424565)) (node (lf 10256777031044749778962) (lf 1387141674136125476) (lf 9445746397715736690848) (lf 3277149)) (node (lf 10805829783) (lf 4362592311) (lf 13503521126143666995246) (lf 92369446043676)) (node (lf 29140078338053) (lf 1941713) (lf 3547567) (lf 126457259802696)))) (node (node (node (lf 4630683653) (lf 56628540137507) (lf 132505178546321) (lf 3227927)) (node (lf 1220629) (lf 26941189365801) (lf 1810525) (lf 3440961)) (node (lf 119307817394327) (lf 12282405017) (lf 1612349146651181094) (lf 3506535)) (node (lf 53330676293661) (lf 9445602264933595480224) (lf 811059) (lf 126455112319016))) (node (node (lf 40134926082057) (lf 10920688686960707141640) (lf 120960776315076) (lf 3522847)) (node (lf 46732801122309) (lf 91880723694654925561987088) (lf 1826911) (lf 3457353)) (node (lf 33537051025429) (lf 16711688345) (lf 136905372803241) (lf 3359091)) (node (lf 123708011454617) (lf 14362935495) (lf 140753327849660) (lf 116560312827956))) (node (node (lf 253969) (lf 59926672416805) (lf 118761685827734) (lf 3309867)) (node (lf 117110136283269) (lf 7084346957107568115856) (lf 53332689952801) (lf 3473749)) (node (lf 8117414157133615939724) (lf 1423171020843745308) (lf 16175177901) (lf 3441023)) (node (lf 24741763391523) (lf 128106595147913) (lf 3227907) (lf 1736788))) (node (node (lf 5436088337) (lf 4228259887) (lf 136903762026697) (lf 3359031)) (node (lf 118209782210711) (lf 1387141674136010772) (lf 811043) (lf 3318163)) (node (lf 12819095707) (lf 4228309023) (lf 1974385) (lf 1277980)) (node (lf 88253503491431971867082756) (lf 1941725) (lf 3227913) (lf 136353669906516))))) (node (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 810742502202319010) (lf 62128917192777) (lf 3211535)) (node (lf 10805715081) (lf 7449600047) (lf 136904298930329) (lf 3522871)) (node (lf 18143619768341) (lf 34638307680279) (lf 6644342821) (lf 3490145)) (node (lf 18144022470681) (lf 35738356260913) (lf 1657386792662171696) (lf 123155772080156))) (node (node (lf 11074117765) (lf 10847144912193109418018) (lf 5839151123) (lf 3424537)) (node (lf 46731190509587) (lf 62126769446959) (lf 1567305453124927516) (lf 3178821)) (node (lf 14563877001) (lf 12282306713) (lf 130857454854310) (lf 3211631)) (node (lf 87045020344130017658339344) (lf 5704818693) (lf 3080313) (lf 1409068))) (node (node (lf 110511187435657) (lf 15637749925) (lf 1761367) (lf 3391779)) (node (lf 99516339626131) (lf 132503030849709) (lf 6510338079) (lf 3260747)) (node (lf 51131384569877) (lf 1116992775226982552) (lf 7449976939) (lf 3424633)) (node (lf 8265006124671490523280) (lf 44535120453641) (lf 210014103650366) (lf 1490998))) (node (node (lf 1433745) (lf 90673421238057828838834188) (lf 136903762043093) (lf 3244337)) (node (lf 47830433718291) (lf 3691405347) (lf 1585320401323032608) (lf 3424599)) (node (lf 6375612447) (lf 12953559197) (lf 62129856929839) (lf 92369177608216)) (node (lf 3557072931) (lf 8560262138234951729288) (lf 3326211) (lf 2031736)))) (node (node (node (lf 1409359877) (lf 25841275035683) (lf 1513271052884049936) (lf 3326223)) (node (lf 1812111379) (lf 16040468655) (lf 9150562459341049888920) (lf 3309885)) (node (lf 1261025489527685140) (lf 1396146124410372118) (lf 195719646969892) (lf 3391845)) (node (lf 53328528793625) (lf 1441187619047702560) (lf 132507057856689) (lf 98967321215016))) (node (node (lf 1122313) (lf 127005875298467) (lf 46734814781461) (lf 3195163)) (node (lf 46731190542357) (lf 35737416605713) (lf 123709890928797) (lf 3211591)) (node (lf 1270064574955225115) (lf 12953493657) (lf 136905372803303) (lf 3375473)) (node (lf 123705863954585) (lf 14295801989) (lf 17249018089) (lf 126455380754476))) (node (node (lf 24740957921293) (lf 58827026571307) (lf 1540282755446358038) (lf 3227943)) (node (lf 99516339658901) (lf 132503030833321) (lf 12913153249393756520478) (lf 3211601)) (node (lf 85837127663780156267462668) (lf 35738221977645) (lf 1941613) (lf 3539321)) (node (lf 6644080675) (lf 1477220814650114056) (lf 17248952545) (lf 117659958689846))) (node (node (lf 1140957193) (lf 8707709976289488486564) (lf 123709622509721) (lf 3227955)) (node (lf 47832446984211) (lf 33538661834773) (lf 8302034753247350751392) (lf 3391835)) (node (lf 6375858207) (lf 864795044384964764) (lf 7449960551) (lf 116558433779736)) (node (lf 29139809902597) (lf 22146793562) (lf 3449251) (lf 131954281152576)))) (node (node (node (lf 2483134469) (lf 56628003282983) (lf 16174948553) (lf 3178773)) (node (lf 10403094675) (lf 16040452263) (lf 6241869907) (lf 3350935)) (node (lf 88520954929301) (lf 104465886920854) (lf 61029808365639) (lf 3359079)) (node (lf 53328528777241) (lf 12953559201) (lf 9445818464107209818288) (lf 109962437656616))) (node (node (lf 22541666230281) (lf 26940786663461) (lf 1531270608053633044) (lf 3490077)) (node (lf 29139004465157) (lf 62126769446953) (lf 14832803997) (lf 3375433)) (node (lf 1286173) (lf 16711590041) (lf 136904835915945) (lf 3482023)) (node (lf 123705863938201) (lf 179227241021511) (lf 2105581) (lf 1474612))) (node (node (lf 95118293049477) (lf 11678343330) (lf 122060287959238) (lf 3424553)) (node (lf 99516339626117) (lf 132504104607913) (lf 1843297) (lf 3375445)) (node (lf 103914654638221) (lf 1423172670715232300) (lf 7584194605) (lf 3359103)) (node (lf 11476983971) (lf 110514274869385) (lf 3162371) (lf 136351656640566))) (node (node (lf 3288473609) (lf 8707709976289488437388) (lf 123709622493385) (lf 3473717)) (node (lf 10256777044239291965458) (lf 1387141674136125460) (lf 9445746396616225063072) (lf 3342685)) (node (lf 12819112095) (lf 4362592303) (lf 132507192058031) (lf 94568469331996)) (node (lf 3557138469) (lf 1810629) (lf 3383707) (lf 131954818023496)))) (node (node (node (lf 4630814725) (lf 56628540203047) (lf 5839167571) (lf 3277079)) (node (lf 15944596496403) (lf 35737416622125) (lf 53332555817045) (lf 3473729)) (node (lf 14563877015) (lf 16711606453) (lf 1612345298024710182) (lf 3539303)) (node (lf 35736342700049) (lf 1613893) (lf 679987) (lf 131952670539816))) (node (node (lf 9740061028098951421956) (lf 1333091880732508196) (lf 990910679573102740) (lf 3178785)) (node (lf 83417800140907063963435012) (lf 91882494582086001678942224) (lf 53332690034775) (lf 3490121)) (node (lf 33537319477269) (lf 16711491737) (lf 132506789159081) (lf 3391859)) (node (lf 123708011454609) (lf 15436677319) (lf 7449862207) (lf 117659824472116))) (node (node (lf 385041) (lf 59927477755949) (lf 999917878962077846) (lf 3391789)) (node (lf 6641530511650192507012) (lf 8855301943827497287824) (lf 53332555735073) (lf 3490133)) (node (lf 8117414155484147122316) (lf 106115557138605) (lf 1941677) (lf 3473791)) (node (lf 29139809902627) (lf 128107132035209) (lf 3252619) (lf 1753174))) (node (node (lf 5436219409) (lf 7449485359) (lf 119311307448473) (lf 3408183)) (node (lf 819742003801809042) (lf 12685058197) (lf 7181492323) (lf 3342687)) (node (lf 14966579355) (lf 11732417495893667069982) (lf 62129856946257) (lf 105563585773596)) (node (lf 99517145063587) (lf 1810573) (lf 3326217) (lf 126458199326806))))))
set_option maxRecDepth 524288 in
private def p2293097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10bc28749ad883e10d24d5c3fd0b31216e2b085c28707158442d438187060e0403549a984161d0a4d3c41f08a1269607089a3897a116a4d0c3a10e1d267e21284bf0899175e3a885d700011aae3a086aa933b09ec2c345fd8e8217f2443c8870865266e236845a933309641b746d98b521d143aa86d90176260c40e46cb8d960fba4cbc1f104892656106831692ab13e448889550a19264e08a899190a20bda4c7c40907a11d1e1b883168bdf101c2d685ef0e8d263605a81149317107c1d084371152142a1f3c04907cd262607480e50bbd261e0f888b092a70e844a946738ce61b644c2c2f91307167c21a48a7897a118232cc8a70cb10b46076830c858b0b44162806a93030af440cc81900c5189e3a486268c5b1d3c08a85f58bea18b2303c60700c525fe27c851a8dc71b8c2d5497d888a0e7c1e7497b887a048c222497989ee0fc421e497782fe04d24bac5350b6922f645e86588be317c432c4973881e25c603186cd0ea218124b7c195117125b62af892284ab0a2412a496b833a22e24b4c5a5103e24124b3c3f507e616f24b2c41f0b56221c21a48bf847e22fc32c482d905a091232bc7490cad258e15488b892c302bc49d482d905a195a4afc2b7080e068c1e98391105a1aea4aec03d04891b1636283ee8e1f223436c870f1129256e0d18959856e00f41228957822a196439b8628909f213c36c4955914619524a9c4f90a15254607c845c929f136c087494d8742144a4a5c20d047d252605a89478346043a48fc099123d1c4605d89408dbf13e42ab850c8be719e42f986df0cee17c438889458742225644a850e92870e8444f4941894a24fe1d08438927b068c49c493b832e24e601e8114926f0e841e54935813a0582499c05902c124c605a8436925f02ec40e492d85ae1662495c53f0b3124a62af85bc903b20742d646c783e222d22f1c3ef0bc61b1a493c0e11175249627c820d0a3d248e02c827692430eac232843c923f05ec09a491b807a16b448d8110923b16b4087891b8e9a18ae384862a923320b431349178ac20ec42964915880e0f42489c21906151ebe285851309f207dc0f887af0a6e1e3240ec81d05ed244610c823e921f086412046e3903a0bd2360c40b07de014c36087510c011a4e05a82fc84171d643714207840e001410545d980fa08fc122828300c618142ec863f0d9a06a401e840c8c2f182c39486928183000406085d70ea2185a486c185071d242e1ba838c85930b2403549098bb21b041f749078ad2130c2e3490589f21432481c7530bb52406205858a91ff0f0429c83bc838f0dd42b488148387070c03281c691fb01dc03a839091f7151c2a4850a91f305fc26948f7883e113a47ac0b505ee23ce2cf843691e307c43e246db8e921b6a472c48511c923be2b785c091db15a42c2476589661d92475c55d04dd23a636183ee91cf01dc1c946378be618da472c1b70251238e2b485888eaf130c2e245f78bee1d5c2e248e1882a13da46fc4b3036e237620d848509ed1cbe1a787a68e2f1cbc38b484d909a10da46dc4b90879236606888d78972110246ac50f0e2217c433b82fc91a70da410083028c6b1d5431a48d186d2233e2ae85bc919b0b3c44d48cb86ea170a464c4ed09ee05e40e048c786a2230a462c5cb0b69230e17e85ed8bda19ca460c61f0d671ca435948bf8b4e22f62f8874a91770eec22e45ed8bda1a6c1c948b98d460e4a45bc3690f5522d617088b390860be2458c2e105f122be27c850e912313e444848ad9056143a455c2e1061522a638887370db905de146817700d5229e2f886768c7317d431c46618e6e198240fc81f0e1d229639888a38eaa1c3a450c3e907e20f9a2f7c4e70bde1c1244fc41f086d220e441878e913b17bc3a385a890830e44351c8410d45226e2ae859891330eec295462f8ea618ba32fc7550cbd225e065809a912b166c21b489391260b2c16787ee91271ea416b87b09123143c447c70f111b17b43a285aa9117206c34d4889894a10e2443c8250e89221619983390f71220e197888186661e5243fc48908e6200a43ec5c110f721a438046539062194a397c7590e5d21e6087867d8cfa1d64311487780c60fbc30387530d8521d61cf84428e0f1c2438348738b0e1704438c8690e5d214e42987568e331d2438c486f895a11ec22046878bea1a1a436c351033a0e3a435c4a5033a138a434c7590ead219e3a4874690cb05ec04c80fe90c715a42c348618986138a42fc2a910bb06541c9485b897a170242cc75d0d031d2434048578eba1b9e3a486e690ab068c1c848538eb21a6233dc5f50cf52146339884f8eaa1892426c83b0cf1212e06284408e7b1cf42d0484980c6010c30287510bf1183e35a85e980c617a4307484783d20bd2422c1f705e9210e33d88418b5617d43a7483f83e20bd241ec1a3071d20ee2f986de907309dc13981d504ad20de4188742906b1d6438b48338d3220c63ac867c905f16ac1c78747105b1d2434e45df8002018c2ed87530c0d177600085df0bb920ae33b88298e6e1c42413c5f50d4520963aa86d890470274181482180020fbc2ee87410d8919d62f78674903f1d543a2481d8e8a206e3aa8672903318143a88664902f1f6c3ee83a10865205610c851d10271674185481181da1142407c21f0ad61472406c4a1097e138a405c2b10719) (ReplayFast.packedGroup 6 0x53431980e5098204c22c6c3710b9a16f41ce854f0536266c187820d04321f8c4af87e50b1e1634293499b861208fa4afc30f0222083410c803d0fc6161c3ed85610a6a149a49ac5cd10ca1e9c0f482e1016a0be433c86450c5619c4434883112261f8c16887df061a05ec07087db007a24e42e284bd08c2266c1d887e109ba0f4248cc365119d24562f8824492171304263887684d300dc0d0811481030684040414381da050c1878111047209a2474c0310481050e20f80ed086a050c087409388460394049486586ca24a2411c55b0f611d4e211843481af156c2de4027804e0c141c28348818f035c0638008804f1d4c01347d190361a6c485475593be1f7a3a9c305070a0bb41a04749816a0bda3a0c5571299098e29a824f88e216d20bfc03d12bd009e013817f06da1f743b689290b9617243f087e503460dd415b875482ff009c1828740804f05fc12787b706d6035c0b080270605093e32f877d0f4e1f74127876c82ff098c3a487a70fba1db43db8375055205fc2e585c90fc21f940d183910d321a7435088690c4e192438387530fb611c43e8417f86d60aa42de855b07ea10043f2816102ba07b404e80c7026a05fc27987e10346256c1c887db0d3211c443487d1937217123acc1a30ea51d263b687490b9617243d387dd0fc21f9415481a306ea1d561c886990d3a1a84418883510d2189c3248707038e1f8c3a987db0a6a17142e189b90ac227820bdc2d1061a05ec3ef4753807a101c49c83d30ea310c42734749870a0c143ee8341060a0dac2de85b506ea1d4c3d387db055200f43a487df01da1d4434186850be218ac122811103b6208a3a8c5bd0a9e0b442ce898b080224d23a4c36b0e921d44432818102b6031c07f47538a6a0fe41fa88e1080205840ae80c7123e04d447c845b00ca0f0402583e28ea316f422d8865080205723a4c5bd08b60fd420084f711f20572131c30504c5194e329823e8e830e143a083490f6e0da42d889288e830e143ee83490eda1df43db80af032a0da449485cb0b921f843f284a506ea0adc1c886990d361a743508831106a20943138707038e10e449d811509ce138c3f1839f0fb600bc20289b907760f8a394c9a509c51bce01e891484c71e4c3d387c704c61db43ee86f30e511cfe10a873e8de71f9c32f86f308e21df415480af032a0e4c34e862713ba043a379c65f0de61df2131c2630e511cfe10889888e6f07b4482473583da2552394c7210fcd0e8e1d184388e431f6438dc3310f6d1c26156858a83bb08440ee82408ddb183c1dc42638fba197c13187a50fae1e443b5877b055206541c986a10e0e1a74313869b114602bc0878115007a1f2c38486ed0b961f4425288608e1303843e786ed0b961f4425289a309c51bb62da85350a761f4c3ea81ed0dbd098e131865f8dfa1df2131c77d0f261db43d3824f86ea02bc0ca82a907261a74313810f022a00dc018869b104a197c34c8831049e0b9c376424f81ca0aa405789890bba0854185859f086a128c36281ed049e155413146fd86a61e9a379c0af032a1e9c3ed82a9007a0e4c48c81148ddf045401e87da8ddb084418546e98b9214bc2da417b81c2279a081c1ed048902660bd809902051b5617087430e9e20c433d869705ee03844e2467f903619fa20ac3ab082a12ac20146c985c60b942ee46bf87f611121fec3fd07f2111235ec4c109861b2c2f184290bce13f439e46bb83e21dd234bc2e1061917660b285d88bcf1a5c2f346918d2e1a42336c6970cd9188634b86208bff1a5c2ff43ef8dfa0fba031c6fd00c5000637e80008d5b1bf435645e18e521782175c74105d5193e3a0864e8c3b1d0430e46b18e821ac2354c75311d1176e3a985da8d4b1d4c37946898ea61aa2337c7530d1117ae3a885ea82e31a940b8465b8d4a196a331c6a50cc519263a486ba8b431d542d0454d8eaa1532309c7550c2518363aa860c80431d5401046058e121812323c7090dd1191638486be8c231cdc30840818e6e020231ec7370e6918ee39b871a8c2b1cdc35e449b8eb2126a0e8c75903a1024e3ac80928b431cfc2d0454d8e42153224dc6ed0935184e377849a88531b5421443ef8d920fba175c66f05d5074632281d08c2319240e8460d8c8e07420b8c63d02e1182631d81708127185404940818c220202302c6130101018e30680628bd7181403145e58c12018a010c5eb004100062f280008bc3178400045e78bce00024f4c0b5134125e6255897893cf11c445d49e58ad2278e27c851c93c30eec29249df883e03b422743e787760f9a305c60b00c5240e00089030c35185e30b837e93bb03b43ef45db8bb600024edc0e108b927663a588290a2505de044817693af14344eac59d05f11cf63ac873c85ab0b54163806a8d870fbc2ba86c30ea61c9a334c8690e85190e33487290c85274e25e84569307260c17b49d187fa0ffc13949cf88de116a4e6c3f307fa165a446c0b50ce7223433949cb899a132443b49c9935e10ca4e0c9c100c5271e27083c50899271604e81289387158429641a780c6069c4e0c6050ea218fa4dfc5610b2526f62b487e288bf0eec22f49bb805e04a230bc61700c5182e394860a8897112c28f49b98fc2130c3ef49b786e20e724dac185073926ce0f886e2936300bc1f44887883e221c2d4465985f2196411f49af8b36)) (q (ReplayFast.packedGroup 6 0x1f9442f80c7054a181c18c87c7054a28540f081f30476262408840c78fb2031c1bd83190f8d031e3ec836105da17443f285d30fc21c8430380630a9e19bc50c86950f4e0d5c1bf814d0efa01641cc80c702c1217e0c7816b123902162d18385010a0d2a0e6c2e305ca07bc0e640858eda16a43a78827010a0d341b4836b0f4e217c3be40858eda16a43a7865b104e168c042809d015e1df40b0815b070a027418181db0eda247c1a480590f4e0aa451c823f05d70dc44ca41cd8bba279a042c5a90e9a1c1c3a785f50cb6209c3a28743010a1f942e787e1034624e43ed8115128e1f9451f88a3104a073415482a304761e9c2ae8417112a0e7c20180590efa129427184e7144625ca0e6c0e1104a0bb41c8837106ea0ddc1bc89e70f8e0c5c515820d01220bac0e6823e810b16a43a785f5147e1d14412874310d20e142d1857d0baa135c0428841031a06544fec5c50b8615b42534085856e15f42d4874f0bea28fc3a5863d0e8a209432d874310d20e141b8837506ee0de43e385e90da628f42a789fd032a22e448e89390dfa038420683170b1202144de49fd8a9e15f43be84a70b8215a43f189fd0aae1e9a4fec08500b227f418b4a3d86ee0adc2c585870ad228f251fc037033e045251ec37906ea0adc4f385e90c9e1b4c206803d12ba090c0e582269247066c273439986c20e6449147218b161c842058606924708044914a3b847e004412145678bb6177430385670d8928e6122810b072128de0ed8302946b09fc2e14a33807a0902518c49f09c528be280851e945b0d841b5877e8eef0da41b5877690830adc4204a21854a0a0c143823f0a12161a347c0010d1d129e51085eb0c161bc437d84cf083e129c21a4a2b90d21794358860b0c3e27dc1058a2b01ee107c261844d0e7a170428b83b69457181c211873d09f61aa2514c1450869289e2e28a21099d2896210873c944706340b6810e9443108424a8434943f130c07b46058342181224dc421093e130424d4a1d883e108c481c90301ed286e0b281670b89181601b82b90816181250cc2ad0e42154c35447218e42161a50bc56d0b85285650686a8804f009c3c949c38b8608344e149ef81da130c4f74a13874210da013c0270fcd28462b485c0941f13942c185c6941b1544503c4fb0a1927de210849f086924562c484dd0b8d238e2b285510b0d21ce2b48872846312f42e24085841a08c4117823f04ae076c1378275010a0b7a3d8c23f041a149a1c5c06900ca0b7a013c7dd004e1db41c589f68f0f143c38a87130cf620ec17c859f1261176619287c687170e2c2ec46ef8a6a13e43f146bb8b7a153c43145f3841a038418b45d98f8e0c943ec438b91c602d42ec86ef07161cbc0f886930cf219dc41d88290be60aa43d8853b128a1eaa2f9c72f03e21a4c33b85f1048a00f43f2853b0fb50e2e05a87870716282c1a887e50a7607c43ed869310a224e21c5c0b5032a0e2c2af85bd06da1e2435d853b0d2617cc3c04787816a281c0ca8a0a8ddf238c48a829b05521e9c05a878714160d443f2855d03e2166434986790c56105c3774a0b8abe16f41b6877c8f0f06542af85bd06da1e1c3c484190b31245647180b5140e068c0ca877d0fc207c44f885b50e5e120c34987db0cee00f448a4a098cf220ec49845d991c602d415b8a07034606543be81f113e21cbc3d386930aae19dc40d85f10c7a1a6c2c585d90719281e501892903e20d3446149f186da24a2471c5c90fca173447187d893db27b422e495b889a17041d885610a491ca6394810e91c7172c05a87e111c626e43ef89ef083e039c07581a3056e07c44ab895b006200dc4f889e70bca0e442b6869910d2171a4f8c6b10d92177417c86590ce2084c10583b7089924d60d1834d06da27c2471c1a3056e02d422388e303e2255c4ad8031006e1f6c29a87e309f215a450289e7126a0e42502c6b10d920ed417c851b0c7619da501c72f0f4e07a446148e3888e068c15b80b512ae00c401b88e305c60b9436485e10c3e279c1c886990d3a21a431385c5128e131c07b49e786ee0de42f248e3816a0adc0d18957005e07c44ad87db08e20be433c86770c5620ec414863d128e2254070839f13ce0fac3f1840511c5255e4ab89969403103c48486cc93ff02bc25289ff12c11ae645186b893ff1894412893e93fb247c0ae49fb83da14324fcc3a107a51e1e0d181950f0d1d6615b81a30eb20e424fbc02713eb1f1c4f9c31f0f6d27c61c9877d0d3620944ef49ef883e251c227820b0c452296452858693db03f4269845693d71c1c39c49df815e129421a47598d421c1c34e86490c4e1d6218ac3bb0a560c5422e45798a4a15e429549dd841a14aa2bcc2970af1271605480bd1041266e1b3816090af170442b844c9297252c295495f8742143a4a7c49f0d9524d642986608eab102448547218aca1aa2330c5690b8518de2f286b1076d050e076841f0ce219e4105862b1076050a2c6c21909f2147a0a1c9df129e10d2013c0270fb21f9c3ee876d0b9a219439087a705c202d40f482f90ce219e433b8831041618ac31b883b0e0e17c4330863d126a173443287a706fa0dec2c6834d06ce1df40a687e102861f9420c84f309ee12f423687548287155c0a1458f807a04420a1c2ad02861f7c23684f7080a162a0a6c269032e1294305810f09c6) (q (ReplayFast.packedGroup 6 0x120c3ed82090b96153c1fa8a7f0caa1f7a377c3f511891aee3d382a90e69195627c841f0caa0e8424e850b115210ca32ac3b3083e13e41d0898b0a161c34389820b0c8a114422683cb079e12f4202810909da121c3b643f58412153c3ec86550fba0fd41a686bb06d20db43db877d01761cdc3c981f105fa20ac37747378a6e232c3f146ef929a143437787da8d770fd41a686550fba08242a787d90f4e1aec38a867b0e6e1edc19a836b066e0c7c3c9877d0eda1f1c0f682a9015e06544aa89590fc51cde0fb82f50d262afa35dc7a70f5e0e843ed85410a6a1e4c39b87e287eb12c432a87dd0b6608242a787d90b9624a43d3855b07ea1f9427b82b1030a23d434d869f114618f43d786bb07422a0247ac39307220d3c1ba89f48f5f1e9c28987af03da2aa43db46558b66082425682ff87f210f2138c65b12b908262e58aa70caa1f7423c84ad088210f42da82ff075e0fec1f889790242055446480df06de019c044800704ae09c412382088cab172c55387d914f223d43db833506d20dac19b831f0f261e9c3be876d0f8e07b415480af032a25643f18a87157624443f286550a76228c4a287da92b314d429787db12b21f9247ac5cb154e0d3446587e30a6a14dc29787db0f261f941d081f1056e1e1c3b6832b0f8e0b843e882f48f0f02d43c348cb869a23d43c98329067e14f42a087c70eda1f943ed83a1152a1d6c2b488ca91eb13e41a681f115721f9429d87db0742143c38a87130cf620ec47a82f5157f1db4170832b0f8d2ae627c82b7157e1db41958ab90f8e1df45438ac186da1e9a55fc1f1069a02d417e86770cea20a434e850d0aae1e9c1b6885d0ef92ae619b832b0f6e1f1c05d82190cb12ac60bc84d494f3172c5538a79156119fe19f83370f261edc0f8821905c20c2c33f82f494f3172c53f87df14122ae43b64a098742107c504877d015e065444f86e10bea29e4087879301da2af619487c694130d341b5836d0f6e1e9c0fb8a08902f107c215881695771b7441486e10cb613e428783a10fb6150429d87930fca0adc4884a0994121a4a55cc4870b6927ae2528407033a27aa55bc4b512512ad625a85bc95671d3c2fa893a8c53068c15b803d080e045431486270c7a1a743828589072216fc2724ab18fb6120c2da4aaf901e2622556c3750f8d2aae489883307212aa619a8792954f12c42de49eb89ce27ac2c54aa5856e2572551c18109a52a8629587e2905b20b41c94a9f83220e3a54ec46708ad2a6e35783b4953307ec17c42d9834603942ed85fb05b20e4434e86a10c4e1c1c08a84e500f2101c02142d984f60aec4c442c985b20b2238ec3b30986146c27287070e392a0e2338457097a043c54184e4952f0b841ba830c952b206c41288f4918f07c4463484d92de142a3c3c1f10f0e16742cd884d05f119660f882e10cb12a4e1da8a918d621b123c3c1f10f0d183e28e851b042e183a394c62b0e0e1ca2307c60f07692a3e40686c481ff05d407f4a8d81a21102545c2191226148431d8682951300c4055811494df155453740eb81d6039c2ef4a8783da0ab42ab8954950b0b9c17485da9507189c3824a818fb614d43f1495b89861702292c20b10d2256a14bc52b0a4a0a5c1194a7f88da16d253ec437109e044253dc3a10a16166c2194a79815e065449c4a778c8e1a1242ec2b710b929d62a4873c90b31d5c42c82d094e719a42d44a71884610da537c4fb13f529b633485c482c7058c0b684e294d70a1413f823e94d309fc3614a678a0e1cf24dbc29b136d299627d850a94c71b1427e85dc94c30ec42304a5f8d520e6450b887694bb0a8c1bb838c94b714c4117852694b30a1c43b4a57914620941d381f31129295633582c08ae315c42e14a53856a067c1c94a51831e03a40894a4f8aca170a50cc4fd14312936013879294970d8406b4a49833e1792516ca2d0225291e1da851e84c3014c1304a45806207cc1224a43848a072c1214a39844e090a516c5f30485275e113823e81c7028c071891c92df154428486cb0bce108c051843690bf161c2c58285009b25c420640278fba1db402680270b521d3c33d896f069a217c3db81f10d2525be2d4874b0c7a1d14451874f0cb61d0c10585bd1252259c2a7855b0f4e1f9415681ed0d76161c4ae823f0a1a1f8c2b087db041a166c3d8852d07620eec1ed87df09ee26e4226485f869a0d841b4836b0fb21e9c3be8609855225ba302c2ab04890dfe01b8193022904ae2af87a4818f00dc12240858abe1e8a026c0270eda02143ec85d30ba21f843f285a90e861d3c3a68867106221a432d80c7013a02d405780a301661edc3be8a2d063205840ad87c7009a04ac302837f0bb60e6450b83991312181c263818f0c110e661be837b0c0d0dfe04e821105ce0c3c0848a370481031e3b680850fb217443f285d30fc2031c1bf83988d2b153c0f889d686ff1db42d4874f0f6e17d413485a310be28e41528063068e1a54182837e94830d341b2869303d21e9a51cc5a90e9e196c51c8283147b07c411f4a3990be16a43a785f504d219ec0318695130e0dfa063c7d90ba61f842e887e5018e0e662d4874f0bea09a43a188690b8615b41cc4a2b898e171250cc1e10a190e662e185c5029b159448540c78fb2174c3f085a90e8a20944fb874f0bea09a43a5863d0e9a1c1c45186390ba2) (ReplayFast.packedGroup 6 0xbfc3ec82090fc2093c3ed81a3080e0c943c985b508ce0ca43ee87c7016a0b841ba83910d361a8440d870705ee172e273834d0e5e12744944541864a1e4c55e82090fc20bfc3ec81a301da0dd429ac39110661a5a127c3250f260bfc3ec82090fc2150419f824f0eda1f7c19a87b70b6a11f419487dd0f8e02d44f74489880e162219ec88b05ed0c962e587dd067a0bfc3ec83250f8e0adc10487e10bda1edc1b4836b0f4e1df42ab8a8713d61f8c3ed8535091117b619e834d05fe1f6419287c7056e1f4432a45cb867a0d3417f87d9064a1f1c15b82090fc2172c1b4836d0f6e1df432a819d0bd9172e3d385570b951956170883e8bb3068c0ce876d0efa1204546433d864a1f1c17f87d904121f8419e87dd156e2ad42a785cb8f4e0adc0f68a870fc6172c3ed84070b161cec398867b0cb6228c55289fb0eda167419b87b70e5e211a2e5c47d12e9122612787df083e120c3b680ed015e277c4278946890712242da433d867a157c24187db05fe1f6419287c7056e08243f087a7150e1f8c29a82630b6a1f7c1ba84c30912107c3b685250d322152241c33d0a9e0bfc3ec82b704121f84203858b0e6220944518a7b129a12740f6839792521e9a19ec2ff0fb20c943e382b704121f842de83f5093a1df41ba819d07221a6435088690e0e170c2e285650ada242c20584e68663209421a432586620c9219dc4c309c10cc617f87d904121f840d18331056e0cec1a683930d36206c1a685570f4e0da41b687b70efa07c405682fc86770bfc3ec82090fc2068c198854f056e2ad41fa87dd0efa02bc18f88c70f6d0cc617f87d9056e08243f0833b063e16d43db832b0eda068c19887db049e11f43ef87dd083e02d450189351252127421a86db0e0a26e4271433b864a0bfc3ec82b704121f8419887db0a6a1f8c27c88630e62228c28681f113e50cc60d182b7080e00f42c5873b104e17d432d8393022a2a9418f82f30f6d0c96195876c85ff08243f085cd06760cf43b684830b961f9417f8ab7156a1e9c2a783250fc614dc29a87930fb60ab40f6840704e3162c138873a864b173424182ff156e1e9c2e587e506621e4c1928a870f8d0cc61cb87df0906173417f8ab50a9e172c3f2833b04121f842a087db09f2101c1d9856911da1c5c28d42ff85fe1f742e587e509060cf43b683970fbe0cec2e682090fc219543ed85350fc617641d383310f6e07c405a8659135a127443285bd0f4e153c15684c310e5196619e876d016a0e5c3ef85cb0fca08243f086d70dc21b74434867b10520be450686c90d8a12fc50845d9867a17643b646558fba1db41d085d98f0e1c6a2e5c483072e1f7c19e876d0676173429e853b0a5e1e4c3ed87e3007a0ecc2c787dd083e0e8419283cf0f8e1adc10588108b1f156c55a4483867a1db419d82090fc20d341b0836706ca1edc3be87a7015a120c3f2853d0a761e4c0fb87db090f0bf4428893a89070cf43b682090fc20d9c3be819706c21edc05683650f4e0d3419d84870fc6120c20387db0a821e4c0fb855709f20bf441589fa890f14dc29a87930fb60ab401e895689070cf43b682090fc20d9c3be8197072e1f844dc856910fa139223cc8690b8111b628d87190eba256a1cbc397067a1db21cbc39705fd0fd625d85bc872f176438d8397013a02b405a877d0fba119c46b4397867608243f083970fc608641fa87db0a761f9427c898703e219643388677106a20a428e85810a190fd610487e106760e5c3f1898705c2086401e846d0ce219e433b88310c5617c44898269121e090c0ef81ef04fa26221cbc52f0a6a1f943ed898703e2101c01e86790cee18ac32285f1022209a41e98241074a1cfa19dc5cd06621edc2da833d06761db43c983970fbe11c423387db052e1f721cbc5cd07ea1f8c19d8793067a1db42da83310f6e0c943e3844701da0e5c3ee847d0fb60ef401e8479013a02b43be836707fa2ad223cc2e113ba11b21cbc209072d0fd62e683f5049e1f7c17f83f5067a1db419887b70412173419287c708f21f741cbc0b5072e1f8223cc47d0b690fd62e683250f8e0cc43db82e104121f843ed833d06761db43c98219007a0fd43ef84790fba119c2da44798fb60cf43b6833b0f2600f42e683250f8e086410487e106621edc1708385016a11b407284790c56258408a877d030a0d9c24186710cee20c42f88913136e090a241c0b50e920be40f481df03de1a3c1ad4479816a19e44c3446d861e19f408843f5876603b418786830d0a1854315864707a2044c26e8452872f050c4c342ff86761e4a104c2ff0fba08242e584b110ca1e9c1cb85bd0ab61f9419e833b06620c943b687930f6e1f1c54387e3052e1f6c2418974872f0bfc3ee820906c21edc1b3877d0176172c25888650f4e0cf419d8325072e1db43c987c7148207a433c86770c5617c41fa846d09061f7c3ed80ed0b1d0fd627b88e108321f6c3f282ad12b90bfe10485cb08f212b417f8aa7072e25e2104c5cb07ea08243ee84790b6908261fa85cb0b6a121c241876d0fb608243e38329063e1e4c3db829787421e1a104c3f50b9608243f185b509061f6c243876d14fe1f7c20f87d9060a03b450483a106ea0a5c3db8697126220ec34242978b9629fc2da8483077a1f6c243876d0fbe107c19a8793007a29f404e852b052e074c18142098dde)))) (q (q (ReplayFast.packedGroup 6 0x16bc1dd85d91295021e3f282b70fb61f1c17082d908b2021c399875d0cc21f8c0f889150ac214a41068653061511661d883bb0fc615a454542d985c20adc55583910fc61a741dd8086829b050c2d885c90fca0bfc3ec82090fc21e4c19f83290eda1f1c0d1837505c218ec3ee80b5029a1a6434d869d106221a440d862711561a5c2c182f9022a03840e5801108b212f416c414d86ea068c1c8853b0576053231dc14305fe1f6419487c706ea08242d885c90fca172c1d883bb0fc615a42c1875f0c7625fa2e5c45d15462a722c1c3bb04c719843f1414d84c61c2c3b18a0f029a170a2a0c5830b85098e170867b0bea1a1c455869702f61f8c10e898901620be4008811480471f6c0a185c90fca0bfc3ec82090fbe26e401183b104c60adc3c9833f066a0ca43b687b70f8e03b41ba869714ee114a131c7db00460f0428a83b102861f7c10489b90b921f9417f87d90fc2098c3ee841f089a1bac37286e70cb620943ae808306ea0de41bb87c706520c7c19585d90f261edc3b68245016a00dc4fb854084c71f7c10481431372008c1e083b10b5e17243f282ff0fb21f8421585cb06ea0de41bb87c706520c7c19587930f6e1db40d182630d3a1c141c984e509c60d4420585eb0de212a44cf842510ae1bac2b0865b0f62176618f87b7065207c43c94263834619d43738453089a267c2cf85d90b82159413184e50e16209c1c985ed006e00c408480eb03be0be22ecc7630ec2209c383839309ca138c1a8840b09521a9430345cb85fe1f6410487e10b8a1d8c4138391033a120c2ec402382861f7c10489b90b6216bc2e487e505fe1f643f08023067e0cdc19587930f6e1f1c1ba8083010f0dd434087191156071c1068aa080471f943f0876d00460adc3c9833506521edc3e382e106ea2162041c75d0ead008e3f0876d0346172c1c8839306ea0d343e38329063e1e4c3db83510efa228401785ed0e0a13942718405093a0f84011804b010e020c0b0809d12ad17b632b8627022a0bcc12245cb8eda1a7435086270cae1c1c272840507d200bc08980ed0f8e0ca418f8793132e1eda1e6c1a3080e0aec01c83910d3a1a8431386490e0e04543a883cc8a83150443b83b70aca215a2dac56912b5150635a86b10bd2279c2b685c68a7b107c226453784561f1c1ba85c48a5f14bc20384c7098614dc34f853b0dda242c1e586490e6615442c2453b86ee0a9c1c845378c2a18f41e58589054e1bb2297c56d029914962a886c4890f0244079447d8d920be223ac60708e319bc1ae43f38ad21f843ef89b9120e0ecc3b0875f0c8e18ec226859b0a350a5e25a844084c7102c43b424f81da0b442cf844e8287093c3b681430fca0bfc3ec82090fc2098c29e833506521edc3e385ed05c216d41ba883d0d321a6c418881b05a21d243ef84670fb9098e238831f0f6e1e4c1f987e302861f94374852f041217b4127876d03e20a5c3ed847d04c61f743ef89b90d26107c2928670852f07c40a187e50dd214bc17f87d904121f842f6824f0eda068c01e8297105a1f7414d82a908ce1e9c3ef89b90aba16642c984050ac2139443d895a87e70bfc3ec82090fc211c418f87b70bda1e4c127876d0346050c3f285150ab60fcc2de81f109f211d42d9853b0fb60efc01e89ed105a1f7c1548a090f4e1f744f884410efa0274243447582861f942ad851505fe1f6410487e10f26093c3b681a30b6a0a3c20284170fb600f4416829b0552164c3d3856113e21c740e187df08ce2932147c5990b220a3c2bd43f382861f942ad824f0eda16ec25a83f30fba02d42f682ff0fb208243f0824f0eda068c0a187e503e211d446187db053614ec2cc448389721df2238c79305fe093c1a087c708e2050c3f2852f0fc6086429d87db049e1db417f87d906ea120c23a854f0aba1aea241c2ff0fb208243f0834d06d220f43d3869d055207b432b823e88eb093c3b681430fca08243f0858f07ea1f744ff877c88e31f1c127876d02861f9417f87d904121f84238834d06ea156c4b385910b32158414d85c310a62152238c7c702861f942ad85b5049e1db40a187e505fe1f6410487e108ea20f434c869d10d219243ab85c30fbe158423884670b221f6c3ee8405007a27e223ac2ff06ea1f62127c1430fca093c3ed853b0905093e0a187e504121f841e1824f0fc61ba423a8481067e0cdc19587df0fba1e4c3db87c7083e17b4170865503e219c433c86770e7a20ec41484fd09f6205c4a28325893e2712127c1430fca093c3ee858f069a0bfc3ec832b0f8e0dd433f424f89f20e8419f833706561e4c3db87c70bda07c44568654828708243f0824f0fb6101c17f87d90a820ac43d383250f260cfc19a83290eda1edc3e381a30bda0b840a187dd0e9219e438384e7093a1294505414385fe1f642a082b10f4e0c943c9833f0eda0cd43db83290f8e08243f0824f0fb6050c3ef81a3080e119c55b85b506da14dc3be83bf015a11740708a8282870b842f682ff0fb208243f081a301da050c3ee8ab706da1df40568991021d050e17080b502861d222a0c3250f26150419a87b68a830c943c98541067e1db22a0c2090fc2093c3ed8407064a1e4c17f87d90346172c2a08537137a16222f6c2ff0fb20d341a8872f0efa157c1fa45cb85fe1f6410487e10e761ce441387070b960e4a2a0c5410fbe) (q (ReplayFast.packedGroup 6 0x16741a880230fce09343f0819d05aa1e4c20984158e9e16a2209c351104e19ec1c782f7015a0fa63b6836f864e2ab216ac59d1365093616a87e50836093216ac06d09f21f8c2ce835100461f9c2d387430e9e1d2c434867b0c7a191c17b82f5015a076c0f885050eda1e4c2c2858b0092158413f829b057627842f2824b0fbe133429b424d8b9e16741c2813705da008c3f3855b096216642de836f04d6105416a87dc80db101427c87e309f616741a880230fce169c3a7874d0cf61c1c32382f705ea027405d80ad03e21f743b6879300da1f6c23f853900920fa41dd87df088212b43f0819d151d01b601187e706a216742d3874f0cf60bdc05d87dd015a1db432386d100da0274203886f0fc101b63f284f90fc609343ed853109fa16741a880230fce0e1409b82ed08261f74036819d0b52207445c874f014a02dc03f88270cf617741c782f50cce09f42a6406d8fb61f8423b806c8827167416ac351125d01b620287e50fc2104c2e784ad00da13dc2c788c9035e0dbc16a889a849b101401187e709f21f8c2ce83510dc607c40fb85070f261e9c12685330fc219662e788cc8ca7079c0fd86c90bb6192605282f68c8f167427e82f7014a02dc2ee463b85ea1674287454d83e21532314c1e70bb915360fb82be849b008c3f38351033a25ac2d6874f0e8a1d3441388a30e0e0e3c13e824d0bde138c0b78628849b0d4401187e712d606742d6874f104e0e3c13e874d0e0e19143a288a309420934203840906f21532126c27d09ca0f4c0b7807710ee17ac53284fb0cca1544126462989ce138c20484c10a9b21dc2f58a6509f61994126c5550a1e07c415f41938176250a0a5c32d0f6d050e01185a90fcd04ee3c983510fb20b2c17080230fce0d3455b87dd015e16a43a787450cf6209454c88b103b6079c03787e51232157424e826f086a10e4126859b084610841d085090bce1b2c3ed854d0a7e26fa037c0af0b521d3c33d88b103ce0b8454c874b0c7a1d1445188250c7217d40a1813b0bae17842fc86cd0c6618a421a84390842142403781970326061c20685670b0901be08a810f008603a40378131029518a60578145094604544b780430be301dc03c858a827716a43a288250e8602bc21180e5012610d409d891c8bdb01e403a84e48bb30b8417a45cb842a08442ef45c98416114a2d8c71f0a3d16be54286068b07167c22845358b8a21ec271452f813a0452244c11108b3028c05985da87e7028c08843cd813e17721a0c0d1087d0cf6434895a866f142c35c83ca866b06941c943318c0e17942ed86c901420bda194c37706f221da18fc39f08890c562b6856510ed0bfe20388ec85b3095c136424f8d92279a104c3310e05071e04680f282ff15a44bf417b85ee0274220414d845e0c5a0a1c3a113d2079c498859b08422132041c40709c9008e10487e105fe1f640a185c90fca16c4011817b0f8e0dd404187b7066a0cdc3c9876d0eb205fc3ee839f0c52021e04e84428107050c17f87d902f61f1c1ba82090b921f942d780230106111c3f084070b62021c3b6833f0f260adc0a680e1023214d434b8191033a0694341877d0c2a18f424485690ada1bb446b89370fb9053601181430b921f94043876d067e1e4c17f87d9056e05ec3e382e106ea08242d78083078616c43f0845d08b60efc25e814d0ac2149c106830b0d0617c451e408782f61f1c0a182ff0fb20dd410485c90fca16bc01180830fc216c40d18087038e1f7412789db10f21a5a127c14305fe1f640bd87c706ea008c1e185c90fca08243f083b1077e14541d081a3080e0f341e5852f0c921c1427241c785fe1f6410487e1028605ec3e3837505c2021c12783510efa0bb40828341004617243f285af0106101c1e185b10b960ec41df81c7087a11041cf8029019200241e582290d6e149c434885a849f0cf441e41c784120bfc3ec81430b921f942d780230106021c3f081a302f61f1c1ba85b1093a12e4394877d0d420d441c74087828616c4043417b84120bfc3ec81430b921f9401185b10fc20ca418f832b0f261edc3b68629010f027405a80ad0fba235c3be40838fc2101c3ef89b9010e1e4c15b80830f8e0c7c19587b70eda068c01e84e50e161c1441385ed0725020e3f084070fbe26e40438793056e0f0c1de837501060fcc34086e70fc6093c3b683370f6e22ac10685290ac205362e388710911021e19f833506521db43db87c7034603b41ba84e50d2e1a1c38540238fb6050c2d885af0b921f9417f87d904121f8401180870f6e0cd419b831f0f261db43e382b703460dd41c886990d361a7434f8831106a21a441286570c7a071c2c187e30b9605ec3ee85c505ce252c52285c3098e13044b7856d0e41021e01187db028616c42d782ff0fb2021c1ba87c7029a0c543f1414d85fe1f640a185c90fca1f6c011814d056e08243f0808706ea1f1c195876d05b21d74399837706f2111c2b48589081611642f2871f0cb613e40f8823f048a084c01885dd0142281216cc1430fb6008c0a682ff0fb2021c1ba87c70cae0b643f185c90fca15a438c832b0eda0de415b844709f2183c01b899688b315a4205860f09fe098e48585c0810f0bfc3ec81430b921f943ed8023029a0adc2d782090fc2021c195876d10aa1a6434e88690cae098c16cc2ff0fb2050c2e487e5056e) (ReplayFast.packedGroup 6 0xa4414a81d8832707c4172813b81420be2043c4370b36142a037c50912de108421b40558b3a01542d5403f83261f840438235007e1f6401187e708260d543d381bd0eda02b40cb85ad123a1d0c3a7874d0cf61c1c29b87c705c204ec45a80e501da2a642e881e70bc217743f2806f09421b1427d84288943128426084e2885310a439e4537810e00fc19087d8897f13ec531449986721f62209c087007e1f6401187e706421f1c170841306721db2209c0ad1039064e0c98142844314e444c4193837a064c3b641bd807e1f6419c8086832700fc3ec85d3015a064c0fb87a7096221920c9c745114620943a7867b05fa0be41a684130b3a167c3ee850d086a153c24e85bc810f021c3b680ad0f2607c401187e703261f840cb85ad0e9e1d1433d85f5104a228c17c893b151216742cf82e305ca143c4ef836e8327021c3b680ad0f2607c401f87d902861d3c33d82fd0ba602b401187e7069a104c3ee888d0b5a12743a787450b7a19ec4518694810f1e4c01187e7010e1f6c0c987dd03e200fc3ec82210826174c2e887e10fca101c2d3874d0e0e06f4237c13f028e139a110c0870fb607c401187e7007e1f6411085d30ba21f843f284070b4e1b8c3a787450e9a19ec451870705fa283405b86c90d8a0dce25084c109c1088601187e705aa021c3ed81930fba07c401f87d904421f842d687430e9e1d143a6820b0cf6228c38382f505fa1434287859f05c60b9404e80b70a9e0e7c2ee8ab506ca1e9c53786c5094211bc25f89c68443008c3f382d503e211ec110419383e202ec4d0408783261f840f881430e9e1d14043867b1146127425287dd08fe0bbe21e8441073e02744ea850e810f008c3f381f107861d3c3a2867b11460bbc3ee808708260b5417e82f506e6143a209c34d06aa04f655b87a6810f07c417787dd08fe1d14451874f0cf604f428685130b3a0e7c04382f885df1d14412874f0cf602ec4c2413d80461f9c0f881930fc200fc3ec85d10fca0f0c2098745114628343a7865b0cf61d0c43487dd08fe04f417c859d05c60b94287836f00260914131c2b9054a1604131413d8e8a1d0c04e80a5027a02dc17784990b3613f435e85dd0c261b1224cc8a310ea143a209c74511461d3c33d81f105aa0bf417a850f01760dce05280b705c60dbe2eb86a70751064e01f87d90ba600fc3ec81f100461f9c0c984ad0fba02ec0dec8b506461f1a0c9c485007e1f640de88e080ab207c286403f80461f9c01f87dd017601541e183510b4e1d3c413867b0bea0bf417b81f103ce07ec17082e50f261f1c2ed85fb064e1db40ca8115072601dc021406d86a2129436c403f80da008c3f3835103e21e4c02a803f0eda012419387c708fe169c3a7882706de243436a403f86a2008c3f380ad0d46207403681f10f2600fc3f1835100461f9c0ca838f07260a6c1b880ad00aa14e40ed82e10f8e08ac18b824b01c200bc08680718c561d342d3403f80da07c43c981fb03ce01541e1803f06a2008c3f385a70e861d3c41a88270cf617d431c819306de1db4056819505ee0e4c17286c902f6176c31885fb00e2010c198816b0219064e2d3874f104e0d440c9838c80db01b402a83c3007e0d4417a82fd05c60b9405b85d70d4e0dca1f4c3270f250dce21580230fce169c3a288a30752143a110c4ad088210f404e839f11a901561b98055007e0d440a1874f0e8a19ec45182f505fa143c17182e5013a02ec05680b7073e17743ee876d02861d34383874f104e08843f0819d071e0fa424e844487d309f427384e300fe05bc2f2437380aa008c3f3803f06a225ac3f081430e9e1d1433d88a305fa143c04e80bb015a0e7c3ee876d044311ec256843e80db008c42187e680ab008c3f387db007e07c40f381fb00da14541df84130fba01541a880230fce25ac3f085ab0e861d3c41a88270cf622e41c68189032a06643b6847b06e61f1c4a887df0766146c28f82870442193c2f2437386a20b841b982f7014a17721b9c8b9071a06240cc83730bc9015601187e70b561d1401187e708261f740fd81e7007e16ac3a1874d106a191402a809d014a02b42ed876d07d201fc03b83d307a20e7c1d9846f8fbe11a422143e9807e008c3f385ab0e8620d40bd81fb03ce181c1bc819280ab05ec40d863503f6079c0fb81f106a20bdc17082e50d9200042ed86030c62199c32882210a3a01c4303854d00aa06242b1814902a21264362407180ba0664038814902a21264098419386a2169c3a1874f106a209c33d838f031206640bd85e50bba1b24324417b84fe09ec28e406d83e21e4c0fd81e70fb60d443f1806d02861d0c3a78831104e05ec05280ad0bb61db40c9838f03120664303827b115614da0c9c3e90f2505ee01187e702861d3c33d882706a20bdc17087c70456191c3b68195123a0e3c070874680db0d4401187e712d61f840f8879303f601b40ca81990eda169c3a78745104e19ec412838d08de1f7c0c987dd08f612b40bd864785c214de19387c688df11bc01187e706a2104c3ee84ad08820274127881c8827169c3a2882506a202ec1d0824d91e62072036c02311721f9a01fc35100461f9c2ce84fd00da09343ed82d50b4e1d3c3a688270cf6191417b82f5014a02b405b85070bb617ec1e9803f0332239a126c4f90fc60d4401187e7049a14e416a8792849b))) (q (ReplayFast.packedGroup 6 0x1ef423f87ba823716a419a80f901c2093c1b68775066a047408d84b910f91dd63a1820b0fbe26e447b87dc849f16a43a98305020a093c47f87a6866b0cd43f04413869e0aa446a81e9119629741bc824500eb01d434f4335908e1d4c19a887b0f3a1e3c3ba879b041206741a884c30b5211fc3a7874d0f2e209c38386130826230c1c7880d0ade296243dc335108e1d4c036847f0b5a1d0c3a6820b0e0e029426186df06f20ddc3c687c10f761de420983b30c2615bc4cf88768f1b16b426186df06f21df41a8896b056a2322052c5ad0e9e19ec41387bf0f0a06741a880a512d60e3c45288c4866b211c3a98305020a244423f85ad0e86082c43d824f0f3a1e3c3cb879b0f1a0ecc261833508a5093e3a7865b0cf6209c23f824e90f70db443d424f90e2093c3db4911908e1d4c18281050b5223fc3d3836d121a1f7c3ee88f5093a04940918932921b16a43a188690eae1f7a47fc5a90e86082c3db87e313721f7c3ee88f7066b16a43a788270e8621a41a788c301e6187c30e833511fd241e157839291ff230c2e3838f0ae6069430548f58e9a1c1c1bc87430416130c4b288f709c6071c0d288e78c3a279a423c79308d201b409281230ea611cc2d6874f0cb619ec41383bf08d2211c23088f90a5901b63db806d0fb923860ce838f11b7218c3db4847869a211c1b6824f0f7923561a788cd85520e323a9c31d0ea5232e15483928ea70c9c3a948c98b521d3c33d80a5114a1d0c43486d70bc9184e0cd86128ea71d4c3ec46f78dee1cb425483ed0ae9231e1d888a68ea71d4c3f048c5856a279a460c18903321792452c1df016d029617280a510391d4e3418515060a04143a983c308e611fc452878f0f7e1ef4261841f0b521d0c3a7874d041621a44138707115223dc1db86af0d6a188424388ad032206944378a5d0c6d22b6271849f0d51121e434895b0eae15241bc84870e7922963a988a508fe1f7434185a90e9e209c4618743041611cc1e18515060a0414456879b098622a447b83b7118203ca461c379153d03ce0e380f301222072456c4730d0616a43a1820b0e9e209c1e1851514ba230c45c838f056a0de445648c383220694456c6370fbe22a6261853c914b1d4c23f87dd0d0616a43a687070e8621a410584730786145418281050fbe26e420f88f7089a0edc35786b50c4221bc271849f0d52256c3ab854906f21cf417280f2816f02dc17a47538ea61edc44dc03f0ef901b6036877c91331294412894110ca029c05c81e10bb9222e2f289e705460e42437c3890ead1d4e341886f069a0db43db85a90e9e209c33d865b0f26093e3d382a903d21f6c3a9824e90df21bc43d87dc90fb247c0ad487b824a21d625c80d102c20fec4bd486f8d0621bc423c34d06da1edc3c985a90e9e19ec43a85a90e9e209c33d824f8f4e0aa44b18847071a069412748798b5221ce439874490eb07bc05e82fc90e71e4c3ed83258742228c41281f1064921be0918683024a12ec0b0805910e21edc437879290e31cbc3db486f8b521d1445189b30b3a1f6c0f8895e864b143c432894509f613f419248658742228c41289c9127d20b60c884e28a5708ac299852a84131e6c3cc87750986107c104452d8976056a07dc0fb105a026a104c0bb04110b6e16d8598868312e41a04047808e01aa175c3bf12a108f61c682eb0479149e29688ff0a4d218e3ec83510ef91c5e232871690b3103c2704853903e143a06fc09501bd214615b88b8909f156c20b8590909b05ac089483f84fa0cc241dc03d132520ce0fb81f10f1920b647c845a805310f40148440895b12b41d5843c90570e84498482985760e4a411c40b1245205e348835a9023179c35a4147828e04fc271413b827617723e8c1f10e0502de05b82fc8f6304fc51447af90d228423c3ca19044d074627e81d08ec30614526475f88b2181a3acc1e905f90cd64f382af06691d4e01a82448ea306942f4473b84320c4228fc4490a3d1ce61d089d90b551cde170837506151cd617480e5061d1cc644786668e4305ac08746dd8dba241216fc26d03b20a2c16f471f8232053238ec41f10211c6e41a886902fe28441d889d28e3326942e247178756236a389c03b131d02de05b86c88e07015417c406f816a2a6403782f88ddf02cc52b46eb81461d4a374c57f0ada139c27081a112151b9e26085c10afe1382372c5ad117a2572370c5db0c9a089a36fc6690ead1b762b488a48d831b0413241f583ea1b2236dc3a1010d1b662e884bb01ad1b5e2e282870b811b560d0803702251aee2ae82768d73023408946b782fa04d2353c60b0c3e03da0efc1ef03be177234fc9c10351024e0518092804f08d401346958ba2292a049c2e901251a1e2af88228d0b174448c468380461f9a340c2b7047d16be01b80310b5d19fe1d281fb0a1d191e3dd86470f7d19f634e8390844308ac11046798986130454942a18aae0a842c3467781920022338c5570ce119d643485c280df079c03743f586ce0fd2338c3650f45199e0fb86de8c8f15a42094635881206942734613881213922c0c40907a5158e1d2882087070eec4f0838308ad15361bb85730b8508260ce84a50411032e06580088a6f0e6451586068413082427143db8a4e0f6c296446d81a211fc21f4429856e0e32209c3b3098611b42cd8856852b16a41ba8a6c837b) (q (ReplayFast.packedGroup 6 0x1ff43eb83a109f2143c3868715106220d4434865b1226205448782e705d217142b9803500760cd2137c74503d2228c3e6823d874222ba116ca370a1d081e3a288a3029a07a63a7865b0e8621a441a88310432244c39d881505d217142b984c701ea186c30f8a850367182c15a8a3a829b1f341d08a37115d030600d81cb018104a60fb82fc80170c9c00540fb8c2a1d2a079c5a70cd22842005c32b00161f82069c0d5052d03160b5844e8017002c3ec406d8bda090a023c8270cf604a2005c6830f260c742d4804701f6002c082874f104e19ec3db80f301a204a43be404781f6002c02380d101a60314004806d01f316a4052c74f0efa209c470406d86e21c7c3f1404781f203ec00580a50b521d0c434806d019a030c00487e3029a0dc402340fb8f2616a418e874f0cf6209c07d8137033a236c1c988c314ba0ad43db81b30bc903ee3be80fb0f6e002c052810511ae03ce3a1820b0fba1d3c413830503d2230c52e820713721f7c30588f70c3e03ca103c2b5034a22e20f4c7dd0e86082c3a6870710d226e43ef88f71152107c43983c3076e1abc35a862110de06ae24388ac81f7029446c87b70e9e01b405280f901f61e9c1b6845b11f2134c0d5852c81f70d3c32d882701f5002e00587e082530d4409481b3914a0b94324412994ba23041c788c50725046615487a680171f64341800b063a04a43db8793013a1f74068886302321df2094c31d0f6e002c052812901f21f7446b8863036504a60058515014a1f7446b8863025206ce3be81b30fbd04a622e83bf08b6110c1eb84d302f204a20e3c353119506ce0ce84c30b5222e43a1874f0e9a21a4413870711860e3c272880d10f9047603f84e48233169c3a78827033a0e3c33d82fd103a0b944b582b503be279a07dc2a903d21c9411e81851375002e3ec86830016046418e842b014a041403680cd018600243db85a90e9e19ec3a18869106a0274182879301f61f7c0238371062e08340e981d7023a06cc4f287e483670db42ae826f053607c445f411d8f4e21c43ac400b80161f62023c9a30b89002e00584c3083e011c070844f04161d0c0a14047808e1a0a07dc5a90e86082c45484c311ee1d34383874f0cb621a436f837906ee23d407d849f023a17b4453411d8986090c28c85c0808f002c18e87b70f26041418285a90e86082c45484c311ee1d3438384470e8a20943a7865b0a2a0f0405286df06e20de402380fb023a04a40c284e5117210141f1839f113e02f405482f3038e22fc30d82130bb504760178995048503ee1bc82b5070e04744f3404787661f6a005c7df063a029407c800b0f8a16a43a68707008e1de44d1886a808f029418e80f900161f142d48743106a011c4a883b111de2352023c0a50a2a0bac18e80f90f8a16a43a1874f104e20d407d845d07621d1c3e18207008e06cc035829111a9011e09483dd008e0f640228009045a0c5c14682990ab61652103c31d014a03e43e2878f0b521d0c22e83b10e8e1f0c28a82eb0e9a1c1c3a288a30e9e196c41a81db07aa04a40c281bd076213e428d856f040d0f5618e802f07ba011c1ec8241048a083414d82a9062e1e8c14c8832852306141b8817705220e3c1a688eb10e1081e0ed8207120a0964136c9090e4615620dec4c11461002e18e800b0d0610ac036402d86a202ec252838f0ea61a6a005c0a501f20c74005854304da00bc01681bd0f4223fc10688f109f20f542d841bd814a00b407c88ef01f216a43a1883511a900b6052851505d609b4022802d01f603e40de804684db00b405280fb01f20c7409481ab036601ac13681bd801208b40de831684db1a0c03585a90e861d3c41a882704da2356492831684db06141b8817705220e3c1a6887100ae09b2016c0a50a2a0bac07d80f9005a011446a800903a623fe18b88ef8306116a46ac04501f2029422e804707b20024116831706e20a3414c86830b521d0c3a788270f2623543a387a70fca20ce2ae8594805b145417580fb01f204a40c281ab036600b43414725869e232a016c06b03b616a43a787450e9a209c45187070e4a0024116831706e20e3c1c88793069e0adc016472580560fac20289a309c9150e1d889508017029428a82eb00160f744a843d58cb609043c9400b814a145417580fb01f20c740948185035606cc22e83b100d6002c004822d062e0dc40bb82910d0616a441787430e8a0d34438834f0e8e228c3f2855d04de076c016c725074e22ba005c45d07aa0ec40c285150016150c2be88ef005a015c41986830b521c943a7834f104e232c3c948ef8afa002c0ed820704b21a0c392c4f90b5225a43a188350a3615bc2ac87250e461b2451289088e8f15a441a88690a4208343a38660814b0c9c05246478c8e1f0a34fc38f071a01ec14f869e91931c1c3a648a790ee15bc4ad487d86ee01fc477887690f723dc4d485a8908f130c3ba45c990d217223c6c5c30a9a15bc485477594da16a2052c31d01491d4e40d88251305029605286828b93229c2e243358bb6131c303424f871a0e3c15a869e84130e24271411d8c3a03ca08dc5ed048902963ec87e102360cd407c80e10ea602943ce878f0f360824261847f0b521e5c3a183b30b91029619a80f901c21d4c08e833501f2046c3c680a48237046c3c9411d8f821efc26185ad0e86082c22988f70766) (ReplayFast.packedGroup 6 0x7ec3ed85a90e8620c439b8a970e8a2094082821b0152108c509421d8b521d0c4188737152e1d3c33d8473088e0b8417c80bd01521f6c082821b86ea16a43a686450e9e209c24580f50c36187c30e85db0d66086c10e83b90bca23f44c7432b86661ed20f1c19d06a60e3a0d9c6c903c60bd2016c02d0fc106ae1ba85a70e861d3c0d9865b035500b601687d8814b20c443487190d2d00b6011802c811708dc22f402d811600b419580a501a61f12052c00b011600b43e383750b4a236406980a48657002c176834285230c542e1426f941e0e42103c36d119d08061b5836d0f45022e011808b0fb103e610c89e2817f12fc287408b8016022c0ce80bf0f221e643d08375094a16a43a1874f0e9a21a4413870707220e3c43584e706a6131c51a807f00c6150433582be817f1a0c3ee808b08960dd40ce8105094a16a4420874f0e8a1d3441386450e0e08b41c8886b09ce0a8c26384c30bd2081c36986ed0656103a045c77d089603e41f180f908960dd4045826f0ff5022e07c80bf08961a0c1b580cf020a0a5418184c3098e0dd42d487430e9e196c41388690e8a076c1488335056a0a8c15483d70c161eb430f88d3040a03d4045800881f302fc22580f90f321e842d4874310d220c43a2836b019e0dd40168295097a0c0c0ed84810f3a07a41004481898216a43a788270e8621a42e186610f1a15bc24084dd834a0abc1c8420184021e5a07cc0f90d050ece0f983b281f303e43ee41e990d220c40f4445f8b4e1d14451874310d2167417382e900aa170c28785470ac50f5e2d3874310d220c4186831100aa08542e1854712150f561218a3b008103e62d4874310d220c4082844b017e0dd401680f9052a12f41ea81e9877607a422f43d5888e081c3f141e981c207a207cc7db06d616a406780f8817f1a0c22580bf051b0dd448640bf8f261a0c225844706ea00b408285a90e860a344188869017e1f8c1dd892703d3270c18840bf8fba112c1ba85a90e8620c43a686450e9e209c4348105088e1d1400581e909ba21e41d080bf07aa170c1eb820d122d13761ba85a90e8620c43a7865b0cf6209c3a287bb115607c44c38335015202f415a85cb0917131c14a448780f2139a240c26d12d1112e00587c6805b1f8401687d887c71e8414c879a864b0d44417402d801600b423487c7029b0dd40a687de805b00b43f0422d856a06641c8412385520d4c1c6402d8fb21e4c011802c823f06443a8402d8d06047c1f18299023e0f8c1ba800b005a122c3fd8785078616a4252819d045a1d0c3a7874d108221a4413870710020e44273853105360aa420287ad0aba216c2ca402d88e60f8c1ba85a90e9e1d344138707005a06744208391056a0a8c09187f1094a21ac27384c712e5048e2d4874f0e9a1c1c01688270e8a0f8c1ba819d07220ad43ee886b1132131c445402d8b521d3c413802d07c60dd4091834d119a1dda091c473005a0f8c09187810f0616a407cc74f0cb6209c3a188690e8a0dd41928302805b0f8c1ba80f90ffa1f143c5819d005903e61f1837501f10f8e00587d70f9a1dec2d4819d094a1d3c3a2874d104e1c1c43584c709861f3c23987cb0c6a2264445411f823e002c240812506860dac43a43dd90220eda1ebc3cf079608e426f839087ab0c442e280e1097a29841954325852a076c14840bf87422094432893f086607840f984230bc2186405f426f908e1ff2116c22d0ffd07a60f485a911e2201c13787f883d31d140f487c1064a1fd208fc11f0fc10a1651b85a90e8621a41ba85c50b521d3c32d874310d220c41ba830b047e015415a82a30b86151c4e541b3906a20c410c85f70e76204c22541ab906a20c41ba8219122617dc39d881505ce0ba40b6857301ea186c30f81b30bb5047e011811f0fb1047603d811c823f002c0d587910f420dd442381ab0f3611cc3cb800b06861e841b58791023e048c28a879906ea16a43a28743106221a451b82018742228c432850f093e13ec27e88130d8a170c142864f044506ae08f85150016041410084470986122c1e183d506ea0de41bb87d70f9a107c2d487430e9a082c38388f711520edc31b86af0d6a069431081aa87ab053410043c186160c3407785ca85d7158410685288533130c14a420180162ab4341811f00160d0c1b5829902460414175848b0ff60f0c18185a90e8a228c3a7865b104e1d0c41881db066a0ad415182a90f5a0a541028201098e00242f286070116187407a830d0b3a2a141d9c3a70a1d0cd61c888bf048a06440d282150bca17f4020800f14ad0bae14c812308e60baa195c3a107960f3c26e84d9072208ec43242eb8fba0c0c2d6874d0c8a1d3c4138745052a1f6c26381db0a2a219426d84d907220ad415186ed126d0a6609187cf0f9a11cc3e5836b0b521d143a7865b104e1d0c43485c5146e0a4626384c10742228c287886509f6136c2e186a9072229ac15a8606823f1f6408f800b155a05364238682823f002c08f814d100e1fb43ff87d30b5211cc1ba8743077e17220a6c00b029a08b43f484730fd508b6082822d08e621fc3e782070f350a361ba81e8845b1f2c3cb87f9040f0dd40f485a8829b048c3ec800b068604140a687990f4216ac1d084f90e8a228c1b5822c829b0dac0a685ad0fae0dd451b826e829b1d14451820706ea0532137c26f0b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x9942a9840f007a0f241e384330437146c2cf82250c21024634185d9023e091c24e83970baa15f4252826f03460ddc1bc852d0b521d3c2fa821b085a024403b8115013a1e9c18182030f250246296826f0346047c1bc8377048e129424e83970baa15f42d4874d0e0e086c216874511461d3c2fa837511720d7434586910c3a0f5c0878115129e17b426180f70122108c27d85a0885b182c1f1868d06ba22e210dc5a90e9e196c137865304de068c2968247094a047c1bc83770b521d34383860b0d1a0d7445c89e70c3a1d1445188250e9e17d43a1849f06ea0adc218810f022a21dc10d84e5098613ec44a80f7085a024439e443184de091c2d4874511460f5e24f8614848f09bc08f852d0d06003e1bc8375034616a43a787450e9a17d441287070dd6138c27384c3001e02bc087811501ee01e4473400f834616a43a6870709c6130c2738745104a1bac3a785f506f20dd4007807900fe044c45c80f706ba19bc30d400f834616a43a6870709c6130c2738745104a1bac3a785f506ee0de41ba89e70c16187434680f706ba044c45c821b03462144007421b8bd21b4c1f1803d081d050e1e4833f0ae1047e341814304de068c296882f0b521d0c3a7874d10d2209c3838391023e091c10d835305621e22123c1bd094a0a443c4421b834616a43a68707037a1d0c434874f104e0a4410d411f84de068c2d4874d0e0e06f43a7882707221d0c4348745114620bc123825f053e0abc1eb8481140e242c08f43d78afa16a43a188690e9a1c1c3a788270e8a219433542478afa09bc0a1852d043612943be421b834616a43a68707037a1d0c4348745104a1d3c2fa8827048e086c27383d7015e222408a83c90ae1050e137852d02861a0c2ea81a30b521d0c3a7874d10d2209c3838391037a10c424e85bd066e0a443434431834616a43a78827072204dc123833785621f92123c5a90e9a1c1c0d1821b0e9e209c1eb83910e8621a441785c304fe11d20a1c6830bb217f40a1826f034608d441785a90e861d3c3a28869104e17d44518391066e091c26e825f053e171426385c3121615242888431074e212408a424783460e4414d82350afa17142e184c70ac209fc1f188fd022a02742be83030d0e080c12387ab082e165219bc26f034616a43a7882707221d0c434882f0bfa050c24f82350afa188426e825f053e1dd426c85c30986131c3c688770dda15241d083368c43068c2d4874f104e0e443a188690e9a19142fa85c50b86131c26c827f07c623f431081148287195c0a1875c8caf09bc32b86690dbe050c34e46df8afa19ae1eb81a309ce086c0de85708cd31c140a1c8670285195e34186498b5221943a24619946a0f8a2fec79304de068c2fe87010e161c14434882710ce0e442d482b50c6a09bc0d185fd0e161c1443385a90e0221a42fa86188bfb09bc2fe86990d3a21a4313865710ce16a432486350ca70ad406346358ff2171426188030b861e342b086348ae3103c36786cd0d5215c42f546498346186600583c3007a124c08980e10b8a12f4261845b100517f613781a3026e14b441e839105520a8c15a85fd0c32131c23a4635900e14c44f046198afa139420784710d9d17f6296826f0bfa068c1c882b5054618642e284c7098613642e1890b0f1a0e842a385490dda0cda310c43107a518660d181bd0ec61d6c2fa88a3127a185605980a30bff10c405f45fd83460e4415a82a3055220f409b821b08e9003e1bc8375034616a43a788270a761d343838745104a17d427184e70dd617bc261840b13ce187407b8113021e003c424429187220aec14845f79112045400985628bb314b43db4201869a232c10044818b521d0c43484810b8917262f4890b0da621622d8c3150b81158e21c84e7022a01e41e4840f008615662ff86d28a871a2c1ad454183ce2082296c2090fb10cfe2e1833f0b89122e2f68112849700bc12540318062045222fc4230e7907d63a481f50d250f8e40c82be85230e4414884c7141d0d1610d8a1d08690cfe2638314866b27dc410420980461a0c10487e0851b01dc008833084df002c3b6420984121f74176800b0eda09bc182834484df16a43a68707034602d43a785f5129226343a288250cf61d0c137834305f2079c19a8379143a0a3219ac5a90e9e19ec05a82f903ce0d0c2fa89490e8a20943a18869051a28ac50e428d94ce24c2137c59f05c60b944158931074e176c2fd861b0086017450f85ec8413002c17682350695053626085c48183130410485c4807700ec2e540a583120a32005c7e100161f62016c469052d002e016833f04de002c01680a50182053419a87b50f8a0dd41f187790897067441743e3814a053446c43358666236446d4299826e236a0a6c02d0666029401680c108d2002c195833505321f12060c14d089602942158105018105360a680a511b2218a0a6c44b014a11a40a640c18d060dd417085a9103a1d0c3a78831104e19ec39b8a9710da176404680c0851b181c2f28653016d02963ec80a504df0ccc01640a58f6e0294341421b898e20b2052c44b014a0a3208fc5c7129e1b0c08f826e814b112c2d4874306ea086c05243d7834a0e4403f84e6868702f454c421b805a0ccc10d87b6866b0ccc3df421b8fba086c3ec421d815229c210dc68304360a34225421b8d0611cc223844b043a) (q (ReplayFast.packedGroup 6 0x8c1a44027814a009c0298682804f003c05282b705da0414215837106ee013428a86830b521d3c3a285f50cb6228c0618037016e1df42598027030a10dc45c40c3860a28b40e1864f039902de05285a90e9e209c0a1885c809b1a0c3f180a5001e135c02640a58afa02dc007876d014a030c34185a705321d0c4188737041a1a5c07088690cc217142e184bd0ac2074c3f142998eda029419987b683a7273c29340a58f26029400784d70afa02dc21582b70d06169c3a1874f0e8a21a40b488270cf6196c451838d0722061450d8075048a076c14c82df03a61eda16fc34d0efa033c18142998eca009a066c2df05310296066868305be02943db42df8eda0ccc3c940cd8d0615f400784d7016e0adc2d387430e9e1d144348169104e20941c6822d072204fc0a281890199030e06187c682d321a450b416790d205a42e240a58afa02dc2d380a50e9d03362f486ff12ca289a061c3d70d061a8c3b6800f0afa02dc1c2816705be0d34431872f036e12cc066805902c2057406186b685bf10a43c940a586a20292060c2ad0181075e29c81d685330e1414c424f8aca1ba2107c5cf049d075e23983e683a70adc1c8800f09ae07c451e899711fa074c17c83430152286c10741d38b3a0b9450d83b3041d02de1ba87c707ae02dc341800f09ae1db42d4877d0f261d3c259831d036e209c32d87b708261e9c1b880cd86da0e1402c815d02c2247c06180cd062e04d4004806503a6075c16f4437870e0de41bb837513ce182c327868d06ba03042ab8a1903da275a218c0a9085b0b9417b40b786ea1f1c341816706a202dc15d8199117102de1a889e70176169c3a787450cf6209417b80b711e50f5e193876c82cf1db418e87b6816f02dc0b382f6868b171451189fc864b06541924265816a16a43a288250e9e19ec413881d0d26167c132801f086d0ca605a85a90e9e17d433d8827021e04441c48328867f02d42d4874f0bea19ec413819506a22634194c81d0d2600441324293950a0c32148c269001e135c0ca80af052214ec07680e90c161bec5134291832a02bc087426585c60992134c19f05760e42107c0750352083c2ee864080a7169c3a78827056e0e440cf818d032a1d14412865b0e8621a400784d70b8617142b684a700a602440f0845882870de41bb82b70b4e1d3c2fa865b06e20e2451680370c0e19bc4f3864f00620dd43a5863d0e8a228c41288e302860d740f685570f0e22fa0a1c9e706e202bc48e80e1062e083411f81e10bba1bac2518328823f047c2e240c78be6044a026c569056e169c3a5863d0b121d14412874f0cb617d4413874310d2031c508854d06f201340a18a4303b609a41a683890a5e0c0a134ca5310ba1d7c2534091831a0242132c6c90662073441440a5904e19ec1c6838f05760a9c052425180821564206424f84021eaa123c34d0cbe08062588928839b063452441c3948628e20a9c82702a5059e00f86c882a719ec5298749039a1a4a0a1c2b70d02091410b804d806e00f4026411f94ba0e3c0b3824e818f29cc33040c183da155c36e4091833e181a007c7e1001e0e1421585d8801f08040118251034603040488a37001d0246007820104a2024404e86830b521d3c41380c7034620f412d8390818f068c3a68707037a1d3c41383910bea1d0c434811511fa0a442e284c70c31024612881a30046080404880c1869a0da41b5882f0f66047c3be4091870a10ac00782010046094400581a303b60c0c04e81430122127424f80270386054c06086990d3a21a43138867127216a431a833f101103060d181db107a215414d825b04760adc08a862b0e9a16a43d986bb101102460a181a3048e031c0488115107a215431186250c4e0adc43488250e0a030421c84e7074215c2128c38504dd080600781db070a10ac296800b0eda1a0c55681a30b520c6c3a78793104e094404e80af060608043be4251834616a43a785f500621d343838745104a0de41bb8375128e09a408a8607047619bc45c81ed03c20d742528344848f050c11d809110a9003e1c2842b001d00c60598030844b1be4513421b93a20ffc4e682931071003e00787e080a70914535810b094d003e01185d900a609bc296834d06d61df425283690346003c08f87e7155a22e41548072823f129405781a3023d003e0d187b3001e20ba08fc1e3023e024635087070346031c0484143834609a415a86270cf9014e0118052823f1a7435086270e0e121c08a409189ce06f434c869b0d3a21a441286270121031e2638534812304540a1843880a7047c13785d90122014c34180c705520892063c5a9018e086a112c0731559031e3a7865b155a0c6c0638792843716a43a288a3093e0ddc1bc8877155a29bc039c31b0f25014e048826f023e1a0c0d1837906ea16a43a787450e9a17d433188250e0e1bac0de84e309ce130c02982af00f201cc08a811301ee186c354845904a215541324053834616a43a6870709c616fc26184e70e8a2094375874f0bea1d0c41a874b06ee0de41ba89e70c0e187432780f7128e044c059845900a60aa442483c90eaa0f1c21982510a06086a029c1a30b521d34383837906ee181c3a288250e9e17d437584e309860dd44f3861d01ee251c22c80b3015e044c2f586010bd21b4c32785bf09ce198c3a188350e96242c02982510a06) (ReplayFast.packedGroup 6 0x7dc083c0550dc5033e05784a512c902660e983028123067c045c2bb117101ee210843480eb07b411f404f82ca1c82007c0990d0616a43a7867b001e009c03d804f0fca1df43db80750d2607dc3d3404f80f6022c11a8119009e1eda03dc0990d0616a43a78827011604fc061838d004e003c3a18869046a0e3c03d818d09ae186414f8745104a20c404880cf020e02cc149831b0f8d04fe04580990d0616a43a78827032a030c1c7411f93ce0734483404f8d0616a43a781950132209c1c786390cf6013a08cc0990d0616a43a785f5104e009c0ca80af071e0e4c08a837906ee01dc1f140cf894e1712045c0990d0616a43a78827001e009c2158119019e047c045877c823f026434185a90e9e209c0ca838f0f6e054c3c94119820a04643c9877d0f4e12cc3b088ca823306541c981190f25033e1b480ce8133003c0138099069a1bf4067c7e50b9e080204cc00f004e02643c485cf048d026600780270fca12cc1a685cf01ad01d62598074811712cc3f280758b9e081a023c7dd0406009c126822b0eda01d4045834d01321f942e7804709660e5a023c0470ef9026612c8793066621c2045c047049a080c03a86830456135c04585a9004e1d0c3a78869104e09a2045c047049a1a0c11584d70b521d0c3a78869104e0a42023c24d040601d4066824d040601d43418027008e16a43a1874f10d2209c0454047808e093410180750eda1a0c11584d7019e02643ed853f0d46106c2e7811e819f173c26b80990f2e121420d80ce823f0e341c7829b030a26ac46e40cf8d06169c3a1874f10d2209c1c781850461026634180270131011e126820300ea009c3cf80470eda1a0c19987c305c224ba04cc3a10b4e04fc3a787450e9a209c41288a30c8a0e3c0a0814281170e341c7819903121862023c24d040601d43b68683004e08ac3ea8791008e1dec2d4874f0e8a209c33d8825114609943e581a90655011e023832a80eb1a0c2d3874310d2170c34185a70e861f1c41881ab0e8a228c3a7865b0cf6009c03a82e103e21cdc4c3834314d6084405489af00021cf439584fb0ae901d634185a70e8621a42e284bd0ac208ac26b874f104e196c045876d0f8e01d408f834d0356009c0a8820f100a05643e181e90f1212140678447036e12cc277828502b6083404c88e507b20f7c29441518d06169c3a188310e9e196c4348827023e01d410a81ab0e8a228c01383a111f6054210ac215054629ac1858a3b06ba0784174868e82a315d4238872680eb07b4154823f0722091410a8a1b00e9022e115876d0d06169c3a188690e9e209c09181510356170c34185a70e8621a426b85c501160d4412e408b8ac21a0c2d3874301161d3c413812310d2009c26b85c5097a097410782a703d1083e2e7820f090a106c27a818507220a6c14c420f841e1eea0f4c80502b2200424281e8854f1a0c2d3874310d217143a78827045a1d144518825004e107c26687b107220a8c03186070e5615d427d83b3150a168212ec6830b4e1d0c418874f104e08b43a288a3004e29741c781890c16018c30386fb0e5615d41f684fb099e0ecc12e4151804e1f5402387a50b9e05443da41ab83561a0a045c6830b4e1d3c413822d004e0e8409f82a30b4e1d0c4348745114620c42e185c511f615d439685e902da132c186808b0621097654283c08353173c3418027074208740d4834d04ba153c2de849d087210cc17989ae84bb0e8439c82f3010d06a626b81a8846308c427a4143831206641d0825d053e1bb40a183ca82830e844a18141110d04fe3a288250e9e209c1c68391027e051421c42998d0e165a107c8b7041d06a61c6838f0c7601ec0f381fb03ee175c31f86650352018415f42918d3e286c1c7425d92a6097411e42698b860e341c7827f00f6286c15f8643035109363ee82031559011e01387d50d0602ec1a8824d0f96105420d83510cf6011c17e879103ee14fc32c87a484071a0c013822b0eda080c3f287b70b9e00fc3be84b3040e09943d388710fb607dc1d086e30b4e167442942658b9e237a126c3a10b4e1d14412824c84570e14005800f0edd08260f882d50a1d080e18e876c83eb11dc25641d384060d220acc7f1004e1fda0a8c3690401050e2f586cd0821032e07688310416032a06ec0d902c1032e2c182d0814b0a9c0e64079874a0f3a029c0ed106219d41758310805700ac004403b806a00ea026c3fb02b100c606e80ca804f02940188027016a1a0c192804c804f009c3db4031804e0294215838506e20de41bb8aad0f6e1a0c05a820900a616a419f832909ae0e1c1c487430e9e1d143a580e110d217d4412863d131a01e43f18031016e1e4a018c68306f20ddc01387b700a60e2405285a90e9e17d433d8827016a28fc0f8803108fa222a05bc22b062d01e62b48a110b1201e4253405384ca0292027c37906a210c4057819503ea18c44f3804f029205442518130804f1a0c05285a90e86009c05b80c3009a1d3c4138143016621a441880530562027418181c384061e9a029c0c306360e4408380530f8d050e1a6880b0eed030e18d8aac804f009c3c940b78d0602942d48745104a1d3c2fa88270e8621a4013879306362ab414887c680a70c345428a170121013605285a90e9e209c134874310d21d1441285f5001e135c1a24027804e029411a8105070a))) (q (ReplayFast.packedGroup 6 0x1cac0e5803d0b96246c18a81f30156006c00a857506b209142a5854704ce0b020e5c4c301da16a43a1820b1062211c183830f092621a4227895b06f60df43a687070e9e17d417580630e561944212859b0e8a228c11181cb062a15d42a3850c8927211c261849301da16a43a18831041621a41838453061e14644ad4493908e130c24982190b5a1d0c3a28831041620d425384ab060f167c183844e895712ac18744a790d2082c261859b094e1132255c51f0b41129e28b895a81e7130c0794493908e0dd41f9c79309321db21dfc3610fb10c4603e84e080db130c036811d89860472185c1e1048107ce0f780b11161074e07680e90bca262435883be82b32a14149830b01ca08442ed410b8bba12fc0f082e704221832084c1f311d1028e2d287450dde028c45f81e10e8620c439a85dd07e61d3c32d82030e9618f441285e5021610844fb849f021210cc5108310821725bc2b38586814716941f9874f0cb6080c3a687070e8a1bbc45188250e8620c4152823b141a028c08589f705a2074a085c10902160564187831109c605bc2d743f38e9e196c10187450dde17d452883f3048607841528489931212243034203806e080a051c5ad0e8a209405189f705a221da1f9ca51048a090415282b9042226241f985ca8923002c231448d8bce128c365448b904a228c21984390842108c05c89af03ca2082243c01f003a0bf20e6c1f7069e18ea045c15b039a022c2f244759402139a1d4c2ad03da155c0d585a7113a1d0c3a787450e661d740b4865b1146162c1228513080e102c00983a90d1214da0d5c5a7113a1d3c3a287330cb6228c2ab81ed055a0914289858b0be2004c1e481aa837f0b3c49541b1836206fc035424d88ea16b2040c4a912121bc202bc3a90d561b1200cc4c30b4e1d14451874f0bea1d0c434820b0e96143428986d700ae166c27e844d049a18dc00980190566102c04044858d120ea2238c31d0f910e5603383250b2d0e2e05a88b285130db420c4275872a166212bc1f508e104d619087b4800f0d3443185bd04ee09d4005838b0512095c003813489030ab4372447d896a111223dc0af1566169223cc7d908ef10ac02344759192138a198c36d0662106a1d2c349074911c617685bc856f0adc3724269836a09a2005c5d1001511b626b849288d7135c24641c589ae0712233c4d70921118e26b85d488ab135c269445189ea1f8221bc4ef0fc110b627987e0885313c43f0441b89da1f8220cc4f70fc106ee0dd87e0837f06fc3f041ad835a1f820d7c1af0fc106c60d887e0882b118c3f0441389d61f82208c46b0fc1102627487e087cf13443f0436d88321f82198c4ab0fc10bb625887e0859b12bc3f041b7836e1f82139c4b30fc109be23d87e084bb173c3f041b983721f820fac5d30fc107560fa87e08017173c00541b386922a8207dc03d07a203ec2d5416b88f21d0a005c00b0d0504d609a806b01120572005c00b0fb1047e36b861680af013c515400b8016218c137800b04ba1df2005c7e104de068c2d4874f104e002c1a788c3107a22e413e816b023d002e29684b90016168c17687a706da0e5c2ea85b700ae0b3c1a5405780b20db425c896d04e620e40ea806700d2071402b867702c105ae0d1834f11720abc2d4874f0bea19ec413816b016206cc19842c3859a0b0c03541ab875206ac2064383867e0e0a1efc3ab08890f76232838684bf097c28943db86f615b44ce88aa87b312d434243d7815a20ea08cc557023104a61aa8128879f087405e84be8783035414c428b851608ca1dfc3b5145d0eee3e4877b0db21f521d9c4c71436138a1d2c46508ad0e8e156858680a7014c3f140b7816e1f8a1cec52b0fc5075e0eb87e2844308843f1438387061f8a1cdc3db0fc50a3e28a828e872715e43f1438994b61f8a1c3c8bb0fc50d7629187e2845308a43f1422f845e1f8a1a4c3bb0fc50d1e2bb87e2868b14cc3f1433f8a721f8a195c5150a890ca629887e2864b14542bd430d8a2a0efa165c39d05960d1a03bc8bf00ee090217bc03d121d0a3601e895d121e0a3412042eb8342122a16fc969003e142a16ac0b115310b46074818f1239011e0078046812f025c4bb42bf8aae0aee0fb87028563102c15c858a8317101c1b984c309ca184c0c585b0854f0e6c0b040dd894a0372150c22311550a66234844082d70bdc17182fd0346043c08a838f117205ac03b8011107d05a61bd8168852303a40c3810e851b09ec3764285862a0a8206ec18b09c5015e02b80dc84d303444cd42658812138212ec195015a16a4192881d11721d3c1bc837705c619ec2fa82fd051a0452052c9e7071e02941c6424d889e113407383dc848f12dc1d5846c81ff028421640f5861e0c2c0b580f4812b045c04a80fe84630d3c094422b8abe1ea210ac3a90d5a1942107c4b907fa16f2106c56b042e1482101c2b90485080622a83bc816702cc1d141e989761dfa0e9c2b9054a21da0d5c6ab0da106a62618452833f119c21e4199883e066426486c510421ac407783b708a1066620f88f7089a03bc1ee40f1889e1134078863680eb0ab403a418d874216ac3878745015202f4451815910c906260f6879482cb0594426415b83f618a20acc49f0bfd054e2d5883705a105461d085ab152a1d120a1c2e10f8d05060f085da827f16ac40f86da8233) (q (ReplayFast.packedGroup 6 0xa22031c06314a902ae27c85690e861d2c41a88690c7a05fc407819f076a02ac35a86b10cda14942c2858708160af2117c87702ce1c4a00cc5a507421d1424588a30032299210dc55f06ca1744169821b0d09083e1b487a6841b02f452b41f38aae1c220f7c3190ed107ae447874083330b842d3874f0cf60d0c3a288a30e86082c50689690a1a13f40cc41df91a21e9a0eec0230b521f120b5c16b0b4905c641a87af0ad2101c20584c3098e183c27f890b0cf208320b3ca910771058e43484c706fa058c0b38a1b02e1074e261841f10ad031626280c4839f15442d6874d0c8a1d3c32d874310d2101c01e83d30a12098c4ae40158dae005430341cb81ee240c30f850104261acc52341bd85a61e9a0ddc0150dae17220dbc3650f4d04a605681288353155435441918322139a0cfc4c10b81064624a84e481e706440d2860681b3127c219407d8866108c2108820803315541d0848a801b01f400680190fb5035e159890080331a0c3ee800d0fb21c5c0ea87a701ae174400c87e501e61f7a00cc7a701ae07541d582470e2e12e422285d1013a036c2d4874f0cf603643df87690f8600442ab87b5003207b408ec3210f1d036615f87e481af1c5c0ea83ab097216f42a7855b07fa10f404e80db01b2032400485a90e861d3c434867b01ae0aec3df801112b61ed42b0822f0735035e2d4874511461d0c43480d70f7e16d43e140d78cce1f92055c569076a1ad405588ed0b0e01fc2f4837d0cc102ae2a986790b8101363fd80110f99003600687dc803f034425c80ab036e09bc00f8977009a0d02006c00d00fb0d9c3ec400d878606a43ec811d00fa003406884b90d7e09a203ec0d7097217342de820f01b60fe40cf83bd0c8e06f2006c7d9023a06a43d3800d0296101c25c81bb0632036c0e5807d0ee60ab40f6855704e1072e0e5876b07521d9a0e5c5ad0e9e1d0c3e3801102a6155c3a5863d0e9a191420382ff0b0a162c2b682b30dda0c7c1e541bb8ed21f143c781ed0901003606b87c3065a003206bc4b90ba2035a006c4b90f8620243b8879f0632036c2d6803d03da1f543a1874f0e9a00340a9865b0c8a257417b8a3304f60aac376897c823b1f6425c81bb041e047422241bd897217342de83f9087a156c2d9839283771f643d3809d097207dc34185a90e9e19ec381854f0aae16f42e887e4835f07dc28941a98fb207d40dc84b90b7a259c1fe8401085a03240acc97702b904fe03785ab0e8a209405a813e82a7063c1be815281f3065c2d287430e9e20c441a85f50cb62a2403bc21901f2163439a83b50d5e05642ed8a85050e0784187807703a5069e2be88930a7e164a0cdc415088106060ce8391071e23f403f846f0229054e0748167098e05c20a7c1f50b7900e62c2827f130100ce019803913110526217873c8263161c0988584828b0ba422f40ef88ca03ba098c07f130104761fd82a682370bd431d82e305ca121c1b7410b875611f2078c4c1037a1b5c00a83b3034d03be1a4838708ae060422a40df846e161a055c1b704de0b34214407d865a1e82014c02901be1102015c42d08a212d4247402184de007c015802080d706ec0d7806a80db05540e04051855e0a7c2f2404185c2054a01ac4d50859008625a843e803f09bc25a884a802f03b443d40158622138a008c84706ea003400a83f2801b16a43a1820b0e9618f43a687070e9e196c00a8493108e0dec1be837509860034008806d0572102c18485890b1621ec2278547084a178c37a802080231d0c1058869002218dc4cf831512b5004626187430e9a1c1c434818b034e020a006c5a90e861d34383874f0cb621a4249884706f60df4008803b001a018c395895b0a8e15d2008c4c30b521d0c105874d0e0e19143a7865b0c7221a43a280150926211c1bd837d06ea004403685ed0612084443d844f08a6109c212895b002e1abc1db861304ca160437b801f0bcd005e317866f0d4a176c09881eb0036005c0f78357004201f427181490951008627084e5033612a2008c4c3060e0dec1be8375073217ac33280350022113c0778309004228ec2ed81cf0b410046031872b0bd61994352866f0c5e1794261841f084e10944ad81df004204c42ba854b0156004412185cb003e07ac00d801707a60d5c0204011884e1094008810a8083053c26f8148806b0df41bd85eb0cca17e41cc8375098618dc07881a9084e0c241ea802184760b040f581dd0bb5003626188470b521d0c10583070e9a1c1c3a7865b0cc621a4418874b002a124c1bd837d06ea00ec1cc85eb00c61a942fc86650d9a1cac010830f048208fc07782c1006a18dc020853d133e00344ad85750a9602ac207814504cd00d6261820b00c61cac43480350bb60144226859b12b618442a5857480a3130c4348449078e13940d383730d5229d42e04021908e0dec1be84c30b521d0c105874f0cb61d34383803b00c61cac33188690e8a0054249830910f6113c2298427084a256c31b85750a96008201dc4c3023a046a010c84706f60df41ba84c30076091408e83990bd6172c3528665058202ac0288267028e00841e2814589c2051427240ab834e12a427140158926211c1bd837d06ea130c07685a90e861d3c3a68831041621a433d85f50cc6196c3838307089e114c175830f084e10941cc86370bd6018c4ad866f0cca) (ReplayFast.packedGroup 6 0x1744056858e803300642e887dd06c2008c006855b12ce029402880b302ae1e8419789ff0111055e1a2892c81671f7400685d10ab602940aa857d0b521d3c3a2874d0bea2094383832f0eda11ec05781970166158a028c5d10ab6029400687dd02aa008c02885a90e8a1d34412832f0eda11b40578197135a1ca43f940198ba20b4c00c40a5815a02942de4155893a129409bc0ad0b79006600682cf0f7a1eec2ad8133036e02b42528018826717442de849d07fe0294324801903b606f4122407583da16ac3a7865b025a1d2c31e87450dde228c3a188690aae1d04156807503e62864206885f0da2286c07185dc82371d3c3a2867b1146046a094c1d50fb9049613780d1057a1102090c0570a1502f617e82f5017a0b8c4104117816e07a42de410180b2091207ec3b106921c743f540f3826e04ca06cc15d0ef903260af877c816f2b043be40b1836a1df2056c3670ef9016602c877c814b12ec3be409b87ee16f204cc4f905bd0256011809881230dec51a408d88420362045c557035d017e3da806b0f91003e007868280a3008c3fc400f801e01ac3f2800d000e003c2d4874f0cf6211417182310162068c2fa80ff104e0e3c3a687070e8a228c33188b905520abc0fb803f00a2175c0b2816f0bf2010c27283c90399017607e83e708b5003e01f805f0efa003c3ee800704e607543f287db0b4e0174371874f0e8a167417182e50122209c451867f0bba029202fc77d0b46003c3ee838509722b04248839680bb001c2d3874f0cf603fc413815b014a017c02e808a8113008c3b940078d06168c1c283510efa01b425c834f069a0e5c24885a70e9e1d1433d88a30b6e016400384130812058421d8402800f016425c834d11ae0bbc21e80c903b60fc41228007050e06b40ac843680a30d3c17a82e30d92176c301805111720e340d280f305020982036c4770fb901ae1a7811880d300f449c8113011a1a9a032c46506520e941a48387097a03842728113080a26c200ac49f0029014e2d480530e85016e0b0877c808f107416d403582520b3a014c00d0fc9009605780ad0f79007e4218692801b097412b86830052156c01a842b096a07542de836d069a011c14d8065030a022405b801f0eda02540358025040e22e400640258112061414d85bd069a1a0c3be81c100d205cc012844501360ebc004805b03be08ec45c87b90fd21e540a183d680b7266412a826303fe08a40ec40258876100c133802500b501ae20d844102f201b200fc065008e095c2ad825d006a12d42de826f003e01ac220826501aa266205bc04700ca095c2ad8035096a09742de8029016e040409281208203008c080834a816f05dc1648175016d0406044810906d6098c03481c080cb011c12b825d006a12d41b681d50052008c20c842d04de105425e820109aa01a40328101073a098c0ef834a82031a0c3ec82950f8d011e12e82570ab600d425a836d0052008c2cc8597068a0d1c0238117069502560ba80950336040208bc25d0ab600d425a85bd06d61df4014836d0b320d143c981090d06165c1a380470eda0d3430483be808f09bc0bf403585ee1f72014c02904ae0754015c0470fb900a6011868304ba0c34176855b06da16f4147832b05ee1f741758029053e09bc01a8207001a16a43a787450cf6228c01583250492165a015c02304ba081c2ad85bd06da01a426a802b02ae100c1cf81cd0f6d00d612e830d04ae0bb42ad85bd00460bdc3ee82eb00520db4147832b133208ec2cb832500ce01a401a4029882a066c22e828902aa045c01442eb84ae156c12e802305ee1f741b6828f06560bb42de836b0492165c192806700d200d41e0841505d500d612b825d053e09bc0e0803485ef095c23c42eb86da156c176825d0512106c0bc82c9072a0702139c25d04e6081a174c4fb0aaa143216ec3610f6d0b660a186e284af156c16c836104ad0b663db825d05a7156c1fa889a859f008c3e240278f921f3401387d481b7036c3be42cd86d61df20ebc1d70f9d0b2e23980490a7e0d244504047808e1f62090c4b5088225ec1f8812081a303443be4237846e1df2163c5f110910b1616a813f00de079c1ed82c3131204464248110858706842f8898c858306842f88114857f0d3c1aa800d0ef90af6166877c812f025c21642bb813a036c49c81950ef906e60dc877c84730e1419c8882842f0c8c3b6417190d220d42b489e502e2067c10b858911da0ae411c85510cc2059443b411f829a130408f4219865e1db2084c1090fba11dc10d87d88213083c2c7407780ee086408440e781ce027c08742ab873e2242153c3bb06ce1dea14fc36d06622ac420c40eb951203aa090c1210831029e21180a708690a5e19787d884b30c0414b402180421e9a10dc21b0f4d003612c800c837f06fc3d34007800e1e9a143c2c30f4d09fe1ec87a684f70b2c3d3409981321e9a103c2070f4d09de16c87a684e30b143d3426b8d0a1e9a12ac25904a909a646987a684cf09ac3d34265858e1e9a02dc25900b5098e12c82dc80b301643d342478abe1e9a122c2770f4d08fe2ae87a6840b08143d3423b859e1e9a11bc3630f4d04e61af87a6825b00dc302408f8f920c9c3ca4015898216943a187450e9a21a424d88250e0e0ecc00a89f709c618bc09c808f0259008606a836911a60084181417f80d6)))) (q (q (ReplayFast.packedGroup 6 0x172426185730c1d03363dc85d1001a02b42c787bd003213e42d28745114627ec2a7815503da08f43a687070e8621a441a8105064603c43da81a900222a6c2c6407d8192001c3dc87c30ba202b4341800d0032163c3de85a50e8a228c41280cd03ca07e403e80d3026901f60fc81e50742254c2a7855502aa01f2069c0070f721f0c00680ad0ba2163c3de85a501a60fb4260849f0089034e0068011000e1ee400c80ad0ba2163c3de85a50e8620d427c8021828a176c41086af0ade0082066c2d7003200342d2874d0e0e1d144518743106a17444b4823d05d2153c3dd81550a7e16642c984050ac2138433c897e819303243f28019018d032634187e5018e07dc052c9690a9e174405240c7800e1f62061c8770c0e12145324039831e068426f8038817712fc28640b7821e03944c485dd0582102c0c8852480f307c403c40b38d92150a04dc4a5015e029c19a40439312010a048c8490911010e04884590bf6181c0218a5081230b44088408d81221fa200dc82507420234451801a812f169c3a5863d0e8a20943a785f50cf61d0c41880b505c222d416882c4812b0d0c218854105e900e601c858a81230b2c3f5408983da02bc25289ff032e16b43a787450e9a17d441288a30e0e0dfc4fb82e908e901e605d84a50ce500ce01e80330225016e176805b012e0362038c03f0f6d006e1d086db0a26142c532801b09fa0f3c484864b03f901ae123810080d30bb409b40678ba20422031c5cb04860244031405990ee208407286d4809b120c02c805a809705f407940458e8621a43a68707076606ea01bc197049900160cb80050b5900d60388a88806700f407280e901da090414680790b95009630586d5006e03942f08211061500861da897e801f00f42d588bd0205001e01080250f6e00fc0368033006a1f9402281f7001e1db425a80d105320ef4003868300da11141cf85a905b222443a2839d114608243c94045801608fc55a803f016d00d634185a3070a15f40358463007e12d405b83968067003c3b6806d007e0492012c06d03aa0084012876d001e1eda016c0e107b90096010868300da10ac1e180250f6e1e4c00381f102361692012c327096a11fc01280d1088100963418aad046a0414066844a804300d4010806d004a036c16683fd096a16f422086bf0826016a012c06d01b60b3425a8683070a16ac3a1874f0e8a21a441388a3005a1db441e81a307220a6c222839f07f6016c0648173038a019c0198269004a1e4c0e182768067096c12f402d863a0f043e380110fbd0096341814d00da036c16684b50b460e14222813d073e0fec231805b0afa0614181839103b60a8c2e188af11f61b0a010c035006601b43418021004a083c2d6874f0e9a209c2fa865b0e0e08b43ed804d008a06741c783910546012c3b6831d0f8e004401687de80970674544803d12720c0c089814703b605b42618a330e7e01a2022c683001a12d4220826f0eda065442087e4804b1a0c351812280431a0c01086a30089008634180210afa00342d5819d0e861d3c3a68869104e17d4383838f072201cc06687c70302054c04883e28043083c34185a300da0e140108463027900863f28683041e01b41c280210eda06542d6874f104e17d429d87db00e61f1c0128094808b0d4c0f1838d001a0cda01ac03301862ab4022806d08561a0c3ed87930b4a1d3c41385f50cb60134025820f038e06740068034809b035415d876c80970dc4181831d03b61db40ca8047807a031c519404586ea0de41bb806d0d06168c16680db155a0c74181876d03b61f6c3c985ab056e1d3c3f285f50cb600344ae81a304b20ad4233844700d100ce019831b0066011c022806d0d06169c27c87430e9e1d3441a88270e0e012c199876d03462ab41c8817b009a12d406d83de809b209c199876d0bea0604434814d046a1f1c0a9804d149e21da025c6830b4e1d3c4138aad107a012a026c1a307220d4c0c083e2808f0114036831b008e012e199876c808f2ab434185a90e9e17d441381a3067e0e4414d810b013a00c418081150452092a019c0450d0600cc3b6806d0b52068c3a1874f0e9a21a42fa8707008e130c430849d07be1b5c3c9809d0062036c0878a3f039203aa023c06d096a24843ef404583aa01b201ac1ab0fc900ce036847f01a500be181844303b60aaa012c09d0062045408781c90065006601284170031009600185b90ba2006419482750005008e2dd8002800b2324430400380320ca42e88005004a000c01184170ab6213c02385bd02ae0d1c1fb83e500960c8c1198aa08047006419485d1082e156c05280470b7a16642c883f7004606f2002c0050032174419484170ab6029410d80470136055c2c8802307c20f94093804a804715840288019001a0ec41a4835d0045009602880190ba20ca40068009008a022420b855b014a0eb402385990b2206f42b08aa10762008e012831900450096341804d03a61f7a011c01900460144194800d06460e043b6831708d6065c01280e107d600bc08686250c56206c3a685a90069022620b8329001a1744011855b075a055c2cc859105160d74191846b07c1011600c85d100a20ca40068349082e156c05283ad0b220f940ab8347005e01140d9823306321a0c3b68025032e18b42d440518ba2163a00cc5d10032163c16e8019007e) (q (ReplayFast.packedGroup 6 0x1e4a020c001005604ac0a74017815e169c3a28825114600ac24e814f0a9e021c1d381f50e9e17d43a5863d0e8620d41e180750b4600840368001060a0a4402f808d04f60dc4045801700820cfc3c7408d830a06c408a8279058d022e05785a70e8a20943a1886909460dc452786a9044901fe04580750eda02bc2d38745104a10e41d0807e81171274044c02900ea1db4057802b0b4e1d3c3a2867b104a228c03f86db1426167c09f80858a9e19c40a7407f807e1eea03ac07500e1004e0db81f5002501f60f3815b0bb620842928565149e238c2c2807f073101d6010806d052d01ae05c8a5680d320842ed8a4f11c60ae41cc4061904a02bc37787d103e2064c2a8806f111a0b8c246405f800213e42b4880f026100ae010802a80b702bc0c38053809e038c5278820809315a44b480df13c9008600387d9000206dc0fa813c802702142de400b8fba1f94341806d0002002c009879500ce1e3a009c7e5004222140098045800206dc11f813280431f944428013000208fc13585d10032127408484f90ed207743dd87430e9a069c0df88350e0e1584202897f0a3a0cec27383b50342063c35883210bca087c3da40138002224c3dc876d041e070c069806a801b0ccc3dc400b8f26003403686830026002c3b680d306420a9a005c0010fca1db411f800b01a6045a009c339011d0036000806d0d061f9417085a90e9e1d1433d8825068600341d08711031a08740f384990bba1a2c3b6835b02a10036036800d002600643ec401385c216a43a7867b06861d0c3a28825106a004427c876d016a0e2c4fb81e700410036008806d001a0064046400d8b521d0c41a8011067201b400087e90fd608fc00580490a7e11cc0d3856112fe0ec44504001801a1a0c000801300b607b424082190002004c006868300b607b40f58481000e1db41d484708087181c2f285db0c9e088c39a4013801a1a0c02f801300861db403a81aa8087031c197800080271e4c0228012802f032c1d880528027001c00987c90002001c18d87948027001c3f4805f02521a0c00680610b4e1d2c31e87430416017c3b680070f2a1fa42ab8013067e03f402187eb002e03b402984cd0b7e269c1bd8587056618da021c6830b4e1d0c434804280c30004003888080bf000402d805f06320184044800d01821f2c3e7806901de1f3202fc05b0112003406080070fd21fac03480ef0fb9016e3c980c7008b0cb4000c0010f6e003434181f703d60112000c0010f6d010e208838280271a0c00685a70e9618f43a288a30e9e17d43a188351062155c2b484f912d2026440785870b0a0794159840d155e0244367837d05250006021800d0d06155c0fb8001055a22742d281ab0e661d3c3a2801d03e6196c4518997011617c40098250800301f4000800d0aae1a0c0fb801d0eda001c02f832303ee00343418557011e016a02fc1f7001a1a0c2ab805f0f220ce402dc76d003b01541c5400183ee1a0c17085a70e9e19ec17a82bf001a1a0c0fb85570b4e1d14451850d09fa22d4045801d0e8620c43a5863d07b60b8439880b50152066400085e10ca2187c11180f48087003402180c100b61eec03487bd0112029607787be81131a0c00680c103da155c26185a70e861d143a5816b041621a4451863d0ada1d5c044850c80d3003415681ed0d06155c00a85a50e9e1d143a6874b0cc6228c383863d143229bc28983ef0746035c0f983a70cba15b418a890b04a60374360406183da003434180610751016e341800d01820ab42ab889d0b4a1ccc3a78745074619ec32d88a30ada28f44cb8a190116004c3e8805b0dc2089c054821480b70034341805b0751010e3ed80430f6e003434180690089022606b859b089a031431b40698d0600342ab81f70b4a1d14451850d0b3a01a41c5876c80d3003434181f70aae16943a288a301160e7c3a1820b12d2005450a86af076e22a41f481d70f21010e341800d00861eec02d804480871a0c0088007001a010c034807d0f7e03bc05585a680fb1a0c022800c80d301143de40438d0600342ab85a50e861d3c3a585f50c7a035c02d878f002a01840f281f9110a1da40a9828500850186341800d0aae16943a288a3002a1d2c31e80d70e8621a45068a1514be018429b405b801a155c34185a50e8a228c3a7867b03ee0b8445883430152005405d4045857e0462007c1f5015a06e403489670802016a006c7e5001a003c3f24033900203bc3fb400f80fa011400787dd096a1a52007c089014a03240cb8683000e01f43ee81890f2a169401a87430e9e1d143a688690bea196c4518707025a29bc25080330f92036405f87e9001e011c14e8a6906e2242c2e340bf832e16943a6870709421d14451874f0bea00d43ee83c300ca1fac0738057017d036653788af0d8a015c519893b04260f32019c5a50e9a1c1c322874f0cb617d40cb801100661fac07c80650fd10226022832d018d01f603e80a50d060224069407d8eda01f423c40d3815e065c25285a90e9e1d143a685f5104a1c1c2fb40a5818e00640228683018e02940f680cd865a1e4a049c12f012503263b68045065e031a03ec32f008b01c406487c30d06001c3dc80ad001a174400c858f09f21ef42d2874f0e8a196c451807d0f1e07b453789fb047a153c0aa80cd0ed204b43a687070e8621a441a83b3008a) (ReplayFast.packedGroup 6 0x7e066801380e2002e063868300061f74009800f000212d413585a50e861d3c3a585f50c7a007c00581710fc9002e0058013003e003c00084b504d616943a687070e8a228c3a7865b0bea1d0c4348305070a000c01287e503e2283401181cf0fb6046c07783df06b61f7c04e868d00761d5c027811f0bc5007e045800b8d06003400f801300160e1401081f10045008600f800f0026002c2d2874b0c7a000425a826b0fca0ac43a1883500921d34322874f0f8e1edc008816902a6036c22087df0dda119437987da803f000425a826b0026002c00785a50e9618f43a785f50e861f943e381cf02e200443ed80ef0fbd002e0058021003e00a4009800f0b4a1d0c418874b0c7a20d41c28023004e079c0fd81a1031e1f1c1ed805f008500a6009800f0b4a1d0c3a687070e9e19ec4348001070a000c2a886e7049e178c0a1816b0d1a0b5435e835b01fd0086009800f001616943a5863d070a0004010801f0072009e009800f001616943a1874b0c7a20d43a7838500461f1c0a9805f03f6079c00785a50e9618f43a687070e9e17d43a188310002054c1ed80b7008604c4050840b0bb6139432685bf0541008e2d2874511461d3c33d800100aa041c381850d05aa0d6c05084fd0d1d0086009800f001616943a687070e9e19ec3a188690006154404084c1092e067c36b857f032206840c7801f0286179416a873d09fa141409d401f82961e4a005c00f0002002c13f87e4803b003c2d2874f0bea12f426184db003e0074357803d12721ae42ed401f801e12f426184d9077203ec00ec7bf074a1eea00dc003097e0dbc2854015801e101c0b383d080271db40068001046e02c4068804c801b1f74001c42b00da1f64341800f0856003400585a50e9a1c1c3a288250e8620d40008015060a004c25280a700d601743f281b70036000c1918769008a065c057800509c6247426381ca80270054341800f0856003400585a50e8a01b400d821700261eda00ac00f08560034005801500ba006c3db40158d06003c215800d001601b415380110b4a1d3c32d8743106a20c400080150fca09ac011804500ed005600a801b801a000400bc0670fc90056341800f0856003400580150d8e00a43b440158f6e1a0c00780110856003400585a50e9e19ec3a188310e8a01b4000820d0caa02a41ad868b0c3a00ac2ee400d80420c140068683001e16943a5863d0e9a1c1c3a288250e8621a4215806d002a005c25280af13be2224411859f074e0ecc18a85c30c2e0a0c13e828111c6161c04d850903a1005e00f8021002e01cc3db4017801e1a0c00685a50e9618f43a288a3104a1d3c2fa842b00da02d400b82c3003a021c0f381fb0a0e006c341800f0b4a0054006874f0bea1d0c434818f00a5006e00780010d0616943a2801f00361f6c3c9801500421d2c31e874310d220d4215806d0b620c5426181310b0e1f7c0bd8220804310ac03687d9003e03343db801f001a003c34180970f8d007e215806d0fb2007c010802586321eda00fc683001e16943a2800d0dde1d2c31e88a3104a1d3c2fa874310d2005401284a5014e065c05780cf006e007c48e84c70c36010407b40258f8e003c34180150b4a1d1400686ef0e9618f43a7865b0bea1d0c0a98169004a028c31980930422003c2e585dd0a4a0ac2010c05d004100363b6800d00c210ac036806f0646003200fc141142900363b6801f00c210ac0368027001a1e52013c0610472007e00f80750ed9007e341800f0b4a1d1400f806b0e9a1c1c2528823104a029c451874310621d3c2be842b004e005402d4075865e003c34185a50e8a209400f84a5002a01ac030874d0e0e208c05388a30e8620c43a787b500b7004402d816302d2177a030c03f003d01763418079001d007e030801f085601b402e876d00df0c743dc4061803e0c14215806d00420174047876c80bb1db4191801e80b700ac0f08a150c3500ae10882e701e900a619787b6803f007c3b6842b00da0a5c3db401f803e00a43e381fb001e1a0c2d28745104a27dc3a5863d0e8621a403e821d0a0e0512014c00f0d0616943a2882513ee228c3a7867b085601b40008a0d112a1b1436583a70d921a441ad82fa803f007c17882f301521a0c00785a50e8a228c3a7867b0e8600540ad80950a4a13ec0a48a64803f02a400f40218d0616943a7867b03e2007c17280a905f1007e00786830b4a1d144518015141a1d3c33d842b00da000436588170179003e0078682802707c400086ef00260e2a00bc5a70e8a20943a7867b000201bc2cf8931074e1424009c0b3003d003e010806d0fb2003c01087dd0056000400982ed0272091c0a74013805201d43b680130b4a1d1441280af002e10e41d0807b0dd625943a785f50e9618f437788a30cf61d0c434802b000201843dd87bf036e07d420880410f6a017438d8271070e038418989b5021d01061bf80690522297c2a88a18802f00a424e80890786128c03a876d015e004c2d287450e9e17d41bf874b0c7a1bbc451867b0e8621a40158061010a286402d83150b0a161c20682a512e1004e014802b0026022c01f87b48027005c03a876d015e169c3a2882508720e9c03d802b00820bb400080128083169c3a288250dd61d2c31e874310d201f44464017805201fc03a876d005600040db849d0056005c020808b8642))) (q (ReplayFast.packedGroup 4 0x540f780170632003c2d4874f0bea002c0cb8a890e9a1c1c250874b0c7a1d144518743000206dc02887c302e2006450c801b010600742f7401b801e002c0cb87bb0036027c073810f005a1efa00cc00f0b521d3c2fa800b032e1d2c31e874302e21d3438381cf0f760064261833d0afe139200cc0a5001d005e00a83190239005600187dd0fb21db4007801f0b4a1d2c31e874f0bea1d0c0008023002a05c400b4015801e16943a687070016065c250874b0c7a19143a188690032009401e80270faa062c0e7840700420052013c00b001e16943a785f51276027c3a68707032e1284544874b0c7a1d14451874310d2009c0e78a1900d1009e00785a50e861d3c0a980110016065c2fa803d0226038449d809f15121d3438386450cb621a4000880100c6184c4638712804b003c2d2874d0e0e002c0cb84a10e9e17d4544874511461d0c00180250faa1f2c07787cf09860cf407384e50aca12fc410857f00ae07842884025801e16943a687070016065c250874f0bea2a243a5863d0e8a228c32d8743000600440a9802502d2009c2a882b10185009e43b80590422080a012c033001d008e00785a50e9a1c1c005819709421d3c2fa874b0c7a19143a18001036e1ed4028801102a61f0c3df816902e203bc3dd81cf045e101c010c5650b09) (q (ReplayFast.packedGroup 3 0x110a002c001065e004a000c001000700fc005400180061f7400a85a3001e000400b87b9041e00142be846304562ad2002c00f0eda002c0cb800106361e542d2874d0e0e12843a288a30e9e196c2fa874310d200d410785a30fde001400483c3127600f4186809d02260c0c01780e103b6119c230804703061152004c4f90fd20024001800104da0482004c00f0ade12d44ad89210fd50016000800f06361e542d2874f0cb617d4107876d0016065c002893b007a02740898269060603840ed8205008e00240258896800b003c2d2874d0e0e1d3c2fa87430016065c3f480650fd6001424e833d0ac20f7c1c48030802f) (ReplayFast.packedGroup 1 0xd06001c00680090002001418e80030f7100260008323000b000c000800f000a1ee43e480d500221fac23483c107ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293097 : (runProg 6 (evenMask 217) (s2293097,get4 s2293097 0) p2293097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h29 h44 h50 h52 h58 h59 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u63 := (R (R (R Z4064 u29 29) u93 93) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2293097 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4143,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z895,(R u102 (R u101 Z1941 101) 102),Z3372⟩,⟨Z360,(R u7 Z1143 7),Z2265,Z3575⟩,⟨(R Z544 u67 67),(R u92 Z1328 92),(R u57 Z2503 57),Z3758⟩,⟨(R u71 Z749 71),Z1584,Z2863,Z3968⟩⟩,⟨⟨Z61,(R Z938 u3 3),(R u57 Z2070 57),Z3430⟩,⟨Z443,Z1186,Z2333,Z3618⟩,⟨(R u92 Z584 92),(R u92 Z1425 92),(R (R Z2619 u52 52) u59 59),Z3803⟩,⟨Z776,(R u50 Z1726 50),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3996⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z994 u28 28) u52 52),(R (R Z2166 u105 105) u122 122),Z3471⟩,⟨Z462,Z1206,(R u63 Z2385 63),Z3661⟩,⟨Z665,(R u92 Z1441 92),Z2693,Z3854⟩,⟨Z805,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4029⟩⟩,⟨⟨(R u7 Z314 7),Z1097,(R (R Z2222 u105 105) u123 123),Z3531⟩,⟨Z493,(R u57 Z1239 57),(R (R Z2456 u44 44) u64 64),Z3715⟩,⟨Z704,(R u126 Z1539 126),Z2806,Z3885⟩,⟨(R u50 Z868 50),Z1865,Z3323,(R (R Z4058 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4162,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z914 u114 114),Z2029,Z3385⟩,⟨(R u71 Z368 71),(R u71 Z1158 71),Z2269,Z3599⟩,⟨Z548,Z1358,(R u50 Z2560 50),Z3763⟩,⟨Z761,Z1609,(R (R Z2884 u52 52) u64 64),Z3976⟩⟩,⟨⟨(R u65 Z70 65),Z947,(R Z2086 u33 33),Z3436⟩,⟨Z450,Z1193,(R (R Z2354 u38 38) u62 62),Z3633⟩,⟨Z594,(R u92 Z1429 92),(R Z2643 u113 113),Z3823⟩,⟨Z780,(R (R Z1734 u33 33) u38 38),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4002⟩⟩,⟨⟨Z187,(R u92 Z1014 92),Z2185,Z3483⟩,⟨Z473,Z1215,(R u63 Z2394 63),Z3668⟩,⟨Z673,(R u92 Z1445 92),(R u37 Z2712 37),Z3861⟩,⟨Z811,Z1831,(R u126 Z3301 126),Z4035⟩⟩,⟨⟨(R u71 Z330 71),Z1102,Z2253,Z3548⟩,⟨Z499,(R u57 Z1251 57),Z2478,Z3722⟩,⟨(R u7 Z720 7),(R u126 Z1544 126),(R u63 Z2811 63),Z3942⟩,⟨Z875,Z1869,Z3328,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z919,(R (R Z2035 u38 38) u39 39),Z3395⟩,⟨(R u1 Z401 1),(R u71 Z1169 71),Z2274,Z3604⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1366 u28 28) u59 59),(R (R u50 Z2566 50) u58 58),Z3780⟩,⟨Z768,(R (R Z1631 u28 28) u64 64),Z2906,Z3982⟩⟩,⟨⟨Z155,Z961,Z2135,Z3445⟩,⟨Z454,Z1197,(R u126 (R u102 Z2369 102) 126),Z3645⟩,⟨(R (R Z625 u5 5) u29 29),(R u92 Z1433 92),Z2679,Z3827⟩,⟨Z794,Z1765,(R u92 Z3097 92),Z4013⟩⟩,⟨⟨Z264,Z1030,(R (R Z2194 u44 44) u59 59),Z3505⟩,⟨Z479,Z1222,Z2415,Z3691⟩,⟨Z678,Z1512,(R u50 Z2754 50),Z3866⟩,⟨Z833,(R (R Z1843 u44 44) u52 52),(R u126 Z3305 126),Z4043⟩⟩,⟨⟨(R u7 Z337 7),Z1125,Z2257,Z3563⟩,⟨Z512,Z1296,Z2484,Z3742⟩,⟨Z728,Z1553,(R u63 Z2821 63),Z3956⟩,⟨(R u50 Z879 50),(R u102 (R u101 Z1932 101) 102),Z3335,Z4105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z926,(R u102 Z2051 102),Z3417⟩,⟨(R u65 Z424 65),(R u71 Z1175 71),(R u37 Z2285 37),Z3614⟩,⟨(R u92 Z575 92),(R u92 Z1421 92),Z2613,Z3787⟩,⟨Z772,(R u92 Z1650 92),Z2911,Z3990⟩⟩,⟨⟨Z159,Z976,(R (R Z2143 u44 44) u58 58),Z3458⟩,⟨Z458,Z1201,(R u126 Z2374 126),Z3653⟩,⟨Z653,(R u92 Z1437 92),Z2683,Z3831⟩,⟨Z800,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u126 (R u125 Z3193 125) 126),Z4019⟩⟩,⟨⟨(R u102 Z293 102),Z1076,(R Z2218 u105 105),Z3512⟩,⟨Z484,Z1227,Z2437,Z3708⟩,⟨Z700,(R (R Z1523 u29 29) u62 62),(R (R Z2777 u38 38) u62 62),Z3881⟩,⟨(R (R Z859 u89 89) u113 113),Z1851,Z3318,(R (R Z4050 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z341 7),Z1129,Z2261,Z3569⟩,⟨Z529,(R (R Z1312 u28 28) u58 58),(R u57 (R u50 Z2490 50) 57),Z3752⟩,⟨(R u71 Z740 71),(R u63 Z1563 63),(R (R (R Z2856 u103 103) u117 117) u127 127),Z3962⟩,⟨(R u50 Z883 50),(R u102 (R u101 Z1937 101) 102),Z3351,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u102 Z1957 102),Z3375⟩,⟨(R u71 Z361 71),(R u7 Z1146 7),Z2266,Z3577⟩,⟨(R Z545 u67 67),(R (R Z1339 u89 89) u122 122),(R u57 Z2506 57),Z3759⟩,⟨(R u71 Z751 71),Z1585,Z2869,Z3971⟩⟩,⟨⟨(R u65 Z65 65),(R Z940 u3 3),(R u57 Z2074 57),Z3432⟩,⟨Z444,Z1187,Z2336,Z3619⟩,⟨(R u92 Z588 92),(R u92 Z1426 92),Z2639,Z3810⟩,⟨Z777,Z1727,Z3052,Z3999⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z995 u28 28) u52 52),(R (R Z2167 u105 105) u122 122),Z3472⟩,⟨Z467,Z1209,(R u63 Z2388 63),Z3663⟩,⟨Z667,(R u92 Z1442 92),(R Z2695 u114 114),Z3858⟩,⟨Z807,Z1818,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4030⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1098,Z2250,Z3534⟩,⟨Z494,(R u57 Z1244 57),(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨(R u7 Z710 7),Z1540,Z2807,Z3886⟩,⟨Z869,Z1866,Z3324,(R (R Z4060 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R Z916 u114 114),Z2031,Z3386⟩,⟨Z387,(R u71 Z1161 71),Z2270,Z3601⟩,⟨Z557,(R (R Z1363 u28 28) u59 59),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3764⟩,⟨Z762,Z1620,(R (R Z2885 u52 52) u64 64),Z3977⟩⟩,⟨⟨(R u65 Z71 65),Z952,Z2117,Z3437⟩,⟨Z451,Z1194,(R u102 Z2366 102),Z3635⟩,⟨Z599,(R u92 Z1430 92),(R (R Z2644 u113 113) u123 123),Z3824⟩,⟨Z785,(R u102 Z1749 102),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4005⟩⟩,⟨⟨(R Z188 u67 67),Z1019,Z2188,Z3488⟩,⟨Z476,Z1219,(R u63 Z2398 63),Z3670⟩,⟨Z674,(R u92 Z1446 92),(R u37 Z2716 37),Z3862⟩,⟨(R u1 Z814 1),(R (R Z1839 u44 44) u52 52),(R u126 Z3302 126),Z4038⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1116,Z2254,Z3550⟩,⟨Z500,(R Z1256 u29 29),Z2480,Z3724⟩,⟨(R u7 Z722 7),(R u126 Z1545 126),Z2813,Z3943⟩,⟨Z876,Z1870,Z3330,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z921,(R Z2036 u39 39),Z3397⟩,⟨Z410,(R u71 Z1171 71),Z2275,Z3610⟩,⟨(R (R Z571 u28 28) u44 44),(R u92 Z1373 92),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3782⟩,⟨Z769,(R (R Z1632 u28 28) u64 64),Z2907,(R (R Z3983 u29 29) u93 93)⟩⟩,⟨⟨Z156,(R Z964 u67 67),(R (R Z2138 u44 44) u58 58),Z3446⟩,⟨Z455,Z1198,(R u126 Z2371 126),Z3647⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u92 Z1434 92),Z2680,Z3828⟩,⟨Z795,Z1773,(R u92 Z3098 92),Z4014⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z1049 u5 5) u29 29),(R (R Z2195 u44 44) u59 59),Z3508⟩,⟨Z481,Z1223,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3696⟩,⟨Z689,Z1514,Z2757,Z3868⟩,⟨(R u65 Z840 65),(R (R Z1844 u44 44) u52 52),(R u126 Z3306 126),Z4045⟩⟩,⟨⟨(R u7 Z338 7),Z1126,Z2258,Z3564⟩,⟨(R Z514 u3 3),Z1305,Z2485,Z3743⟩,⟨(R u71 Z733 71),Z1558,(R u63 Z2824 63),Z3957⟩,⟨(R u50 Z880 50),(R u102 (R u101 Z1933 101) 102),Z3337,Z4106⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z928,Z2054,Z3424⟩,⟨(R (R Z436 u89 89) u105 105),Z1182,(R Z2299 u61 61),Z3615⟩,⟨Z576,(R u92 Z1422 92),(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨Z773,(R u92 Z1651 92),(R u57 Z2926 57),Z3991⟩⟩,⟨⟨Z160,Z982,Z2158,Z3463⟩,⟨Z459,Z1202,(R u126 (R u102 Z2375 102) 126),Z3654⟩,⟨Z656,(R u92 Z1438 92),Z2690,Z3832⟩,⟨Z802,Z1799,(R u126 (R u125 Z3194 125) 126),Z4022⟩⟩,⟨⟨(R Z294 u69 69),Z1087,(R (R Z2219 u105 105) u123 123),Z3515⟩,⟨Z485,Z1228,Z2439,Z3710⟩,⟨Z701,(R (R Z1524 u29 29) u62 62),(R u126 (R u102 Z2793 102) 126),Z3882⟩,⟨Z864,Z1852,Z3319,(R (R Z4053 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1135 7),Z2262,Z3570⟩,⟨Z535,(R Z1313 u58 58),(R u57 (R u50 Z2493 50) 57),Z3754⟩,⟨(R u71 Z742 71),(R u63 Z1571 63),(R (R (R Z2858 u103 103) u117 117) u127 127),Z3963⟩,⟨(R u50 Z884 50),(R u102 (R u101 Z1938 101) 102),Z3352,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4158,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,Z2011,Z3382⟩,⟨(R u71 Z363 71),(R u7 Z1148 7),Z2267,Z3578⟩,⟨Z546,Z1341,(R u50 Z2548 50),Z3760⟩,⟨Z758,Z1606,(R (R Z2880 u52 52) u64 64),Z3972⟩⟩,⟨⟨(R u65 Z66 65),(R Z942 u3 3),(R u57 Z2076 57),Z3433⟩,⟨Z446,Z1189,Z2342,Z3620⟩,⟨(R u92 Z591 92),(R u92 Z1427 92),(R (R Z2641 u113 113) u123 123),Z3813⟩,⟨Z778,(R u50 Z1728 50),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4000⟩⟩,⟨⟨Z182,(R (R Z996 u28 28) u52 52),(R (R Z2168 u105 105) u122 122),Z3477⟩,⟨Z470,Z1210,Z2389,Z3665⟩,⟨Z668,(R u92 Z1443 92),(R Z2697 u114 114),Z3859⟩,⟨Z809,Z1819,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4031⟩⟩,⟨⟨(R u71 Z320 71),Z1099,Z2251,Z3545⟩,⟨Z496,(R u57 Z1245 57),(R (R Z2460 u44 44) u64 64),Z3718⟩,⟨(R u7 Z713 7),(R u126 Z1541 126),(R u63 Z2808 63),Z3939⟩,⟨(R u50 Z871 50),Z1867,Z3325,(R (R Z4061 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z917,(R (R Z2033 u38 38) u39 39),Z3388⟩,⟨(R u1 Z389 1),(R u71 Z1163 71),Z2272,Z3602⟩,⟨(R Z567 u28 28),(R (R Z1364 u28 28) u59 59),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3775⟩,⟨Z764,(R (R Z1628 u28 28) u64 64),Z2889,Z3980⟩⟩,⟨⟨Z87,Z954,Z2122,Z3439⟩,⟨Z452,Z1195,(R u126 Z2367 126),Z3639⟩,⟨(R (R Z620 u5 5) u29 29),(R u92 Z1431 92),(R (R Z2646 u113 113) u123 123),Z3825⟩,⟨Z788,(R u102 Z1751 102),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4009⟩⟩,⟨⟨Z247,Z1023,(R (R Z2191 u44 44) u59 59),Z3500⟩,⟨Z477,Z1220,(R u63 Z2401 63),Z3689⟩,⟨Z675,Z1500,(R Z2722 u61 61),Z3863⟩,⟨(R u1 Z819 1),(R Z1840 u44 44),(R u126 Z3303 126),Z4041⟩⟩,⟨⟨Z334,Z1123,Z2255,Z3551⟩,⟨Z503,Z1288,Z2482,Z3733⟩,⟨(R u7 Z723 7),(R u126 Z1546 126),(R u63 Z2815 63),(R (R Z3944 u29 29) u93 93)⟩,⟨(R u50 Z877 50),(R u37 Z1885 37),Z3331,Z4074⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z922,(R u102 Z2048 102),Z3401⟩,⟨(R u65 Z415 65),(R u71 Z1172 71),(R u37 Z2278 37),Z3611⟩,⟨(R (R Z572 u28 28) u44 44),(R u92 Z1375 92),Z2594,Z3783⟩,⟨Z770,(R u92 Z1643 92),Z2908,Z3984⟩⟩,⟨⟨Z157,Z970,(R (R Z2140 u44 44) u58 58),Z3452⟩,⟨Z456,Z1199,(R u126 (R u102 Z2372 102) 126),Z3651⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u92 Z1435 92),Z2681,Z3829⟩,⟨Z796,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3099 u122 122) u123 123),Z4017⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R (R (R Z1073 u69 69) u93 93) u117 117),Z2201,Z3509⟩,⟨Z482,Z1224,(R (R (R Z2434 u103 103) u109 109) u127 127),Z3703⟩,⟨Z690,Z1517,(R u50 Z2760 50),Z3875⟩,⟨(R u65 Z843 65),Z1847,(R Z3315 u127 127),Z4046⟩⟩,⟨⟨(R u7 Z339 7),Z1127,Z2259,Z3566⟩,⟨(R Z515 u3 3),(R (R Z1310 u28 28) u58 58),Z2486,Z3746⟩,⟨(R u71 Z736 71),(R u63 Z1560 63),(R Z2829 u39 39),Z3960⟩,⟨Z881,(R u102 (R u101 Z1934 101) 102),Z3339,Z4109⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z932,Z2056,Z3425⟩,⟨Z440,Z1183,Z2329,Z3616⟩,⟨Z579,(R u92 Z1423 92),(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨Z774,Z1656,(R u57 Z2927 57),Z3994⟩⟩,⟨⟨Z161,(R Z991 u28 28),(R (R Z2164 u105 105) u122 122),Z3467⟩,⟨Z460,Z1203,Z2382,Z3656⟩,⟨Z658,(R u92 Z1439 92),Z2691,Z3833⟩,⟨Z803,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u126 (R Z3210 u122 122) 126),Z4025⟩⟩,⟨⟨(R u7 Z304 7),Z1089,(R (R Z2220 u105 105) u123 123),Z3524⟩,⟨Z486,Z1229,Z2444,Z3712⟩,⟨Z702,(R (R Z1525 u29 29) u62 62),(R u126 Z2794 126),Z3883⟩,⟨Z865,Z1854,Z3321,(R (R Z4056 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z343 7),(R u7 Z1137 7),Z2263,Z3572⟩,⟨Z538,(R (R Z1314 u28 28) u58 58),(R u57 (R u50 Z2497 50) 57),Z3756⟩,⟨(R u71 Z745 71),(R u63 Z1572 63),Z2859,(R (R Z3964 u29 29) u93 93)⟩,⟨Z885,(R u102 (R u101 Z1939 101) 102),Z3353,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z912 u114 114),Z2028,Z3384⟩,⟨(R u71 Z365 71),(R u7 Z1149 7),Z2268,Z3579⟩,⟨Z547,Z1353,(R u50 Z2551 50),Z3762⟩,⟨Z759,Z1608,(R (R Z2881 u52 52) u64 64),Z3973⟩⟩,⟨⟨(R u65 Z67 65),(R Z943 u3 3),(R u57 Z2080 57),Z3434⟩,⟨Z447,Z1191,(R (R Z2353 u38 38) u62 62),Z3632⟩,⟨(R u92 Z592 92),(R u92 Z1428 92),(R (R Z2642 u113 113) u123 123),Z3820⟩,⟨Z779,(R u50 Z1732 50),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z4001 u29 29) u93 93)⟩⟩,⟨⟨Z185,(R u92 Z1011 92),Z2170,Z3479⟩,⟨Z472,Z1212,(R u63 Z2392 63),Z3666⟩,⟨Z671,(R u92 Z1444 92),(R u37 Z2703 37),Z3860⟩,⟨Z810,Z1825,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4034 u29 29) u93 93)⟩⟩,⟨⟨(R u71 Z321 71),Z1101,Z2252,Z3547⟩,⟨Z497,(R u57 Z1250 57),(R (R Z2461 u44 44) u64 64),Z3719⟩,⟨(R u7 Z714 7),(R u126 Z1542 126),Z2810,Z3940⟩,⟨(R u50 Z873 50),Z1868,Z3327,(R (R Z4062 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z918,(R (R Z2034 u38 38) u39 39),Z3390⟩,⟨(R u1 Z392 1),(R u71 Z1165 71),Z2273,Z3603⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1365 u28 28) u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3776⟩,⟨Z765,(R (R Z1629 u28 28) u64 64),Z2898,Z3981⟩⟩,⟨⟨Z141,Z958,Z2126,Z3443⟩,⟨Z453,Z1196,Z2368,Z3644⟩,⟨(R (R Z623 u5 5) u29 29),(R u92 Z1432 92),Z2678,Z3826⟩,⟨Z791,(R u102 Z1756 102),(R u92 Z3096 92),Z4012⟩⟩,⟨⟨Z261,Z1027,(R (R Z2193 u44 44) u59 59),Z3501⟩,⟨Z478,Z1221,(R Z2404 u39 39),Z3690⟩,⟨Z677,Z1511,Z2753,Z3864⟩,⟨(R u1 Z821 1),(R (R Z1842 u44 44) u52 52),(R u126 Z3304 126),Z4042⟩⟩,⟨⟨(R u7 Z335 7),Z1124,Z2256,Z3557⟩,⟨Z509,Z1294,Z2483,Z3735⟩,⟨(R u7 Z725 7),(R Z1547 u93 93),(R u63 Z2817 63),Z3951⟩,⟨Z878,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3333,Z4075⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z924,(R u102 Z2049 102),Z3412⟩,⟨(R u65 Z418 65),(R u71 Z1174 71),(R u37 Z2281 37),Z3613⟩,⟨Z573,(R (R Z1393 u89 89) u123 123),Z2606,Z3784⟩,⟨Z771,(R u92 Z1644 92),Z2909,Z3987⟩⟩,⟨⟨Z158,Z971,(R (R Z2141 u44 44) u58 58),Z3456⟩,⟨Z457,Z1200,(R u102 Z2373 102),Z3652⟩,⟨Z652,(R u92 Z1436 92),Z2682,Z3830⟩,⟨Z797,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u126 (R u125 Z3186 125) 126),(R (R Z4018 u29 29) u93 93)⟩⟩,⟨⟨Z290,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2217 u105 105) u123 123),Z3510⟩,⟨Z483,Z1226,Z2435,Z3707⟩,⟨Z692,(R (R Z1522 u29 29) u62 62),(R u50 Z2766 50),Z3880⟩,⟨(R u65 Z849 65),Z1848,Z3317,Z4047⟩⟩,⟨⟨(R u7 Z340 7),Z1128,Z2260,Z3568⟩,⟨(R Z519 u3 3),(R (R Z1311 u28 28) u58 58),Z2487,Z3749⟩,⟨(R u71 Z739 71),(R u63 Z1562 63),Z2839,Z3961⟩,⟨(R u50 Z882 50),(R u102 (R u101 Z1936 101) 102),Z3341,Z4110⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z935,(R u57 Z2067 57),Z3427⟩,⟨Z441,Z1184,Z2330,Z3617⟩,⟨(R u92 Z582 92),(R u92 Z1424 92),(R (R Z2618 u52 52) u59 59),Z3792⟩,⟨Z775,Z1712,(R u57 Z2928 57),Z3995⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z992 u28 28) u52 52),(R Z2165 u105 105),Z3469⟩,⟨Z461,Z1205,Z2383,Z3658⟩,⟨Z664,(R u92 Z1440 92),Z2692,Z3835⟩,⟨Z804,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u63 Z3231 63),Z4026⟩⟩,⟨⟨(R u7 Z305 7),Z1091,(R Z2221 u123 123),Z3528⟩,⟨Z487,Z1233,Z2450,Z3713⟩,⟨Z703,Z1537,(R u126 (R u102 Z2799 102) 126),Z3884⟩,⟨Z866,Z1863,Z3322,(R (R Z4057 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1139 7),Z2264,Z3574⟩,⟨(R Z540 u67 67),(R u92 Z1326 92),(R u57 Z2499 57),Z3757⟩,⟨(R u71 Z746 71),(R Z1574 u29 29),Z2862,Z3965⟩,⟨Z892,(R u102 (R u101 Z1940 101) 102),Z3359,Z4142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293097 ok2293097)
