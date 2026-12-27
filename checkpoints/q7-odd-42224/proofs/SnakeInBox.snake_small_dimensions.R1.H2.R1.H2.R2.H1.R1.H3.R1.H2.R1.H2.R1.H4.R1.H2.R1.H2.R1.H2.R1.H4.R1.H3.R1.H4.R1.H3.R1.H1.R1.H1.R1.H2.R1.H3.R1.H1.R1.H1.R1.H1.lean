import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (lf 286725) (lf 491570) (lf 1144046262788374702) (lf 286725)) (node (lf 118207768879251) (lf 13691846853) (lf 3350935) (lf 118207768879251)) (node (lf 53330676293657) (lf 531476438915268630) (lf 105564391079976) (lf 53330676293657)) (node (lf 6789194545579406164104) (lf 4353927054535982596166) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 40134926016521) (lf 106115288719513) (lf 1007667) (lf 40134926016521)) (node (lf 119309428007049) (lf 128107668906183) (lf 3326269) (lf 119309428007049)) (node (lf 106113677861009) (lf 1810525) (lf 139650460008506) (lf 106113677861009)) (node (lf 129753781928076) (lf 7047274569) (lf 129753781928076) (lf 129753781928076))) (node (node (lf 13758505101) (lf 35738356244527) (lf 8523833435) (lf 13758505101)) (node (lf 990879889489084556) (lf 7315497029) (lf 3227987) (lf 990879889489084556)) (node (lf 303109) (lf 53332690001951) (lf 126458870415456) (lf 303109)) (node (lf 62125695688745) (lf 7449976939) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 11879587985) (lf 35738356260913) (lf 17249067249) (lf 11879587985)) (node (lf 10671579287) (lf 12396644407632368042000) (lf 85772107743256) (lf 10671579287)) (node (lf 100617059377319) (lf 123710025212121) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174686377) (lf 62129856929895) (lf 16174686377) (lf 16174686377)))) (node (node (node (lf 1335429) (lf 34638307680279) (lf 508967238281003088) (lf 1335429)) (node (lf 118209782210711) (lf 179226167279687) (lf 3162383) (lf 118209782210711)) (node (lf 88521357631641) (lf 119311441666201) (lf 131952670539816) (lf 88521357631641)) (node (lf 8560118009301034107016) (lf 131407143297191) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 9740205152083120300036) (lf 105565532782744) (lf 549504032302579762) (lf 9740205152083120300036)) (node (lf 7969822190145161560200) (lf 8560226109437932765320) (lf 3227973) (lf 7969822190145161560200)) (node (lf 6644080675) (lf 15101305051) (lf 126456722931776) (lf 6644080675)) (node (lf 7449485359) (lf 860233) (lf 7449485359) (lf 7449485359))) (node (node (lf 148437157003280) (lf 35738356211743) (lf 17181802716) (lf 148437157003280)) (node (lf 2214846487) (lf 15906513101) (lf 3244383) (lf 2214846487)) (node (lf 1368103) (lf 140202833862875) (lf 139653412798566) (lf 1368103)) (node (lf 62125695639569) (lf 1941613) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 84672462880915) (lf 35738289045536) (lf 17248952545) (lf 84672462880915)) (node (lf 35736342749213) (lf 132506252353741) (lf 105563317338136) (lf 35736342749213)) (node (lf 127005875364007) (lf 843875) (lf 127005875364007) (lf 127005875364007)) (node (lf 106114751733905) (lf 69826572574767) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 2483101701) (lf 531454995955236886) (lf 9445818464107210014928) (lf 2483101701)) (node (lf 17593863946248) (lf 14362935495) (lf 3293455) (lf 17593863946248)) (node (lf 123705863954585) (lf 123159866572952) (lf 123157516910646) (lf 123705863954585)) (node (lf 15772115115) (lf 127558852591782) (lf 15772115115) (lf 15772115115))) (node (node (lf 92919001325701) (lf 1532058) (lf 974903) (lf 92919001325701)) (node (lf 102815008776339) (lf 876635) (lf 3162443) (lf 102815008776339)) (node (lf 11476983971) (lf 123709890863261) (lf 131954818023496) (lf 11476983971)) (node (lf 11879702699) (lf 62129453998121) (lf 11879702699) (lf 11879702699))) (node (node (lf 1187857) (lf 69823216705591) (lf 572024230805094494) (lf 1187857)) (node (lf 6375596059) (lf 14832738445) (lf 3309933) (lf 6375596059)) (node (lf 56628003282983) (lf 140202699612319) (lf 56628003282983) (lf 56628003282983)) (node (lf 11216124835161333678096) (lf 16175177963) (lf 11216124835161333678096) (lf 11216124835161333678096))) (node (node (lf 1237015) (lf 140750441873568) (lf 3162371) (lf 1237015)) (node (lf 53330676293663) (lf 1080987069898653840) (lf 102265050841116) (lf 53330676293663)) (node (lf 26940786663433) (lf 7315431461) (lf 26940786663433) (lf 26940786663433)) (node (lf 450611) (lf 140203907735787) (lf 450611) (lf 450611)))) (node (node (node (lf 7231862348606289805445) (lf 101167352037526) (lf 1007735) (lf 7231862348606289805445)) (node (lf 119307280507017) (lf 44535120453641) (lf 3211559) (lf 119307280507017)) (node (lf 123705863938201) (lf 14967087323) (lf 117660227125306) (lf 123705863938201)) (node (lf 11476967565) (lf 860263) (lf 11476967565) (lf 11476967565))) (node (node (lf 110512261243017) (lf 4362575931) (lf 7986798679) (lf 110512261243017)) (node (lf 1286173) (lf 5436448837) (lf 3293515) (lf 1286173)) (node (lf 303139) (lf 1826911) (lf 1966192) (lf 303139)) (node (lf 16040452267) (lf 128108608430249) (lf 16040452267) (lf 16040452267))) (node (node (lf 3288604689) (lf 69823216672799) (lf 572022031244836926) (lf 3288604689)) (node (lf 3468267126628559306774) (lf 53331750395921) (lf 3342703) (lf 3468267126628559306774)) (node (lf 10847144907794660253730) (lf 53332622934096) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 132503030849705) (lf 1974509) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 47832446984211) (lf 5167980613) (lf 3252619) (lf 47832446984211)) (node (lf 53328528777233) (lf 1761367) (lf 126454307012636) (lf 53328528777233)) (node (lf 128104447402149) (lf 59380607778852) (lf 128104447402149) (lf 128104447402149)) (node (lf 3959873587) (lf 140203907735727) (lf 3959873587) (lf 3959873587))))) (node (node (node (node (lf 286739) (lf 409636) (lf 1974385) (lf 286739)) (node (lf 100615985504407) (lf 13691822212) (lf 3178761) (lf 100615985504407)) (node (lf 53330676293649) (lf 122060287959238) (lf 109962437656616) (lf 53330676293649)) (node (lf 8560118009301034123428) (lf 4353927054535982596134) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 40134926082057) (lf 101717107875993) (lf 811091) (lf 40134926082057)) (node (lf 6789122479188201341064) (lf 128107132035269) (lf 3277119) (lf 6789122479188201341064)) (node (lf 123705863905425) (lf 53332555816989) (lf 109964048269376) (lf 123705863905425)) (node (lf 129754184581260) (lf 7047274537) (lf 129754184581260) (lf 129754184581260))) (node (node (lf 10537246853) (lf 35738356244511) (lf 8523833403) (lf 10537246853)) (node (lf 990878240020267148) (lf 7315628109) (lf 3277139) (lf 990878240020267148)) (node (lf 11342749859) (lf 69825498701855) (lf 131956428636256) (lf 11342749859)) (node (lf 62126769446959) (lf 16040960235) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 7674638256168252833928) (lf 35738356260897) (lf 17249067233) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 12396716465226405969936) (lf 92369177608216) (lf 14966579355)) (node (lf 127005338443943) (lf 123709890896033) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953460881) (lf 69826572574827) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 1335443) (lf 34638307581975) (lf 508967238281003056) (lf 1335443)) (node (lf 963857191877664914) (lf 179227241021511) (lf 3211535) (lf 963857191877664914)) (node (lf 106113677910173) (lf 123709622395033) (lf 139649252048936) (lf 106113677910173)) (node (lf 12550791339) (lf 130857454854342) (lf 12550791339) (lf 12550791339))) (node (node (lf 84122371432581) (lf 1531963) (lf 1040503) (lf 84122371432581)) (node (lf 102815008792731) (lf 8560262138234951729288) (lf 3211591) (lf 102815008792731)) (node (lf 6644097059) (lf 123709890977949) (lf 131954281152576) (lf 6644097059)) (node (lf 4228243495) (lf 860201) (lf 4228243495) (lf 4228243495))) (node (node (lf 1302673) (lf 69823350956087) (lf 2089087) (lf 1302673)) (node (lf 4228128799) (lf 14832738501) (lf 3318163) (lf 4228128799)) (node (lf 30239321546787) (lf 140202833862871) (lf 139654083887216) (lf 30239321546787)) (node (lf 62126769446929) (lf 7584194667) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 86321931657363) (lf 35738154827808) (lf 17248952513) (lf 86321931657363)) (node (lf 53328528793629) (lf 132506252353737) (lf 1245208) (lf 53328528793629)) (node (lf 819750800968704162) (lf 876643) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 132504104607913) (lf 69826438324327) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 4630814725) (lf 101167352037526) (lf 9445818464107210014896) (lf 4630814725)) (node (lf 2147688456) (lf 15436677319) (lf 3326223) (lf 2147688456)) (node (lf 123708011454623) (lf 1794139) (lf 126456051843126) (lf 123708011454623)) (node (lf 1053944579064422562) (lf 130857387475110) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 92919001391241) (lf 12550750362) (lf 8523800679) (lf 92919001391241)) (node (lf 120409073868947) (lf 181426532859980) (lf 3195211) (lf 120409073868947)) (node (lf 93469629776035) (lf 15101304989) (lf 1753174) (lf 93469629776035)) (node (lf 11879702695) (lf 7047028777) (lf 11879702695) (lf 11879702695))) (node (node (lf 2214731785) (lf 69823216705583) (lf 572024230805094462) (lf 2214731785)) (node (lf 4228112407) (lf 8707854109071898083468) (lf 3211631) (lf 4228112407)) (node (lf 56628540153895) (lf 1144037465621479582) (lf 56628540153895) (lf 56628540153895)) (node (lf 11879702697) (lf 16175177963) (lf 11879702697) (lf 11879702697))) (node (node (lf 30238247673875) (lf 140750441808032) (lf 3187075) (lf 30238247673875)) (node (lf 35736342732825) (lf 6107619411) (lf 105563585773596) (lf 35736342732825)) (node (lf 468400752277372964) (lf 59380608024644) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 483379) (lf 132507192090799) (lf 483379) (lf 483379)))) (node (node (node (lf 22541666164741) (lf 101167352037526) (lf 974899) (lf 22541666164741)) (node (lf 119309428007063) (lf 468418346611163204) (lf 3227943) (lf 119309428007063)) (node (lf 106113677893777) (lf 14832853147) (lf 123157785346106) (lf 106113677893777)) (node (lf 96768433094796) (lf 7047274537) (lf 96768433094796) (lf 96768433094796))) (node (node (lf 756688309946753156) (lf 4094124061) (lf 7986798647) (lf 756688309946753156)) (node (lf 88521223397517) (lf 6241787981) (lf 3342667) (lf 88521223397517)) (node (lf 2751766533) (lf 53332690034775) (lf 2080894) (lf 2751766533)) (node (lf 16040452263) (lf 132506789159081) (lf 16040452263) (lf 16040452263))) (node (node (lf 5436088337) (lf 96111964126363120197550110) (lf 17181958382) (lf 5436088337)) (node (lf 10805829787) (lf 62128917192777) (lf 3252619) (lf 10805829787)) (node (lf 10847144912193109418018) (lf 53332622934048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 132504104607919) (lf 16175177933) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 47832447049751) (lf 4899512325) (lf 3260675) (lf 47832447049751)) (node (lf 53330676293661) (lf 47834326425623) (lf 139648446742556) (lf 53330676293661)) (node (lf 128105521160357) (lf 1892455) (lf 128105521160357) (lf 128105521160357)) (node (lf 3691405331) (lf 140203773485287) (lf 3691405331) (lf 3691405331))))) (node (node (node (node (lf 141839281831940) (lf 491556) (lf 62129856946257) (lf 141839281831940)) (node (lf 118209782161559) (lf 1630279) (lf 3211529) (lf 118209782161559)) (node (lf 87045020344130017658339344) (lf 118761685827734) (lf 1376296) (lf 87045020344130017658339344)) (node (lf 8560081976655523119240) (lf 4353900032388126785574) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 9740061028098951421956) (lf 106115288604825) (lf 811059) (lf 9740061028098951421956)) (node (lf 7969714099905612644488) (lf 8560262142083443769540) (lf 3350935) (lf 7969714099905612644488)) (node (lf 123708011454609) (lf 53332555702301) (lf 1572928) (lf 123708011454609)) (node (lf 3288719399) (lf 925801) (lf 3288719399) (lf 3288719399))) (node (node (lf 13758603405) (lf 69823350956091) (lf 2105581) (lf 13758603405)) (node (lf 990879889489035404) (lf 14027432133) (lf 3277149) (lf 990879889489035404)) (node (lf 11342749829) (lf 12913288357382577635358) (lf 139653010145376) (lf 11342749829)) (node (lf 35737416572945) (lf 16040943787) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 10403094675) (lf 35738289143856) (lf 17249067201) (lf 10403094675)) (node (lf 14966579351) (lf 132505178579145) (lf 100065759117336) (lf 14966579351)) (node (lf 127005875314855) (lf 9445746397716005126304) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174817457) (lf 69826572574823) (lf 16174817457) (lf 16174817457)))) (node (node (node (lf 10872832132) (lf 531458844581576742) (lf 508967238012370992) (lf 10872832132)) (node (lf 1253401) (lf 179227241136199) (lf 3244303) (lf 1253401)) (node (lf 123705863954589) (lf 123159866687688) (lf 102266795671606) (lf 123705863954589)) (node (lf 12550758563) (lf 130857454854310) (lf 12550758563) (lf 12550758563))) (node (node (lf 92918464454789) (lf 4501284810151336230938) (lf 974951) (lf 92918464454789)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 3227975) (lf 102814874558611)) (node (lf 11208532131) (lf 14832853149) (lf 1638472) (lf 11208532131)) (node (lf 7449468967) (lf 7584161865) (lf 7449468967) (lf 7449468967))) (node (node (lf 1433759) (lf 69823350956079) (lf 69827243663423) (lf 1433759)) (node (lf 6375612447) (lf 15906480325) (lf 3178861) (lf 6375612447)) (node (lf 56627600613411) (lf 140202833862815) (lf 56627600613411) (lf 56627600613411)) (node (lf 11215908654132681310224) (lf 7584194637) (lf 11215908654132681310224) (lf 11215908654132681310224))) (node (node (lf 86321931657349) (lf 106115221553312) (lf 17248821441) (lf 86321931657349)) (node (lf 35736342749209) (lf 132505178546321) (lf 131951596797976) (lf 35736342749209)) (node (lf 1035923583082487970) (lf 811043) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 132503030800529) (lf 13503521126143666995246) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 11074117765) (lf 12349530278) (lf 9445818464107209818288) (lf 11074117765)) (node (lf 119307280507029) (lf 15436792007) (lf 3211543) (lf 119307280507029)) (node (lf 88521223381137) (lf 6376104027) (lf 105565599039546) (lf 88521223381137)) (node (lf 11879669901) (lf 1908841) (lf 11879669901) (lf 11879669901))) (node (node (lf 110511187435657) (lf 12550750362) (lf 8523800663) (lf 110511187435657)) (node (lf 981871590655615122) (lf 1925325) (lf 3244363) (lf 981871590655615122)) (node (lf 1351717) (lf 14832738461) (lf 1835104) (lf 1351717)) (node (lf 16040468655) (lf 132506789404873) (lf 16040468655) (lf 16040468655))) (node (node (lf 3288473609) (lf 69823216705567) (lf 572024230804963390) (lf 3288473609)) (node (lf 6375596055) (lf 1712209) (lf 3244399) (lf 6375596055)) (node (lf 56628540203047) (lf 1843297) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953460911) (lf 1941739) (lf 12953460911) (lf 12953460911))) (node (node (lf 30238650343447) (lf 1153027619828400288) (lf 3195139) (lf 30238650343447)) (node (lf 53328528777241) (lf 5839151123) (lf 1277980) (lf 53328528777241)) (node (lf 468400752277372936) (lf 59380608024612) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 417827) (lf 140203907735783) (lf 417827) (lf 417827)))) (node (node (node (lf 40134925950981) (lf 12282282134) (lf 1007715) (lf 40134925950981)) (node (lf 119309428007061) (lf 468418346611163144) (lf 3309863) (lf 119309428007061)) (node (lf 123705863938193) (lf 14967070875) (lf 126456320278586) (lf 123705863938193)) (node (lf 129754184630436) (lf 7584161895) (lf 129754184630436) (lf 129754184630436))) (node (node (lf 9731940485) (lf 4362575901) (lf 7986667575) (lf 9731940485)) (node (lf 720662262378037388) (lf 7315529805) (lf 3178833) (lf 720662262378037388)) (node (lf 335909) (lf 69825498701915) (lf 126458199326806) (lf 335909)) (node (lf 1450033) (lf 131957033582792) (lf 1450033) (lf 1450033))) (node (node (lf 5436219409) (lf 96114251522628260181950494) (lf 17181958366) (lf 5436219409)) (node (lf 10805829783) (lf 53331750363153) (lf 3187075) (lf 10805829783)) (node (lf 100616656707747) (lf 53332622835744) (lf 100616656707747) (lf 100616656707747)) (node (lf 12953460905) (lf 1941709) (lf 12953460905) (lf 12953460905))) (node (node (lf 10256777044239291965458) (lf 1459208065542299652) (lf 3285391) (lf 10256777044239291965458)) (node (lf 35736342700049) (lf 531476438915366982) (lf 100066832859176) (lf 35736342700049)) (node (lf 128105521225897) (lf 61029808365639) (lf 128105521225897) (lf 128105521225897)) (node (lf 3959840803) (lf 140203773452463) (lf 3959840803) (lf 3959840803))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 62129856946225) (lf 1204357)) (node (lf 118209782145171) (lf 56630687899719) (lf 3227913) (lf 118209782145171)) (node (lf 87046200935750735069642768) (lf 122060220711062) (lf 123156577386536) (lf 87046200935750735069642768)) (node (lf 8560118009301034123400) (lf 4353927054535982366758) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 9740205143287027277828) (lf 101717040758936) (lf 679987) (lf 9740205143287027277828)) (node (lf 7969822190145161576584) (lf 7969930299079227113608) (lf 3178821) (lf 7969822190145161576584)) (node (lf 2617548835) (lf 1567303803656044572) (lf 123158187999296) (lf 2617548835)) (node (lf 4228259887) (lf 7584161833) (lf 4228259887) (lf 4228259887))) (node (node (lf 253969) (lf 35738356211759) (lf 1941725) (lf 253969)) (node (lf 2214846491) (lf 14832771277) (lf 3342685) (lf 2214846491)) (node (lf 92370051022980) (lf 123710025195735) (lf 131956831289446) (lf 92370051022980)) (node (lf 62126769446953) (lf 130857723322538) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 10403111059) (lf 35738289143840) (lf 141304358904001) (lf 10403111059)) (node (lf 1318945) (lf 114912724066449) (lf 102264782405656) (lf 1318945)) (node (lf 127005875298467) (lf 9445746396616225063072) (lf 127005875298467) (lf 127005875298467)) (node (lf 16174686353) (lf 62129856897071) (lf 16174686353) (lf 16174686353)))) (node (node (node (lf 1089541) (lf 531458844581576726) (lf 508966138500743216) (lf 1089541)) (node (lf 2147688470) (lf 127008023060679) (lf 3260687) (lf 2147688470)) (node (lf 106113677910169) (lf 123159866687640) (lf 1490998) (lf 106113677910169)) (node (lf 15771984035) (lf 1071984270166769830) (lf 15771984035) (lf 15771984035))) (node (node (lf 110510650499205) (lf 1532074) (lf 974935) (lf 110510650499205)) (node (lf 120409073885339) (lf 876621) (lf 3342663) (lf 120409073885339)) (node (lf 11476967587) (lf 15101305037) (lf 126457259802696) (lf 11476967587)) (node (lf 7449600047) (lf 7584161833) (lf 7449600047) (lf 7449600047))) (node (node (lf 11678236816) (lf 69823350956063) (lf 69826438225983) (lf 11678236816)) (node (lf 2080595991) (lf 15906611405) (lf 3195245) (lf 2080595991)) (node (lf 30239724216359) (lf 140202699612375) (lf 30239724216359) (lf 30239724216359)) (node (lf 11216124826914795094032) (lf 1639371844329750604) (lf 11216124826914795094032) (lf 11216124826914795094032))) (node (node (lf 83572884127876) (lf 140750441873584) (lf 1157564758318907584) (lf 83572884127876)) (node (lf 53328528793625) (lf 132506252353681) (lf 139648178307096) (lf 53328528793625)) (node (lf 1384489) (lf 7181492323) (lf 1384489) (lf 1384489)) (node (lf 132504104607889) (lf 132507192090855) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 13221798021) (lf 12349530262) (lf 9445818463007429755056) (lf 13221798021)) (node (lf 119307817394327) (lf 1646665) (lf 3178785) (lf 119307817394327)) (node (lf 106113677893785) (lf 6241869907) (lf 1523770) (lf 106113677893785)) (node (lf 15906250923) (lf 7584161895) (lf 15906250923) (lf 15906250923))) (node (node (lf 110512261177481) (lf 12550750362) (lf 8523800631) (lf 110512261177481)) (node (lf 981886983952621714) (lf 15705260236) (lf 3260747) (lf 981886983952621714)) (node (lf 2751766563) (lf 1008927827197264028) (lf 1884262) (lf 2751766563)) (node (lf 11745452199) (lf 132506789404841) (lf 11745452199) (lf 11745452199))) (node (node (lf 5435957257) (lf 69823216672815) (lf 572024230268092478) (lf 5435957257)) (node (lf 6375858207) (lf 62128917192781) (lf 3285391) (lf 6375858207)) (node (lf 10846928735012546469922) (lf 53332689952801) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 106114751783081) (lf 16175177933) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 47832447000599) (lf 1613893) (lf 3227907) (lf 47832447000599)) (node (lf 35736342732817) (lf 1522266157846519826) (lf 123155772080156) (lf 35736342732817)) (node (lf 468400752277356552) (lf 57181181870116) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 417811) (lf 132507192058031) (lf 417811) (lf 417811)))) (node (node (node (lf 22541666230281) (lf 106115288719529) (lf 1007699) (lf 22541666230281)) (node (lf 119309428072601) (lf 468418346611146760) (lf 3178801) (lf 119309428072601)) (node (lf 123708011454621) (lf 122060556427418) (lf 131953878499386) (lf 123708011454621)) (node (lf 129754184630412) (lf 62129454243881) (lf 129754184630412) (lf 129754184630412))) (node (node (lf 10537279629) (lf 1423172670715281436) (lf 8523833451) (lf 10537279629)) (node (lf 990879889489084564) (lf 6241755205) (lf 3244369) (lf 990879889489084564)) (node (lf 2751766533) (lf 69825498701911) (lf 131955757547606) (lf 2751766533)) (node (lf 35737416622121) (lf 1925227) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 10805715085) (lf 1581121) (lf 17114710238) (lf 10805715085)) (node (lf 14966595743) (lf 62128917192721) (lf 3219847) (lf 14966595743)) (node (lf 127004935774371) (lf 53332488618016) (lf 127004935774371) (lf 127004935774371)) (node (lf 11879653521) (lf 1957999) (lf 11879653521) (lf 11879653521))) (node (node (lf 100615582834835) (lf 112713432342661) (lf 3326211) (lf 100615582834835)) (node (lf 53328528744465) (lf 531476438915366934) (lf 102265856147496) (lf 53328528744465)) (node (lf 128105521160329) (lf 61029808136231) (lf 128105521160329) (lf 128105521160329)) (node (lf 4026941476) (lf 1080995317913796782) (lf 4026941476) (lf 4026941476))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe0a32ec1650cb7088c10a457988c215e232cc4250325195e11e82008c9705043254655827211da328c11b0ca1167e1f7859e8ca70fbc1c6464f865a193a2d2c1e10b491946085804e8a3f0e9428f405780aa015c207464f866a0ada0dac27104de03740da405380ae014c1ae447983e207fa0a7c14f029611e2326c47b0c97135c10040dd81ba085a324c3a7027a05ca323c135040919161f483e30acd12561cb84948c8709dc1b9464185b60d7231fc23d04cd17a613484190b1203c408183e907c611042b385e90bb60b0c1ac463d887e18f22fcc3cb0bf1179e1f285e7083210fc2ef463d8882159a31dc44108a1176e16f85da8c7301dc0f1842705fd17be09e85ee87630b6c1d8840c8c6f04041344635883e1052319c0f5011d18c60788266851312ac144462f8282080a316c0ad046107b621b862c83b307b40ec462d83e2092c107462b851218a625684b489270e0c1c0815109260a22313c01b0125189611d8200882b10d419f845087e70fcc20a40c78486031c133422d835a06a40b940c7818e08b2311c17302920852310c4b506da11da30fc1bf049a099230ec25108a5186e1f184528c330e9428440fd81fa11ea09fc01b027e05da30bc177024e05d20adc15b02e918561ef83c68b1704f42c545e18bc2145a309c10104cd184609e82048c1f0f7415b460d84b2095c245460b827a1742304c0d3011d17a620785e905be122a303c0fb04cd18160b9801102e9180e232846d0a8918060e38268898707040d581af02e60dc420541fd83fa130a2ffc475093117f60df824104c9115e232846b0a9501f622b807c8bf7032c066845484ab110c1a182548bd3103c20582d70bd1094e221825307d2114a2fcc3cd096917ae12285ea8bef0f9421984508beb019403745e183e617821abc40d06ae10622f9c3e30796102a12ac25508a917c6126824f08f517be1b4839b06e917b622182450b1117ae22185e68bd30f8c25c4589886a16222f3c43307ca114a2f2c47b095a0a2a2f1c3d90891178609e82028bbf0cf41a185668bbb008c1d881768bb70b5c2b345d9867211722ebc437041916360ef81d3009d137e110826d03aa020c10b44dd83ba08941364035806a0bb403144db815e08c226bc1f503ee11da267c02d00c5132e19e833f097611f4246847f09870db421444c183e2083a059c0b3001912960c882b688ff129423f44a1894a1282159c4cb056501262658048800b135c00242f789b60bda24dc4db093512b626d84ac8973137c2c6447589be11d2248c4df099d122626e848885ef130417b448d89860bda159c4b905650126248804889131224024447b891a0122002c47b000911fe23f80048afb088c2be4553887a154a0aac43b02a91586112856083430f540d04459873211622cac1f90b2912561f2848f86d20e0a22bc00508ae125212dc48f04b511d623a80048bab0ce422f45d3810e085a291c0390a4517461ba8425040506360c6822e8abf00d42af44b385660fb425984df09a5173e0448216859f0b3c168819e8b9b0fe420a45cb832208ba24bc2c7059e1052153c2a7009104160248105054f122426e849682ff05fc153448f891e01220c2c1350309172618d82308abf0bb42af45c781ce09ca2bec217042a020c2be431986320c0a2a4c42b0a91171616582c705490b160f482c482bf106c10041338286057c0c6813286770bcc19d82fc8b8700fc08a80c488e3137423880048953136c25445c1834a102a243c4db090d084e10f82128b7f077413744bb89760aca2dec13d074e05da2ddc07500e611e22dcc13d0ae5155616d829e83c701dc21e820e83ab078c0ea804e839b073425ec5550091122e245804885c70b8c02484bd09ba12222dbc3dd0b4916d60b282148b6703ec13545b185b60d7a25ac4b5056516be04283048b5b03d401180928a9310b42a445ab810a16a611182168b4f07ac20b44b78776105a0aec15d042911f6159847d096d169602281a2834306440d044a38736054c0b94275824207a4112827484bb012412e848f891e135c251406180c2013a2d1c3d1082116861f7838a83b30764027459f851e0e2a258c1ef03b6013a0dac061036a013a239c47309620aca22cc36906e9115e26f847485230a541dc829087870f0c20081b9045d038e071831d06a5106622c841908ad167620d842108a9166e01f85908b3314e42cbc4690a69165621b8251041d164e1f584508b2316142c0458f87ca10222c6c4b30565162e11c82048b130cfc22a458781b608c22c2c18b045d160e1fc845a8b0312bc027457f830e04b40c4457d82c2013a2b8c1e10ae115ee11e82048af30fd422d457786d20e641bb457583e208322b9c1f10405084e0b08212858b075c0274283855a0aac16282828ae30f6420b456f851e0e422b6c1dd03c214aa175c2eb055915ae07180b48ad3094422a456780920acc24584df0965159619f835a8ac703cc135456183d6043c13a44af815608c2249c4af0903012424084928abf00fc0314193827a07fa097c1a3033e04bc0c9455d83e608e4100455b807e068a23cc005009211d426f848a88ef001423c84768ab307c41004557800a0acc23b84db0969155624484dd093d05560aa83e70705154e03d83410492154617f8427041d153e16b832506bd1536191833b06b5151e1d283990a8d) (ReplayFast.packedGroup 6 0x1b60b08180802b005429a403584c600d2026c03100da098c05180358212013a00ac04d0446026c0718071010a01fc041809701320c342998537067e0bfc20f85f70a720eec0ec81890afe00342be801500690ac6126805d0c7a164c2b342638066045405141c582120ec2071c5a90099031e0db86868173098c1ad409580a605da026c04d0a4901a608480bc809b013404a80690a8a141c0e28507011a02e4063809d0a3501a629d8505009a0214071808300d2161402780510a660cfc27a823d0c620ac2071c04d012e0254071850b05c6162c29042e3831a1a6c34440e3809a025404280e3013b164434d85c2809b026c02685450a0e02740e2c4f7031f08f40f386990c3e071204ec5450a0e023405c80c7013a146a063c44303e608e425085fd018e041c122805904c90136026853a813b0634171404d809a0274071c5190bda145a04ec3a701360b8a026c2170a0a013404e83a700d10276026809f013a026c1848293074e0c1c19c80e3017e1474223818f078e0f7c1c98418874f0874098822e809b0134353406989ea01a41c9c2450a2d01a607d841b04cd013604e809b06120a4c034809f009a12bc18380e306a602de19680be809b027c04e8169016e0874026816c85c7087411781b702d9026e32e809a8563079c34c81f70c7211ea150c0f90cf107de21082008137026c29240f1898e136419382b107d9026e04d80f0838b07dc1358267038a17c20fbc0e901ee11ea0f3c1f7040103c628380f10c21051e2ce820081e3141c046823d047213dc28d818d0b0a03c42c8829700a2079c01f85430d260ebc2de864902920a841ef8401081610340d083cd028e0b840078487097d03c611e84f70472146c18680850ab608c42e58217015e0274279409b81360c2414b80f1072614ec31885050c3e14cc27a833f01f609ac35282bb06ba071417140f1813616cc34e850b01e21a942a581e70b221962078c0f102060e9c32cc55d0a410e9e103822b0b22079c1d5854b027a19641bb866f074e097234ec309052e0dec31885330a0a059c19f861f095e06342c2855f009e170c02881e706420cb419a85e50a720d6415b833b0d3918c612786308a33157428c45b3813614ec28282390612145c299833f031a12bc2c2855f009e079c2e185390642071c1d7835b04c616ca04dc09b0d5d1ac623d85f1037e09a2357c5050d4f13d41e9c13d0af50e4e11e84f482d3010c006409b8136059e2ae85168137141404d8167010a0c320b3c1670abe05a42578392813712bc04e809b02d20e4e296804f0b860cb419a82b7094a0f4c1ea83c7072614e234dc32d066a172c15b467b81e20d6a2afc06b00da00322adc1690b0114a60628019066a0a020b4c1690439147632780be80d3021c03480e30cf5144e056806889f3172c3168231001a02bc2c8806d09e70adc19a85c2805701b40158115014913c60c6868883df07bc20b41218242043c0274247848e070c13243b1822a013a1c9c3df0725079e0f381150abd0e4e0e383b085230e4c148838c883713cc11e823909e1057e20d86a7085a10c40af84f90a26087c0da44f98862106c0af850f02ca1a6a0afc15f085a106c2ad8529047a08e427c851d0d5b06342e5862d046200342c880af028a077c2db82b68d57149411c85168ab7156c20d44f38a2a08ec279455b8a4a08f411c84f50a2e08bc099862d046200340578591028a12940ef83dd0ab506d623281b48a7b10b4217853c8d530e941d485308d4f10ac29d441b88361412352c1c704d51a8e1eb82e5082106d60da845a8d4314d419984f48d3f034c048469d877e176a18dc35f062a0d1205bc0bd018a0c6c05b441b827a106a339c46f08910aee1ad82bb06b9106e20d820289430914339423f894208fa34dc21f04291a6609b82048d2f107c2fb4487890e009a348c22302b9181e11e86068d1f051434741f983f21a4217dc2fb0709175e0f8824b0bad07ee0fd807304211a561d5850486af0d5c13446938a0e071c2a141e383e2078a348c2510bad07060e481c10bbd1016220833d08a210141ac468f8086068a31cc455035e1142153c18b033504de09d813708ed041e153810687a706441e983ef078d17a61d2840c8b670cfc2f444c3847a16ca1d3c3a70985154621e85508b4b10f431c40e1843e03821edc3db0b4918960f986248d1b119c2c1459f876a167a307c3d50c1d1a2e23585e28d13031405f8043015a0032343c13102d91a160c882348d0701dc319427b84f605041bb468187aa1122321c3c90c8515be0b283b90add18ae19f833d0c5519fe2e7804e8cfb0cd4224467b810e0c1a33cc2dd06b908de16e829e8117022c11b465182c20852016c1df005a05140c4408b80ce022a070c217042a058432881e9009e038411846518ca209b233bc34308a912562198494872f0da41cb83828ceb00e40c4408b81c2022a150c38d05420e4a0b3c167043119ce11c82668ce3001c00581468cdf071c13240db8856092c22a406181b60182336c13d03ee080a25ac323067a0d6a246c4b5091a10fc214466b86420d7a334c00d00fe0862333c2db06b118861b586208ccb08940ebc1e903ae013c10dc0830435189e07a84a7840616b4313842503ea07dc1ba84a706ed198e191833d06b1129e160847188e2129c13e466183aa09ca32fc1a9034a)) (q (ReplayFast.packedGroup 6 0xfec29b432b87de14da0b2c1650a6d0c7e1db8536863b0ee429b430b876a14da0b6c37b02d90c1e1c7853685d70e3429b42dd872214da164c38b0a6d0b1e1bd8546857b0fd429b429586f60a52158c37b07790a4e1bd8292844f09cc13881dd044d024607f8090855b01d4077808e814b08f405242a7844209c2141c4df0b0a0482109c1350ae500ce019857c81d70b6c3318307067e0c941ae82a101d61914095840c812f048404b8212831300e4112818883ff08ec0ff426b83d609ba127c4430ad106160c2857c82bb087c0ae40f385ba0d62052c0f3020e09ac12780a481db17c413380ed04c9098607f801f06be01740bb424d876a0fbc209424582be07cc221842882ff05fc1524085886a0212116c3e702a20e1a107c4430c3907de09a856d0311031e0a480c70c2a0e0a032c065046106fe25484be83730cfc18041a9880e128a0b4c2ff05fa01ec2f2412b88a210640d3863c81ab03540df4127885e0a1c1d083848233032c34f40fd8282195207dc12b024e0dd207bc13b0ae502fe206835d07be175202cc3c503720ffa02ac0cb0c11008618e856a803703ec12f84eb003613d408c833300aa006c27a80fb06660d5401085390b32178a010c01b01f600841aa82650386016202ac6ab031a157c06280bf02d1006e010818f047a00ac215826504ce03dc074801b035203f2010c0fb06aa0914275851700421a8427a84af0b0a0634027855f0b850086125850f09d6093412780fb041e14e402a8021031e141202ac23d09d607dc29686110a0a088c2d5806b0b6a14cc07b853704d60a1c02a420f847a056c03540fb885603ea0fbc39907560ea4297865d0a05051e19f85a4802b057c00a410982921252076c1c301d900861858223007216ac2da8108803b007401040d182ca0872064c0c90bf6108410740cf847a1562066c0d1019e16741074059828e099c1328059019900ae11e802a839f10ec0e741ed858e0b242244099886602620ecc4390561073e1cd8282806f00dc15641bf82be13020cec15f0ae90616019818081130224027415b839603dc135410781e618fa07ec1f708a500ae13282670396070c01540cd819a041a076c0ed01f904be30b815a817f02b405f832b06620aaa084c2950211015602e8055053904261dd82ea81f7112c12f801481c7008c1d9817681b70b3c1688497037204ba00ac0150a49030e26d82b68123014c04840b987aa06440ce401b897a073a00ac535002a006c31884eb0202184c13580a5849a081404980550022193200dc23d09ea006c28286ad0d55027e0c682310c5a08bc057800d094a05142db401b847a13d400a809f0b7213940808093003e006c09e80b90405027e052809e8173135c35885f106861672052c2390a2e00540b78229027a0eac06180a508820cf422a40a5827a0eac05c823d064e0294262824f068611f421f845481730afc07140a5875604f4052409f8172027c0b340b988820cf405c8454813f005409e83ab013e03ec1bc82bd01b503ee15c80db89d604041af409f875604f404f801502de08a4052c0810b220144052843f0782114c061c2610c4502962398567099a06fc126822d06ae0f3a040c3ab0c150086010814e802b005429d4071807209fc00c402b81d201aa00ac02b0a4e005428881d90102146c11c8071007206141dc83bb0a8217ac2a14081805601c400a851103e2149c040865709ed02060ec80390c5a06342af800d028a010c0d0801904fe0adc057832d018501c600a802b0a2207c429381d9040208f411c84f70a3618b40c6855f001a00c40a2804300320a04166833507b619ca035c47b006b192c102402b83b2020401a852500d6092c26080db0aba01c407d851709ea18b4015406b8a66092c2ae851703da181c03884f500d600ae0c6800d0abe00c40a2804300560294073810904d2013c0de82a6816f02bc196831e815307c40938202813f0d0c33d403581020764292824b0aba145c0f6860700e213d40c6862d0abe00340188145008600640d08035061214cc13f80db056e039c05b4035828a00c402180190152027c01a828103a616da0c2c24b0bae099423c8149037a0612186c1d3054d0c1e19f866681b70cfc12580db0842107c21f8441041a154c17e841906ba06b41bf82d98bb60fb425984d905b2120204cc3e501310b8e1e882b6855702b434282b68507054c24742198506005c155402782ea18140134081802a143a035c06b010107660ec85048103020428941d9802a04562dc850e81c70b0c1bc40b7815e02da051c059014502a60218528813710a42268382802b005429d4099870610742fb40858d2e0bfa00ac5350a4a026c32e809b0446005405480e3010a16bc10c828502920262054c09b002a16ac054833f052a088c08a8039042e01c404182ff083e194402785370bee0ab429c4115867e14dc11181d9056102a611185190ca212bc0278033022a06342af80a885630c04143852c855b0eec15640e38a6614dc07184f48133026429b42ad85da0ab2131c18d09f1034e06982fe8137026c292409d80a605d204dc50502ce02740c7809a813b14140b3818f013a13d2034c0ab00d10766038821681c708f4071409b813613d2071c0fb067e09ac318826706ba0aec2a682b0814701741ae409b831a157a04cc36907320e1200ac0150a75) (ReplayFast.packedGroup 6 0x16e0f0827c80b30ccc1948360809316ac2994021845e08c40108048809b088c026405383a601b2024c05908bd00ce019805300b6012403f800c80930514024405b8092088c09681d70afd014e024814502f2012411181430cd1012602981610092088c04182c5024209b2024c04900a6058409082230066029a029c2230cca0612024c04903d215f2024c097044609b2023c047092a14fa023c33f013214e2012c1230222013a00ec33308b9004e11f84ba80030004128824b067e0124009801d00a6009428084ff010a1422012c00104960944023801d0896009428a852b063e0e842b9852b026a15b41ec80b90ae211240f685c90c9e0cda012c33f0002092c0248013003a0094029c4e909c6014c276401d8862016c02480470002095c12c825104960cfc17c844b0806007402880a3004e0b7c190840d06ba103c1ef80e701f20f2403c809109ba139c270822f0b0206dc14840918026141203cc3630891016e0098049008e0004128824b072a15cc09a805b09fe139c28a851f044a11ac0f5856104ea058a02dc0010092004c1258573067e0e5402d809100f202541d283a90a4607da04ac33f0002092c2b980490026016c048807903ce0e9404a82970d5102561ca8531007207da048c5010c32021623581e50b0a01ee090827280f30894292405b89d2138c02983a509d9014e23581eb04e6039c1db835a804f016c1ad4013875610c402480470002095c12c824b067e004c00e809d03920b7c105840d06b2103c17f83c105860bcc23e84c500f1007619f801d0bca05a419d863507c619142ed82bb06b20c94082401d867e03ac08286408027007419f84310092011c0008257004e0274029820b02960bfc180841f05ea105403d84ab09a60a2c1f682a101e608dc15780f1002611fa03dc13b08e901e61ac835d01f20c9a013c33f0136095c12c824b0c1a122424f802700f60bfc17e807904160744302817508ea0a64094835906ba10a408283250c7901ee23d82f5026d009e12c82570912127c241824b0bca06e410581d1004d0076000825704b2092c03d8489093e00740e88172803b000412b8259067e10c403d804704160bfc18082f5003a179203dc33f0146025200ec00104ae0964125801d02ee028c244849f03a101260008259067e10c403b809b05fe024410882f5009203dc0a74049867e01dc218800101360844023825704b20244024849d01520562023c001067e10c4023807701360bfc1808211083e0dfc20a404780020cfc218804702a60e8c03d80850137109c10482fe810b0214108407b867e108c03d82fc810b0bec04d407b883a0df420a40478002092c19f8047010a0e741058098808f14142758525004b079c29c4001828e0cfc21885510b1210642ce807b00f2107c220843f07be083417e8149035a0a141bf830705b20e541ac8047091201240b4863d0906127415f829f003a00940008158808f0cfc21885890882106421f855100f6167410681ad083e0bf41bf82d906b20d740a483df050a0c1c1ca804700a603e414f82bf08fa1314193405b80b60d62023c047067e162420c80a3083e110421f82fd05b20a2c1ac84ab095a12e426a82c3081e0fb204ec33f013a028e19f80a280cf087c102835502260b14137404188e6120a005c5cb0016001c1188585016602c4033804f056e075410b804107ba087c33881a2874300541b143798a76143c1dc845a837f0de40df840e847308e42ac428787420a1c1c040e984720e64074411d823a013a1e2c1e1096d04960898125009d0ef627a80a500350b8e1eb82e287730f7c0e7436789aa0fb21a6c32905d30b8415b42a785d20d32087c10f054d0d960e385dc82d310f40b440c981960322066c4370199043e110810e845b0e7c11641b9886a06e2127c437049d0d5610f8270802b11ac00a431186aa0c42187c355061d0cde1aa833686c70d5423742f186aa0bc21a9c35506a50d861b28534869b0d9c29a4123824614d2092c1250a69043608685348223044429a4113822614d21a3c3470a690ca6194853486970d8c29a42ef85de14d21a4c34d0a690cce1a48534865f0d2c29a42e985d214d2170c32f0a69047608e853485730ccc29a426b86c214d212dc4630a69047e08f8534840b11b429a42018656168a00ac46108d200520f3c46b04d501f60f3815f0c66189407a8201012608142ac842103ea004415c807d067e1624029863904b50ae602a8676802b005429d407f844601fc10b427d877619d20dfc2b904fa06fc170439b843e0e6a133c68d009d043e137810f0961018610f806084cb0cac1e34243863e11ac0f583d10656104a120c25707d217040ce41ff83f216540ac80730bfd06c60f981fe81d30da40af80e900d6090432f826481d3090c074826680c308bc118827104de06c4030426b844a09aa1dbc3210d15042610a81090735083e0af820e876b059432d404d809a020c02741638306058c02743b384e209bc08781d48763013c2c3826c836706cc0b5437b868617ec1ad405986f60162126c24d0a6d031e1bd80c6874f168429b40d181a214da1cdc5b50a6d0e4e1bd853c87230dec2a44291852214da1c7c56f0a6d04ce0998536871b167c29b438b8ca614da1c4c5790a6d058e0b18536870f0e2429b428f851e14da1c2c3f70a6d0d5e1fe85368663))) (q (q (ReplayFast.packedGroup 6 0x13ac00d839906d200ac00a853903c2008428782390a2e00940c6800d0abe00c40a280430d1e190c00c402183c20da411180490d22003401881450302016c0a481270a59005600b84eb003600ac20180350a1e1a4401684f50806005429d823d02b603a40108516805b088c006855f006205140218053003201340e281df005a133c15182b0806b00ac1b48399047201ac28b84f5031a00342af8031028a010c03480190c860362015c02b00fe143a015c2390a2e18b4012c0cf09e9006e00b84eb076a143c012802b00350096012801b803614e2012c01709d60ed428780250472145c035813309ea00342af804300620514034801901b20b34140402b847201ac0648516804b00e418e80250a1e088c0b2857d03be061a012c01b0a7208e4035851709ea04cc2af862d001a010c0a2806d00d201c40e28085017a02bc252401b802a0e2429d4017802a14ec00b801d08c20f640808449064217641ad40178a72059c00d80150a76005c27a823d019e056c06a401784b60ae400b86810185006e29c81670202006c015860104d213d428281bd013d006e00a853b074a0244080818d00aa006c0e181ab035e130c324840b09ea12bc28283c90c5a0364006401b8456005412e81f10c5e006c09c85bb011d006e2b9825c802f0f7433e40158aba145c1de80b1002a136c0c682d50a0a08c4117862d01561294006859b0b1a0f7419a85b7002e0b4a00ac025002a006c225825f074216640e5808709ea08f401a40878aba145c0588505010e02240de85cb0b6e030a01ac03501d9022609a8143028a00342bd84f5015a08d40c58199012e0302043c1bd0aba021c28b4025802a06f42ae851701120094043c34d0d4202e411e8646804b022400d855d0a2e021c29c83a501621414225844907920f541e183dd08120adc1f2802502ca0a441a380b7014a13d2044c01b0aba145c08080a506be0d7427a832106721a0422483dd016e0ada043c01d07b204043358448802b02c4282801500360ea41d283990a5a14e400e810104d20d74125833f0a1e0e3c2994015810e006c080826906be0d74190844f081a14e400a85e2810f02c4282855d0a2e007429c840f081a0f241ef83e50036023409980dd069a08bc0c580db0496143c084816501a20a441758089010e00340bd817d007a068a06dc55d0a2e02c4282802b04d213d407384db01b6129402280c1015602b406c806e81bb06441e340b18896006c046816f0aba145c12f8229027a063c27a80e10742063406e81bd038e14e42f183d9065a0cd415584a50162003206ec3ab02e618dc0a480dc81c30eac336813d003a14e40e383650b7a04fc00f81bf079a080c21281f508e20dda06ec24b042a143a06dc4f10a2d03662c6868e819318b427a40c5818a13d2051c46b03ca0f6403b8585009e161c139409387a20794126407785da07ba02fc32d09e9016626d84f4806f14cc03b850e804b006c0b3850f0496041c0f184f50a660d1c05b401d87b2165c00e83290891007600e853b004a165c02c82b707ae00da02cc01d0a76165c1e880378a4a006c05286a108910096012859707a211240f28273024a0d2c1f9402587b2165c1a68448803b0f642cb8449006e165c00e8025024a016405182e8806f0074177859708ba0d24133402583b6173200ec59701b6007417082a701b2024c2c180df065e0f7c15e8025009e0a5406e80370452141422580c900be0de206ec52d06d20e4c1438532803b028c15b85970039036e1ec859701b209ac22440d98b2e1172064c1670a49028e1f880938b2e116a042c58d028a066a036c145061900a631c83668023057c05180c90c8100160f8820301ea024c008863300e61a0c156813901fa11d400284c9010a121403682df0051035e07f80570125035631281070ac601540d3825c81a7047c27a407980f2145a053c0a7081606940d3819c819b09040e6840e819710ac12940bf879e0acc26840b5827a073c0d48458816708841d94047873210b41f28495008e02740a885e90b1e07240b883cb079a179c08c85668163010c0cf40a98302060c01c82b0814f06b40d7819c8147035c06a4099887e186a03cc13d036101b618d835c80c30f7423581e501b61a2a02fc21508b601e40dd813102d9014619f84430bed011e1cf83e505b60b7c16b809d00a2026420c845102a2107420f843f0c7a0e0425c8047051101461cf83e505b60b7c16b833f0686124c1b785df0c5608b2023c34101a5008e1e683cb075e10ac16d8023053e0dc40718407038207243208419019604aa013c639004e122a020c6250a2d003e10f81b50a75002e030846b043e08c410a8149036a0e6c1638067001e0584070815d03ba09b41d880e701ba011c005400f843e08c410a816100c203840ae867f0b9e07a42e9826d016a017c059814500d9002e0b78051043e00cc10a814907360e4423584ef08ae13ec005800d016a003c016831305620e5c049854f052e0f8402080288137026c1af409d867a18ea04dc31506b9025e086811c810b132407a81f10862153c04b8641064602141a2407581de096403a409781ea16c204ac4030ada0eec20940918396040c16f80be80eb01d4066834301b101ae11e802b02b6091c124806a8117081422440858c421232041c40b081201740e640798116085a036c4450345) (ReplayFast.packedGroup 6 0xe942a7804280130f8c00740038042002412f8049000a10ac00183ab001a011c29c868b0642029409e85ef04c20efc2bb82c1003a004a006c00d0102000a006c0070a72003400183ab0012081c0468049000a0f2400b80230a2e14b42c28059045e172c0158063094a0294025803f004a027a001c049000a10ac006820704be009c28283a50016145c12a80cb00360da424a83e500a2091404e80830bf2126c17b800302ad006e006839b0a09005e1e583cd000a10ac02480cb04aa110c00f84b9080a0c5c014400f80ae00c2006c11500120124002825f004e0e94287850500ea07c4317800d0082029c00781f901f607fa007c005085600240248027074a143c282800d014e097c03a804103e218bc2e8800f027203fc01d400d80120014215804903e218bc1e483cd0796003428b8443049e165403984ca801b063400b800d0149005e0158009011a006c017801700ca01ba007c009004e0e942e88135001e13f40ee80450a19003e0a0813900920e94053800e804f00f4024401d88820cf41e78491004d004e2f783690cda0124002801306f602fc1f58383082a05440a6849308f6007423b40138842004c0c940298cda0124002825503e607f4122862f08ea007c014401d803a18ba015c09701220754027818b006e067a004c04d09d6081c0448221001214e4019802b04d901362758089022a1374282403180920b6c14e8031051a09e43144045808a02e402c82b6803f1264245801f039204ba015c1bd03aa00ac324404b810a0752024c0490042012c10286a100f6022a025c5e10a0a0124010820500d101260248079004204f41d58203084a0dd42e583c9069a022a024c0210a0a077410280670a1e156411d80930a2d00b60ee802c808704e400280fd08ea155c2fc83e3013217cc204805d0c190106002836907ca0554041403d8a72001401085050d1611ac003832103ce01041498311008614cc000803d0ac9010e18c807106050106010846b0d160c841ec8005002a0eec04a83c501460f7c16a851706be083c01ec0e706aa143a009c005087e110c009403b891611ec23a849b02b207ea015c149005500260448221001100a6002836b06da188426584770052027201bc07f046500b618e8188801f023c03985bb08ee035c16f809b0bf10016016803b006e00141d584eb027a189a002c03b0042141427581dd001e143c002853907b21a2c2b98041026a08bc0d185c905a2129201bc037004200f40598114806f00842828225007a16fa016c021007a010c01d8037075605bc010803d06d210b409e84590792021c02f8449056e0c84063802d016a143c036821d067203941ad81d50b8d00b60168538806f008401e8037008701b40308053014a00f4224804b0c1d00de01d8043004214141cc803d001e0124201804d067200dc190805a806f077401e804d067213ac137800f06d211241e483dd07aa0dcc15b827700ee01540488295061e00dc29982f102fe076202dc35b01ce089a026c03d00d901260ee80490a71010e01080430a09012e03b805b009500ce019850480930124026827300da037c02540338066143a021c089044a00f4138400d808601f40064043808605140d0405380a601aa04fc09f0bea031201dc0210076034c0928585008100ee010860304e600ec0ea40a1874a14e2034c1dd01a609ca030c06100d500ee034806c805f00ec2c2802f0189021604280aa808b0f7402240938b0a0494139407b8b0a08bc092819704e501de02d866080c708c4042804e80970244027403b810a08c2017c03f009d00b6025806a804b00bc1738062803b109413d400787b2001c23580ac801311ac1384007805a0c2c2358009003a001c01283a7056e0b941eb86a300ee112403d838505960aa401d810f02d60b72012c02d061611ac01283870d46024c15b4025805a0c2c1c582b708d600b4172830b015d0026016846b06160024058830b02620e1c01286a3056d0026016830b059200b4185800908d60cac1c282b705ca0f5c03b844900f60b2c2e282a9007604840508270803b00b4235830b001a02dc00e80b1871602c200ec30b08d6007417282b706560f440f28412803b0c2c00e846b04020adc1eb827f00f6105c20881b3070e043c18782a4816f00b4235830b071a02c615b82e5015f0f5c0f28416805b00b423583d9015b017c31285170b92112202fc05f089100b601683d10656090c282813d040607cc06e851680f70c7c2d3402d8a5a11ac00e82b705c6021c016868b03ca0b3c0f6841703160c7c28285ad00f613aa043c0870891027e01f809e8157027c0ca823280e30c140728070814b021c052407d80fa1a12022c0450345029602f82b6809b0134035409f818213d204bc10b09e900fe01f84f48087010c27a4091823613d2044c11709e9011602284f4810f0cd427a4085815613d203fc0bb09e901f605684f480e3112c1a9406d88ba14ea035c45b0a7501a61a4853a80c30cc429d405b86a214ea02ac34f0a75014e1ab853a809b0fe429d404b87e214ea024c4670a7500f6232853a804f0dec0134035802a01f2018c3ad0aa900b615a80608057088410d402587a20992010c0150a49006e2c884f480330dc42b940178096163401e81450345005600b8015003213d427582630a0a162c28b4019802a0f4c2824015802e)) (q (ReplayFast.packedGroup 2 0x3429682db0142000c0088663001217e4256828d00320a6a006c021061200e4016828f063a0862005c0030092001401084eb01ea00d411d8517001a143c00585050d2a003a006c049000603d400284b50c6610ac0f885b90ae601cc317800d0079003e09e84a68013012416d80050002102400480cc801b) (q (ReplayFast.packedGroup 1 0x42878033050601e2000c0210016012400280010b7200f42828495080607741128149042602a2000c5b90092008400580070a72001400085330a0a) (ReplayFast.packedGroup 0 0x54001800b0042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 5 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h22 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u86 := (R (R (R Z4008 u22 22) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u60 := (R (R (R Z4137 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),(R Z2856 u103 103),(R u1 Z6 1)⟩,⟨Z523,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3328,Z523⟩,⟨Z777,(R (R Z2195 u44 44) u171 171),Z3984,Z777⟩,⟨Z1017,(R Z2615 u179 179),Z1017,Z1017⟩⟩,⟨⟨Z160,Z1426,(R u57 Z2925 57),Z160⟩,⟨Z592,Z1852,Z3604,Z592⟩,⟨Z801,Z2329,Z4064,Z801⟩,⟨(R (R u86 Z1127 86) u94 94),(R u60 Z2655 60),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨(R u86 Z289 86),Z1555,(R u57 Z3117 57),(R u86 Z289 86)⟩,⟨(R Z702 u94 94),(R u37 Z1911 37),Z3701,(R Z702 u94 94)⟩,⟨(R u50 (R u26 Z884 26) 50),Z2389,Z4148,(R u50 (R u26 Z884 26) 50)⟩,⟨Z1189,(R u37 Z2703 37),Z1189,Z1189⟩⟩,⟨⟨(R u71 Z368 71),Z1608,(R u126 Z3292 126),(R u71 Z368 71)⟩,⟨(R u71 Z742 71),(R Z2033 u39 39),Z3939,(R u71 Z742 71)⟩,⟨Z948,Z2462,Z948,Z948⟩,⟨(R u86 Z1221 86),Z2807,(R u86 Z1221 86),(R u86 Z1221 86)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1353,(R (R Z2880 u64 64) u184 184),(R u65 Z22 65)⟩,⟨Z538,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3382,Z538⟩,⟨Z785,Z2258,Z3995,Z785⟩,⟨Z1022,Z2639,Z1022,Z1022⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z1446 u90 90) u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z164 u3 3)⟩,⟨Z598,Z1867,Z3635,Z598⟩,⟨(R u1 Z821 1),(R u126 Z2358 126),Z4074,(R u1 Z821 1)⟩,⟨(R u7 Z1139 7),(R u60 (R u50 Z2661 50) 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1559,(R u126 (R (R Z3208 u94 94) u125 125) 126),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z710 7),(R u101 Z1934 101),Z3753,(R u7 Z710 7)⟩,⟨Z917,Z2411,Z4161,Z917⟩,⟨Z1201,Z2753,Z1201,Z1201⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u126 Z3304 126),(R (R Z436 u89 89) u105 105)⟩,⟨Z761,Z2051,Z3945,Z761⟩,⟨Z961,(R u57 (R u50 Z2490 50) 57),Z961,Z961⟩,⟨Z1225,Z2815,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1365 u28 28) u155 155),Z2906,(R u1 Z38 1)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3388,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z791,(R (R Z2275 u106 106) u124 124),Z4043,Z791⟩,⟨(R u86 Z1058 86),(R (R Z2644 u113 113) u123 123),(R u86 Z1058 86),(R u86 Z1058 86)⟩⟩,⟨⟨Z181,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R u60 (R u57 Z3003 57) 60),Z181⟩,⟨Z637,(R u37 Z1885 37),Z3661,Z637⟩,⟨(R u65 Z849 65),Z2370,Z4110,(R u65 Z849 65)⟩,⟨(R u71 Z1158 71),Z2666,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨Z334,Z1566,(R (R Z3232 u64 64) u191 191),Z334⟩,⟨(R u7 Z720 7),(R u101 Z1940 101),Z3816,(R u7 Z720 7)⟩,⟨Z924,Z2424,Z924,Z924⟩,⟨(R Z1206 u22 22),(R u126 Z2781 126),(R Z1206 u22 22),(R Z1206 u22 22)⟩⟩,⟨⟨Z493,(R (R Z1655 u94 94) u95 95),Z3317,Z493⟩,⟨Z768,(R Z2061 u103 103),Z3964,Z768⟩,⟨Z976,(R u50 Z2560 50),Z976,Z976⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2834,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1391 u89 89) u123 123),(R u57 Z2919 57),Z87⟩,⟨Z581,Z1825,Z3500,Z581⟩,⟨Z797,(R u101 Z2304 101),Z4057,Z797⟩,⟨(R u86 Z1108 86),(R u60 (R u50 Z2649 50) 60),(R u86 Z1108 86),(R u86 Z1108 86)⟩⟩,⟨⟨Z187,(R u26 Z1501 26),(R u57 Z3013 57),Z187⟩,⟨Z652,(R u37 Z1906 37),Z3668,Z652⟩,⟨(R u50 (R u26 Z873 26) 50),Z2382,(R (R Z4136 u42 42) u106 106),(R u50 (R u26 Z873 26) 50)⟩,⟨(R u71 Z1171 71),Z2683,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1572,(R (R Z3236 u64 64) u191 191),(R u7 Z342 7)⟩,⟨(R Z728 u143 143),Z2026,Z3825,(R Z728 u143 143)⟩,⟨(R Z940 u3 3),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1215,(R u126 (R u86 Z2794 86) 126),Z1215,Z1215⟩⟩,⟨⟨Z509,(R u50 Z1724 50),Z3322,Z509⟩,⟨Z773,Z2170,Z3975,Z773⟩,⟨Z1000,(R (R (R u50 Z2567 50) u58 58) u178 178),Z1000,Z1000⟩,⟨(R u57 Z1248 57),Z2841,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2859,(R u1 Z15 1)⟩,⟨Z525,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3351,Z525⟩,⟨Z778,(R (R Z2217 u105 105) u123 123),Z3987,Z778⟩,⟨Z1018,(R Z2616 u179 179),Z1018,Z1018⟩⟩,⟨⟨Z161,Z1428,(R u57 Z2926 57),Z161⟩,⟨Z593,Z1856,Z3610,Z593⟩,⟨Z802,Z2333,Z4067,Z802⟩,⟨(R (R u86 Z1128 86) u94 94),(R u60 Z2656 60),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨(R u86 Z290 86),Z1556,(R u57 Z3118 57),(R u86 Z290 86)⟩,⟨(R Z703 u94 94),(R u37 Z1913 37),Z3703,(R Z703 u94 94)⟩,⟨(R u86 Z891 86),Z2392,Z4149,(R u86 Z891 86)⟩,⟨Z1191,(R u101 Z2729 101),Z1191,Z1191⟩⟩,⟨⟨Z386,Z1609,(R u126 Z3293 126),Z386⟩,⟨(R u71 Z746 71),(R Z2034 u39 39),Z3940,(R u71 Z746 71)⟩,⟨Z950,Z2476,Z950,Z950⟩,⟨(R u86 Z1222 86),Z2808,(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1358,(R (R Z2881 u64 64) u184 184),(R u65 Z31 65)⟩,⟨(R Z541 u67 67),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3384,(R Z541 u67 67)⟩,⟨Z787,Z2267,Z3998,Z787⟩,⟨(R u86 Z1051 86),(R (R Z2641 u113 113) u123 123),(R u86 Z1051 86),(R u86 Z1051 86)⟩⟩,⟨⟨Z178,Z1447,(R u60 (R u57 Z3000 57) 60),Z178⟩,⟨Z628,Z1868,Z3644,Z628⟩,⟨(R u1 Z827 1),Z2359,Z4075,(R u1 Z827 1)⟩,⟨(R u7 Z1146 7),(R u60 (R u50 Z2662 50) 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1560,Z3211,(R u71 Z320 71)⟩,⟨(R u7 Z713 7),(R u101 Z1936 101),Z3756,(R u7 Z713 7)⟩,⟨Z919,Z2414,Z4164,Z919⟩,⟨Z1202,(R u50 Z2754 50),Z1202,Z1202⟩⟩,⟨⟨Z467,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u126 Z3305 126),Z467⟩,⟨Z762,Z2054,(R (R Z3951 u42 42) u106 106),Z762⟩,⟨(R Z964 u67 67),(R u57 (R u50 Z2493 50) 57),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1226,Z2817,Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1388 u89 89) u95 95),Z2907,(R u1 Z45 1)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3390,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z794,Z2276,Z4045,Z794⟩,⟨(R Z1075 u69 69),(R (R Z2646 u113 113) u123 123),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨Z184,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u57 Z3010 57),Z184⟩,⟨Z644,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3663,Z644⟩,⟨(R (R Z859 u89 89) u113 113),(R u126 Z2371 126),(R (R Z4132 u42 42) u106 106),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1161 71),(R u60 Z2667 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1568,(R (R Z3233 u64 64) u191 191),(R u7 Z339 7)⟩,⟨(R u7 Z722 7),Z1957,Z3820,(R u7 Z722 7)⟩,⟨Z926,(R Z2432 u103 103),Z926,Z926⟩,⟨(R u86 Z1209 86),(R u86 Z2783 86),(R u86 Z1209 86),(R u86 Z1209 86)⟩⟩,⟨⟨Z496,(R (R Z1656 u94 94) u95 95),Z3318,Z496⟩,⟨Z770,(R u57 Z2076 57),Z3965,Z770⟩,⟨(R (R Z992 u28 28) u148 148),(R (R (R u50 Z2562 50) u58 58) u178 178),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2836,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1392 u95 95) u123 123),(R u57 Z2922 57),Z155⟩,⟨Z582,(R (R Z1839 u44 44) u164 164),Z3501,Z582⟩,⟨Z798,(R u101 Z2311 101),Z4058,Z798⟩,⟨(R (R u86 Z1123 86) u94 94),(R u50 Z2651 50),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R Z188 u67 67),(R u26 Z1506 26),(R u57 Z3014 57),(R Z188 u67 67)⟩,⟨Z680,(R u37 Z1907 37),Z3670,Z680⟩,⟨(R u26 Z878 26),Z2383,(R (R Z4139 u42 42) u106 106),(R u26 Z878 26)⟩,⟨(R u71 Z1174 71),Z2692,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1574,(R (R (R Z3259 u95 95) u123 123) u125 125),(R u7 Z343 7)⟩,⟨(R u71 Z733 71),Z2028,Z3854,(R u71 Z733 71)⟩,⟨(R Z943 u3 3),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1217,(R u86 Z2795 86),Z1217,Z1217⟩⟩,⟨⟨Z512,(R u50 Z1728 50),Z3323,Z512⟩,⟨Z774,Z2185,Z3979,Z774⟩,⟨Z1011,Z2594,Z1011,Z1011⟩,⟨(R u57 Z1251 57),Z2843,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2862,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z529,Z1765,Z3352,Z529⟩,⟨Z779,(R (R Z2220 u105 105) u123 123),(R (R Z3990 u42 42) u106 106),Z779⟩,⟨Z1019,(R Z2618 u179 179),Z1019,Z1019⟩⟩,⟨⟨(R Z162 u3 3),Z1437,(R u57 Z2927 57),(R Z162 u3 3)⟩,⟨Z594,Z1865,Z3613,Z594⟩,⟨Z804,Z2344,(R (R Z4070 u42 42) u106 106),Z804⟩,⟨(R u7 Z1135 7),(R u60 (R u50 Z2658 50) 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u86 Z293 86),Z1557,(R u126 (R u122 Z3195 122) 126),(R u86 Z293 86)⟩,⟨(R Z704 u94 94),(R u101 Z1932 101),Z3746,(R Z704 u94 94)⟩,⟨(R u86 Z902 86),(R Z2408 u39 39),Z4152,(R u86 Z902 86)⟩,⟨Z1199,(R u101 Z2742 101),Z1199,Z1199⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u126 Z3294 126),(R u65 Z418 65)⟩,⟨(R u71 Z749 71),Z2049,Z3943,(R u71 Z749 71)⟩,⟨Z952,Z2485,Z952,Z952⟩,⟨(R u86 Z1223 86),Z2811,(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1363 u28 28) u155 155),(R (R Z2884 u64 64) u184 184),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z546,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3385,Z546⟩,⟨Z788,(R (R Z2270 u106 106) u124 124),Z4034,Z788⟩,⟨(R u86 Z1054 86),(R (R Z2642 u113 113) u123 123),(R u86 Z1054 86),(R u86 Z1054 86)⟩⟩,⟨⟨Z179,(R Z1470 u157 157),(R u60 (R u57 Z3001 57) 60),Z179⟩,⟨Z631,Z1869,Z3645,Z631⟩,⟨(R u65 Z840 65),(R u126 Z2365 126),(R (R Z4105 u42 42) u106 106),(R u65 Z840 65)⟩,⟨(R u7 Z1148 7),(R u60 Z2664 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1562,Z3226,(R u71 Z330 71)⟩,⟨(R u7 Z714 7),(R u101 Z1937 101),Z3810,(R u7 Z714 7)⟩,⟨Z921,Z2418,Z921,Z921⟩,⟨(R Z1203 u22 22),(R u50 Z2765 50),(R Z1203 u22 22),(R Z1203 u22 22)⟩⟩,⟨⟨Z477,(R (R Z1653 u94 94) u95 95),(R u126 Z3306 126),Z477⟩,⟨Z764,Z2056,Z3956,Z764⟩,⟨(R Z966 u67 67),(R u57 (R u50 Z2497 50) 57),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1227,(R Z2829 u39 39),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2909,(R u65 Z67 65)⟩,⟨Z576,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3424,Z576⟩,⟨Z795,(R u37 Z2278 37),Z4050,Z795⟩,⟨(R u86 Z1105 86),Z2647,(R u86 Z1105 86),(R u86 Z1105 86)⟩⟩,⟨⟨Z185,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z3011 57),Z185⟩,⟨(R Z647 u69 69),(R u101 Z1892 101),Z3665,(R Z647 u69 69)⟩,⟨Z864,(R u126 Z2375 126),(R (R Z4133 u42 42) u106 106),Z864⟩,⟨(R u71 Z1165 71),Z2679,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1569,(R (R Z3234 u64 64) u191 191),(R u7 Z340 7)⟩,⟨(R u7 Z723 7),Z2011,Z3821,(R u7 Z723 7)⟩,⟨Z935,Z2435,Z935,Z935⟩,⟨(R u86 Z1210 86),(R u126 (R u86 Z2788 86) 126),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨Z499,(R Z1657 u95 95),Z3319,Z499⟩,⟨Z771,(R u57 Z2080 57),(R (R Z3971 u42 42) u106 106),Z771⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R u50 Z2563 50) u58 58) u178 178),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2837,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨Z157,(R (R (R Z1393 u89 89) u95 95) u123 123),(R u57 Z2923 57),Z157⟩,⟨Z588,(R (R Z1843 u44 44) u164 164),Z3505,Z588⟩,⟨Z799,(R u101 Z2317 101),Z4060,Z799⟩,⟨(R (R u86 Z1124 86) u94 94),(R u60 Z2652 60),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨(R u86 Z285 86),(R u26 Z1512 26),(R u57 Z3015 57),(R u86 Z285 86)⟩,⟨(R Z699 u94 94),(R u37 Z1908 37),Z3689,(R Z699 u94 94)⟩,⟨(R u50 (R u26 Z879 26) 50),Z2385,Z4142,(R u50 (R u26 Z879 26) 50)⟩,⟨Z1182,(R (R Z2694 u114 114) u124 124),Z1182,Z1182⟩⟩,⟨⟨(R u7 Z344 7),Z1579,(R (R (R Z3260 u95 95) u123 123) u125 125),(R u7 Z344 7)⟩,⟨(R u71 Z736 71),Z2029,Z3866,(R u71 Z736 71)⟩,⟨Z945,(R (R (R Z2460 u44 44) u64 64) u176 176),Z945,Z945⟩,⟨(R u86 Z1219 86),(R u126 (R u86 Z2799 86) 126),(R u86 Z1219 86),(R u86 Z1219 86)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z1734 u33 33) u42 42),Z3324,(R Z519 u3 3)⟩,⟨Z775,(R (R Z2191 u44 44) u171 171),Z3982,Z775⟩,⟨Z1014,Z2606,Z1014,Z1014⟩,⟨(R u57 Z1253 57),Z2850,(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,Z2863,(R u65 Z21 65)⟩,⟨Z535,Z1773,Z3353,Z535⟩,⟨Z780,(R (R Z2222 u105 105) u123 123),Z3992,Z780⟩,⟨Z1021,(R Z2619 u179 179),Z1021,Z1021⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1444 u90 90) u124 124),(R u57 Z2928 57),(R Z163 u3 3)⟩,⟨Z597,Z1866,Z3632,Z597⟩,⟨(R u1 Z814 1),(R (R Z2354 u42 42) u62 62),Z4072,(R u1 Z814 1)⟩,⟨(R u7 Z1137 7),(R u50 Z2660 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1558,(R u126 (R u122 Z3201 122) 126),(R u7 Z304 7)⟩,⟨(R u7 Z707 7),(R u101 Z1933 101),Z3749,(R u7 Z707 7)⟩,⟨(R (R Z914 u90 90) u114 114),Z2409,Z4158,(R (R Z914 u90 90) u114 114)⟩,⟨Z1200,(R (R Z2748 u113 113) u125 125),Z1200,Z1200⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3299,(R u65 Z424 65)⟩,⟨Z758,Z2050,Z3944,Z758⟩,⟨Z958,Z2487,Z958,Z958⟩,⟨(R u86 Z1224 86),Z2813,(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1364 u28 28) u155 155),(R (R Z2885 u64 64) u184 184),Z35⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1799,Z3386,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z790,(R (R Z2272 u106 106) u124 124),(R (R Z4041 u42 42) u106 106),Z790⟩,⟨(R u86 Z1056 86),(R Z2643 u113 113),(R u86 Z1056 86),(R u86 Z1056 86)⟩⟩,⟨⟨Z180,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R u60 (R u57 Z3002 57) 60),Z180⟩,⟨Z635,(R u37 Z1876 37),Z3651,Z635⟩,⟨(R u65 Z843 65),(R u126 Z2369 126),Z4109,(R u65 Z843 65)⟩,⟨(R u7 Z1149 7),(R u60 Z2665 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1563,Z3231,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z716 7),(R u101 Z1939 101),Z3811,(R u7 Z716 7)⟩,⟨Z922,Z2420,Z922,Z922⟩,⟨(R Z1205 u22 22),(R (R Z2777 u22 22) u62 62),(R Z1205 u22 22),(R Z1205 u22 22)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z1654 u94 94) u95 95),(R Z3315 u124 124),(R (R Z490 u90 90) u106 106)⟩,⟨Z765,Z2057,Z3959,Z765⟩,⟨Z970,(R u57 Z2499 57),Z970,Z970⟩,⟨Z1228,Z2833,Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2911,(R u65 Z71 65)⟩,⟨Z579,Z1818,Z3469,Z579⟩,⟨Z796,(R u37 Z2281 37),(R (R Z4056 u42 42) u106 106),Z796⟩,⟨(R u86 Z1106 86),(R u50 Z2648 50),(R u86 Z1106 86),(R u86 Z1106 86)⟩⟩,⟨⟨Z186,(R (R (R Z1499 u89 89) u95 95) u125 125),(R u57 Z3012 57),Z186⟩,⟨(R Z651 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3666,(R Z651 u69 69)⟩,⟨(R u26 Z866 26),(R Z2377 u106 106),(R (R Z4135 u42 42) u106 106),(R u26 Z866 26)⟩,⟨(R u71 Z1167 71),Z2680,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1571,(R (R Z3235 u64 64) u191 191),(R u7 Z341 7)⟩,⟨(R u7 Z725 7),Z2025,Z3823,(R u7 Z725 7)⟩,⟨(R Z938 u3 3),Z2444,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1213,(R u126 Z2793 126),Z1213,Z1213⟩⟩,⟨⟨Z503,Z1712,Z3321,Z503⟩,⟨Z772,(R (R Z2086 u33 33) u42 42),Z3973,Z772⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R u50 Z2565 50) u58 58) u178 178),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2839,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨Z158,Z1425,(R u57 Z2924 57),Z158⟩,⟨Z591,(R (R Z1844 u44 44) u164 164),Z3545,Z591⟩,⟨Z800,(R (R Z2325 u105 105) u125 125),Z4061,Z800⟩,⟨(R (R u86 Z1126 86) u94 94),Z2654,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1524 u22 22) u62 62),(R u57 Z3116 57),(R u86 Z287 86)⟩,⟨(R Z701 u94 94),(R u37 Z1910 37),Z3691,(R Z701 u94 94)⟩,⟨(R u50 Z880 50),Z2388,Z4143,(R u50 Z880 50)⟩,⟨Z1187,Z2700,Z1187,Z1187⟩⟩,⟨⟨(R u71 Z362 71),Z1606,(R (R (R Z3263 u95 95) u123 123) u125 125),(R u71 Z362 71)⟩,⟨(R u71 Z740 71),Z2031,Z3868,(R u71 Z740 71)⟩,⟨Z947,(R (R (R Z2461 u44 44) u64 64) u176 176),Z947,Z947⟩,⟨(R u86 Z1220 86),Z2806,(R u86 Z1220 86),(R u86 Z1220 86)⟩⟩,⟨⟨Z522,Z1751,Z3327,Z522⟩,⟨Z776,(R (R Z2193 u44 44) u171 171),Z3983,Z776⟩,⟨Z1016,Z2613,Z1016,Z1016⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2855 u103 103),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292856 ok2292856)
