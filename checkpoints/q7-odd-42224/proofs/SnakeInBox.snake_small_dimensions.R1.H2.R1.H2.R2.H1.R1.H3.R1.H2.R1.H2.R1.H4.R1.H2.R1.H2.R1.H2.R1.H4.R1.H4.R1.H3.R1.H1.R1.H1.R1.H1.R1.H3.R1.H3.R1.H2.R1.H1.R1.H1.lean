import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s1724135 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 9224227824150620029098) (lf 15906480301) (lf 2064508)) (node (lf 2214780949) (lf 15436677319) (lf 3260675) (lf 2214780949)) (node (lf 55528894275619) (lf 6376104027) (lf 3547567) (lf 55528894275619)) (node (lf 1433647) (lf 13134568226422340206660) (lf 3441023) (lf 1433647))) (node (node (lf 2751537157) (lf 139101174472861) (lf 1007715) (lf 2751537157)) (node (lf 120409073885339) (lf 5436448837) (lf 3293455) (lf 120409073885339)) (node (lf 125905424130181) (lf 68725987057749) (lf 3211601) (lf 125905424130181)) (node (lf 35737416572945) (lf 13208364209366475784230) (lf 98967321215016) (lf 35737416572945))) (node (node (lf 1433745) (lf 516155) (lf 1126035161941164210) (lf 1433745)) (node (lf 12819095707) (lf 1513254010118275088) (lf 3359011) (lf 12819095707)) (node (lf 22542605918217) (lf 139103322218701) (lf 3514795) (lf 22542605918217)) (node (lf 3959840803) (lf 15638241449) (lf 125355869110316) (lf 3959840803))) (node (node (lf 5704425491) (lf 869299194305052832) (lf 2072701) (lf 5704425491)) (node (lf 106113677893777) (lf 12544182333624451366932) (lf 3506485) (lf 106113677893777)) (node (lf 58827831877675) (lf 123709890961617) (lf 3482023) (lf 58827831877675)) (node (lf 4228177943) (lf 1941613) (lf 116561118134336) (lf 4228177943)))) (node (node (node (lf 10872832132) (lf 106115557187757) (lf 1957999) (lf 138553901154406)) (node (lf 5972877321) (lf 44535120437257) (lf 3350935) (lf 5972877321)) (node (lf 29139809902597) (lf 8255135771) (lf 3375433) (lf 29139809902597)) (node (lf 7449468967) (lf 13134568226422339960868) (lf 94568469331996) (lf 7449468967))) (node (node (lf 4899282953) (lf 139100905906333) (lf 811059) (lf 4899282953)) (node (lf 10478164982626875818004) (lf 7315628109) (lf 3375385) (lf 10478164982626875818004)) (node (lf 8412526040113757855906) (lf 68725718556749) (lf 3424597) (lf 8412526040113757855906)) (node (lf 11879686313) (lf 57731273498697) (lf 116559507521576) (lf 11879686313))) (node (node (lf 3288473609) (lf 516127) (lf 1024123) (lf 3288473609)) (node (lf 4362346527) (lf 1728595) (lf 3408169) (lf 4362346527)) (node (lf 10920940892388331929636) (lf 139103053717661) (lf 3457381) (lf 10920940892388331929636)) (node (lf 12550824099) (lf 1908937) (lf 109963242962996) (lf 12550824099))) (node (node (lf 3556941829) (lf 55531042021381) (lf 208915598770268) (lf 3556941829)) (node (lf 2617548835) (lf 990910679573217476) (lf 3424567) (lf 2617548835)) (node (lf 129205167038635) (lf 1013431976446263456) (lf 3449251) (lf 129205167038635)) (node (lf 170428463366166) (lf 68726792429613) (lf 1638472) (lf 170428463366166)))) (node (node (node (lf 78582687194285503361908741) (lf 103916399665309) (lf 1648378493627318318) (lf 78582687194285503361908741)) (node (lf 1261056276323008520) (lf 8560262142083443769540) (lf 3514795) (lf 1261056276323008520)) (node (lf 55528894341157) (lf 9224371956933029675162) (lf 3490121) (lf 55528894341157)) (node (lf 12819226791) (lf 1062975421309026468) (lf 109961632350236) (lf 12819226791))) (node (node (lf 1155085) (lf 4362592315) (lf 2023651) (lf 1155085)) (node (lf 121506840682651) (lf 15906480325) (lf 3490073) (lf 121506840682651)) (node (lf 3154452519) (lf 105181121531399715726917660) (lf 3211615) (lf 3154452519)) (node (lf 1466419) (lf 1621353597059760200) (lf 126455112319016) (lf 1466419))) (node (node (lf 10805715081) (lf 1581121) (lf 1007675) (lf 10805715081)) (node (lf 4362346525) (lf 14698586323) (lf 3522857) (lf 4362346525)) (node (lf 11342766245) (lf 6510338079) (lf 3457383) (lf 11342766245)) (node (lf 169328347856932) (lf 1925227) (lf 125356405981236) (lf 169328347856932))) (node (node (lf 117108525670547) (lf 125908377215173) (lf 139104999932092) (lf 117108525670547)) (node (lf 11208532131) (lf 1777753) (lf 3359035) (lf 11208532131)) (node (lf 26941055131685) (lf 7181475939) (lf 3391869) (lf 26941055131685)) (node (lf 12886376616) (lf 16980484331) (lf 1736788) (lf 12886376616)))) (node (node (node (lf 13221666949) (lf 139100906021021) (lf 130857723297968) (lf 13221666949)) (node (lf 10404368998033204142098) (lf 1925325) (lf 3162383) (lf 10404368998033204142098)) (node (lf 99517413499043) (lf 68725718605909) (lf 3260747) (lf 99517413499043)) (node (lf 26941189365801) (lf 61029808365607) (lf 125354795368476) (lf 26941189365801))) (node (node (lf 95118293049477) (lf 4362592303) (lf 2056403) (lf 95118293049477)) (node (lf 6375596059) (lf 1712209) (lf 3277083) (lf 6375596059)) (node (lf 10847144907794660253730) (lf 121510733455517) (lf 3375457) (lf 10847144907794660253730)) (node (lf 3557187603) (lf 1908967) (lf 105564659515436) (lf 3557187603))) (node (node (lf 1812127763) (lf 1441187619047604256) (lf 16980599003) (lf 1812127763)) (node (lf 6509830161) (lf 51132995624981) (lf 3375413) (lf 6509830161)) (node (lf 11879653513) (lf 1843297) (lf 3260783) (lf 11879653513)) (node (lf 169328347742228) (lf 7449960547) (lf 116560715481146) (lf 169328347742228))) (node (node (lf 954862087519248530) (lf 1026937276964839556) (lf 3162371) (lf 954862087519248530)) (node (lf 24741763391523) (lf 15101272277) (lf 3408193) (lf 24741763391523)) (node (lf 8707709976289488486564) (lf 15772459235) (lf 3539325) (lf 8707709976289488486564)) (node (lf 11585104751532957909018) (lf 15906676941) (lf 138552693194836) (lf 11585104751532957909018))))) (node (node (node (node (lf 1204357) (lf 9224227824150620029082) (lf 139104127590573) (lf 125359358771296)) (node (lf 1543675913) (lf 1884359) (lf 3285391) (lf 1543675913)) (node (lf 29140078370853) (lf 6241869907) (lf 3178821) (lf 29140078370853)) (node (lf 3288719399) (lf 13134568226422340206628) (lf 3473791) (lf 3288719399))) (node (node (lf 4899020805) (lf 103915996946589) (lf 1007699) (lf 4899020805)) (node (lf 120409073868947) (lf 6241787981) (lf 3326223) (lf 120409073868947)) (node (lf 125906229502117) (lf 53332555767837) (lf 3195219) (lf 125906229502117)) (node (lf 11215841098488869093392) (lf 9076870068535266394310) (lf 102265856147496) (lf 11215841098488869093392))) (node (node (lf 1433759) (lf 4228341807) (lf 2023655) (lf 1433759)) (node (lf 14966841503) (lf 1513262256791060496) (lf 3178789) (lf 14966841503)) (node (lf 57727112241189) (lf 139103322218653) (lf 3539297) (lf 57727112241189)) (node (lf 12550840499) (lf 15638241481) (lf 138550008840236) (lf 12550840499))) (node (node (lf 46732801122323) (lf 1613893) (lf 1711436586065690716) (lf 46732801122323)) (node (lf 123708011454621) (lf 12544200349672429617172) (lf 3522869) (lf 123708011454621)) (node (lf 10994736874783114616866) (lf 123709622460577) (lf 3359091) (lf 10994736874783114616866)) (node (lf 170428463464486) (lf 68726792478821) (lf 1572928) (lf 170428463464486)))) (node (node (node (lf 4630585349) (lf 106115557187741) (lf 7449960551) (lf 4630585349)) (node (lf 1261056276323024916) (lf 99135754527523827993837576) (lf 3416479) (lf 1261056276323024916)) (node (lf 55528894308389) (lf 104576584825608357357961242) (lf 3408201) (lf 55528894308389)) (node (lf 16040468655) (lf 1062977070778040516) (lf 98966515908636) (lf 16040468655))) (node (node (lf 110512261111941) (lf 7084401006900703232156) (lf 679987) (lf 110512261111941)) (node (lf 10478164982626875768844) (lf 14027432133) (lf 3408153) (lf 10478164982626875768844)) (node (lf 8412526040113757855876) (lf 51132995575837) (lf 3490133) (lf 8412526040113757855876)) (node (lf 106114751766673) (lf 57731273498665) (lf 1376296) (lf 106114751766673))) (node (node (lf 5435957257) (lf 106115691405487) (lf 8389615707) (lf 5435957257)) (node (lf 6509830175) (lf 6107603027) (lf 3424553) (lf 6509830175)) (node (lf 10920940888539839889416) (lf 139103053652125) (lf 3506533) (lf 10920940888539839889416)) (node (lf 12550824083) (lf 1908905) (lf 116560312827956) (lf 12550824083))) (node (node (lf 5704425477) (lf 11953940561512800755716) (lf 139105067180221) (lf 5704425477)) (node (lf 2886000675) (lf 990910679573217428) (lf 3473719) (lf 2886000675)) (node (lf 1053937981860438178) (lf 1013430876934635680) (lf 3187075) (lf 1053937981860438178)) (node (lf 1581237) (lf 59930162339885) (lf 125357748158536) (lf 1581237)))) (node (node (node (lf 10000343173) (lf 139100906021045) (lf 16040943847) (lf 10000343173)) (node (lf 32437673631771) (lf 8560262138234951729288) (lf 3522821) (lf 32437673631771)) (node (lf 55528894275589) (lf 1810525) (lf 3539273) (lf 55528894275589)) (node (lf 16040452263) (lf 1062977070777794724) (lf 116558702215196) (lf 16040452263))) (node (node (lf 24740957921293) (lf 4362592303) (lf 2023635) (lf 24740957921293)) (node (lf 103914654638229) (lf 15906611405) (lf 3522841) (lf 103914654638229)) (node (lf 6912548903) (lf 139103322218715) (lf 3277151) (lf 6912548903)) (node (lf 434227) (lf 15638257893) (lf 138549740404776) (lf 434227))) (node (node (lf 11879456905) (lf 1441187619047604256) (lf 8255266875) (lf 11879456905)) (node (lf 6509830173) (lf 14295916691) (lf 3309867) (lf 6509830173)) (node (lf 11342766217) (lf 1576312652513886238) (lf 3211625) (lf 11342766217)) (node (lf 169328347856916) (lf 7449976939) (lf 138550545711156) (lf 169328347856916))) (node (node (lf 99516339626117) (lf 125908377247941) (lf 139104060407996) (lf 99516339626117)) (node (lf 11476967587) (lf 6510288981) (lf 3391803) (lf 11476967587)) (node (lf 11068532859376786292772) (lf 6778806307) (lf 3416479) (lf 11068532859376786292772)) (node (lf 1531963) (lf 15906726061) (lf 123159530176596) (lf 1531963)))) (node (node (node (lf 13221798021) (lf 139101174472885) (lf 130857723101360) (lf 13221798021)) (node (lf 10404369013426501148690) (lf 1925339) (lf 3211535) (lf 10404369013426501148690)) (node (lf 125906229436579) (lf 51133398294557) (lf 3293515) (lf 125906229436579)) (node (lf 35737416622121) (lf 61029808136231) (lf 126454307012636) (lf 35737416622121))) (node (node (lf 112711552966797) (lf 4362592287) (lf 2056371) (lf 112711552966797)) (node (lf 6375596055) (lf 53331750395977) (lf 3326235) (lf 6375596055)) (node (lf 95668787273890) (lf 139103053766813) (lf 3408225) (lf 95668787273890)) (node (lf 483379) (lf 15638257865) (lf 116559775957036) (lf 483379))) (node (node (lf 82814444134824463330082835) (lf 175926222913568) (lf 16980598971) (lf 82814444134824463330082835)) (node (lf 6510092321) (lf 46734814781461) (lf 3391797) (lf 6510092321)) (node (lf 32438747504683) (lf 53332690051153) (lf 3285391) (lf 32438747504683)) (node (lf 12685058213) (lf 7449960491) (lf 1523770) (lf 12685058213))) (node (node (lf 954862087519248516) (lf 21878079559) (lf 3195139) (lf 954862087519248516)) (node (lf 29139809902627) (lf 14564368585) (lf 3440961) (lf 29139809902627)) (node (lf 8707709976289488486540) (lf 15772475619) (lf 3359103) (lf 8707709976289488486540)) (node (lf 94905178124557991190806554) (lf 15906676909) (lf 1835104) (lf 94905178124557991190806554))))) (node (node (node (node (lf 1335429) (lf 9224227824150619963546) (lf 139104127393965) (lf 126458870415456)) (node (lf 2214780937) (lf 1646665) (lf 3293443) (lf 2214780937)) (node (lf 24741763391493) (lf 6376087635) (lf 3227975) (lf 24741763391493)) (node (lf 7449485359) (lf 13134550210374361710628) (lf 3539327) (lf 7449485359))) (node (node (lf 2751602697) (lf 139100905971885) (lf 1007667) (lf 2751602697)) (node (lf 1286173) (lf 7315529805) (lf 3457297) (lf 1286173)) (node (lf 125905692565637) (lf 68725987057741) (lf 3277139) (lf 125905692565637)) (node (lf 106114751783085) (lf 9076843046387410583718) (lf 105564391079976) (lf 106114751783085))) (node (node (lf 11678236816) (lf 4228341791) (lf 16510681304) (lf 11678236816)) (node (lf 1318945) (lf 15101206729) (lf 3326247) (lf 1318945)) (node (lf 26940786647049) (lf 139103053717709) (lf 3391845) (lf 26940786647049)) (node (lf 12148170915) (lf 15638241449) (lf 102266661453876) (lf 12148170915))) (node (node (lf 3557007381) (lf 55531042054213) (lf 208915598884972) (lf 3557007381)) (node (lf 864779649745649808) (lf 119311307530437) (lf 3359031) (lf 864779649745649808)) (node (lf 102816082665643) (lf 1013431976714764496) (lf 3539315) (lf 102816082665643)) (node (lf 170428463464470) (lf 59930565189677) (lf 123158187999296) (lf 170428463464470)))) (node (node (node (lf 2483200005) (lf 139101174472891) (lf 7449960495) (lf 2483200005)) (node (lf 1261056275651919880) (lf 99135754527527676485877768) (lf 3449251) (lf 1261056275651919880)) (node (lf 55528088969221) (lf 14967087323) (lf 3424585) (lf 55528088969221)) (node (lf 12819226795) (lf 1062977070778040484) (lf 102265050841116) (lf 12819226795))) (node (node (lf 110512261177481) (lf 9298023808194401697948) (lf 1666398938913718322) (lf 110512261177481)) (node (lf 88521223397525) (lf 14832771277) (lf 3424537) (lf 88521223397525)) (node (lf 1368103) (lf 68725718556701) (lf 3359067) (lf 1368103)) (node (lf 12953460909) (lf 57731273269289) (lf 123156577386536) (lf 12953460909))) (node (node (lf 5436219409) (lf 106115691405471) (lf 8389615675) (lf 5436219409)) (node (lf 53330676293663) (lf 5704933395) (lf 3457321) (lf 53330676293663)) (node (lf 10920940892388331929608) (lf 8265136760400524181660) (lf 3539301) (lf 10920940892388331929608)) (node (lf 1482805) (lf 15638012073) (lf 1474612) (lf 1482805))) (node (node (lf 5704687637) (lf 117111747322053) (lf 139105000063196) (lf 5704687637)) (node (lf 6644129827) (lf 972894631594852500) (lf 3506487) (lf 6644129827)) (node (lf 1053944579064422562) (lf 1859683) (lf 3219847) (lf 1053944579064422562)) (node (lf 1482921) (lf 13429720636300764741676) (lf 126457259802696) (lf 1482921)))) (node (node (node (lf 11074084997) (lf 103916399599773) (lf 131407344877742) (lf 11074084997)) (node (lf 32437539397651) (lf 8560262142083443769480) (lf 3547567) (lf 32437539397651)) (node (lf 88255274378863047984037892) (lf 53332555817045) (lf 3195211) (lf 88255274378863047984037892)) (node (lf 16040583343) (lf 1892455) (lf 1277980) (lf 16040583343))) (node (node (lf 24740957888517) (lf 4362592287) (lf 2023603) (lf 24740957888517)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 3195163) (lf 8117414157133615939724)) (node (lf 6912532515) (lf 123709890977949) (lf 3318163) (lf 6912532515)) (node (lf 3959857203) (lf 15638257893) (lf 98967589650476) (lf 3959857203))) (node (node (lf 14026940553) (lf 175926223028272) (lf 8255135803) (lf 14026940553)) (node (lf 53330676293661) (lf 1744981) (lf 3391789) (lf 53330676293661)) (node (lf 11879653541) (lf 15034212510) (lf 3309933) (lf 11879653541)) (node (lf 1387137825643986964) (lf 7315742819) (lf 105565599039546) (lf 1387137825643986964))) (node (node (lf 117110136348821) (lf 954875284611965060) (lf 210014909087806) (lf 117110136348821)) (node (lf 8338730055520019054755) (lf 5973385289) (lf 3350935) (lf 8338730055520019054755)) (node (lf 130303739076749) (lf 6913024035) (lf 3441021) (lf 130303739076749)) (node (lf 11584834533905444192282) (lf 139104127639725) (lf 125358553464916) (lf 11584834533905444192282)))) (node (node (node (lf 7231862348606289805445) (lf 106115557073053) (lf 130857454665904) (lf 7231862348606289805445)) (node (lf 102815008792731) (lf 15705260236) (lf 3244303) (lf 102815008792731)) (node (lf 125905692598437) (lf 68725718605853) (lf 3342667) (lf 125905692598437)) (node (lf 35737416605737) (lf 13208364209916567371814) (lf 138548935098396) (lf 35737416605737))) (node (node (lf 918820095555379332) (lf 4228341807) (lf 1859795) (lf 918820095555379332)) (node (lf 86441664369572614550798358) (lf 53331750395921) (lf 3490077) (lf 86441664369572614550798358)) (node (lf 1384489) (lf 139103322218709) (lf 3440993) (lf 1384489)) (node (lf 417827) (lf 1908965) (lf 1409068) (lf 417827))) (node (node (lf 1220629) (lf 12953559217) (lf 16846250171) (lf 1220629)) (node (lf 53330676293649) (lf 12544200349672429731908) (lf 3424565) (lf 53330676293649)) (node (lf 58827026571307) (lf 12986944728738600517664) (lf 3309935) (lf 58827026571307)) (node (lf 846776247694688404) (lf 16040960235) (lf 138550948364346) (lf 846776247694688404))) (node (node (lf 188435) (lf 21878325319) (lf 3227907) (lf 188435)) (node (lf 55528088969251) (lf 15101272265) (lf 3506497) (lf 55528088969251)) (node (lf 8707709974640019669132) (lf 15772442787) (lf 3383707) (lf 8707709974640019669132)) (node (lf 105015911211163) (lf 16980484301) (lf 1867876) (lf 105015911211163))))) (node (node (node (node (lf 1335443) (lf 9224218816401005428890) (lf 9298226494919463764140) (lf 126459138850916)) (node (lf 5972959255) (lf 40136939708425) (lf 3326211) (lf 5972959255)) (node (lf 55528357437477) (lf 6376087579) (lf 3342663) (lf 55528357437477)) (node (lf 7449468971) (lf 13134568224772871192612) (lf 92369446043676) (lf 7449468971))) (node (node (lf 4899086345) (lf 139100905971869) (lf 811091) (lf 4899086345)) (node (lf 51129237069845) (lf 6241755205) (lf 3358995) (lf 51129237069845)) (node (lf 125906229436549) (lf 68725987057693) (lf 3391829) (lf 125906229436549)) (node (lf 11879702701) (lf 1908841) (lf 109962437656616) (lf 11879702701))) (node (node (lf 2214731785) (lf 516143) (lf 2056315) (lf 2214731785)) (node (lf 2214846493) (lf 14027399313) (lf 3375401) (lf 2214846493)) (node (lf 10920688686960707141640) (lf 121510330736797) (lf 3424613) (lf 10920688686960707141640)) (node (lf 12148170899) (lf 128108474212521) (lf 105565196386356) (lf 12148170899))) (node (node (lf 5704491029) (lf 46734143692805) (lf 208915598884956) (lf 5704491029)) (node (lf 1335331) (lf 121510599237829) (lf 3408183) (lf 1335331)) (node (lf 102815948431523) (lf 1013431976714764448) (lf 3252619) (lf 102815948431523)) (node (lf 170427658059798) (lf 68726792429645) (lf 138551351017536) (lf 170427658059798)))) (node (node (node (lf 4630814725) (lf 103916399665325) (lf 7449927727) (lf 4630814725)) (node (lf 1261056276323024904) (lf 99135754527527676485861384) (lf 3482023) (lf 1261056276323024904)) (node (lf 29140078338053) (lf 14967070931) (lf 3457353) (lf 29140078338053)) (node (lf 16040452267) (lf 1044961022799544484) (lf 105563585773596) (lf 16040452267))) (node (node (lf 92368641532036) (lf 4362592315) (lf 2056439) (lf 92368641532036)) (node (lf 88521223397517) (lf 14832738501) (lf 3473689) (lf 88521223397517)) (node (lf 2751782947) (lf 105180088500219139439820828) (lf 3277149) (lf 2751782947)) (node (lf 11879686289) (lf 57731139051561) (lf 125355600674856) (lf 11879686289))) (node (node (lf 82209907429036952849055752) (lf 105565935485086) (lf 1007723) (lf 82209907429036952849055752)) (node (lf 2214830097) (lf 1522266157712302098) (lf 3506473) (lf 2214830097)) (node (lf 10920940892388331913224) (lf 6510338139) (lf 3359079) (lf 10920940892388331913224)) (node (lf 1387137825643986964) (lf 15638012073) (lf 123157382692916) (lf 1387137825643986964))) (node (node (lf 99516339626131) (lf 125907840344261) (lf 139105000063164) (lf 99516339626131)) (node (lf 87650737709102135901454371) (lf 990909030104334484) (lf 3522871) (lf 87650737709102135901454371)) (node (lf 1417261) (lf 6913040483) (lf 3375485) (lf 1417261)) (node (lf 1581225) (lf 13429788191944845393964) (lf 138551887888456) (lf 1581225)))) (node (node (node (lf 13221568645) (lf 139100906021037) (lf 130857723298000) (lf 13221568645)) (node (lf 50031738724379) (lf 181426532859980) (lf 3383707) (lf 50031738724379)) (node (lf 95119098552483) (lf 68725987057755) (lf 3244363) (lf 95119098552483)) (node (lf 1450033) (lf 61029942616103) (lf 123155772080156) (lf 1450033))) (node (node (lf 95118293082253) (lf 532543) (lf 2056419) (lf 95118293082253)) (node (lf 2080595991) (lf 15906480269) (lf 3244315) (lf 2080595991)) (node (lf 6912598055) (lf 139103053766869) (lf 3342687) (lf 6912598055)) (node (lf 3557187619) (lf 128108608659625) (lf 102266124582956) (lf 3557187619))) (node (node (lf 1543675923) (lf 175926223028256) (lf 16980599019) (lf 1543675923)) (node (lf 4362346513) (lf 51132995625029) (lf 3309873) (lf 4362346513)) (node (lf 11342749833) (lf 14967062686) (lf 3211631) (lf 11342749833)) (node (lf 1387137825643986964) (lf 7315742763) (lf 109963645616186) (lf 1387137825643986964))) (node (node (lf 117110136283269) (lf 1026932878649892996) (lf 210014908956734) (lf 117110136283269)) (node (lf 1351717) (lf 6510288969) (lf 3375425) (lf 1351717)) (node (lf 6936768500368374268044) (lf 15504023779) (lf 3473789) (lf 6936768500368374268044)) (node (lf 11585104751532957909034) (lf 16980484325) (lf 126458065109076) (lf 11585104751532957909034)))) (node (node (node (lf 1122313) (lf 139101174472877) (lf 129757943038128) (lf 1122313)) (node (lf 102814874558611) (lf 1679437) (lf 3260687) (lf 102814874558611)) (node (lf 125906229469349) (lf 53332555767885) (lf 3178833) (lf 125906229469349)) (node (lf 26941055115281) (lf 13208337187768711561254) (lf 94569274638376) (lf 26941055115281))) (node (node (lf 148437157003280) (lf 4228341791) (lf 1728691) (lf 148437157003280)) (node (lf 14966595743) (lf 53331750363153) (lf 3522847) (lf 14966595743)) (node (lf 26940786663461) (lf 123709890928797) (lf 3490145) (lf 26940786663461)) (node (lf 417811) (lf 15638241481) (lf 123156845821996) (lf 417811))) (node (node (lf 3556941843) (lf 12953559201) (lf 16846119099) (lf 3556941843)) (node (lf 106113677910173) (lf 12544200349672429731860) (lf 3473717) (lf 106113677910173)) (node (lf 32438613270563) (lf 12986944727638820388896) (lf 3342703) (lf 32438613270563)) (node (lf 3422871575) (lf 9224444023324234498218) (lf 109964048269376) (lf 3422871575))) (node (node (lf 253975) (lf 1638599) (lf 3252619) (lf 253975)) (node (lf 29140078338083) (lf 1794139) (lf 3522881) (lf 29140078338083)) (node (lf 8707709976289488437388) (lf 1876069) (lf 3408255) (lf 8707709976289488437388)) (node (lf 7010609527555859234970) (lf 16980484269) (lf 1884262) (lf 7010609527555859234970))))))
set_option maxRecDepth 524288 in
private def p1724135 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19c068819d04b613ec256808b0122009401084f90c32135427b862302ba06f4296415d80fa067403382850d6e11fc23c81310a06078c21582df05c20cac18d826b0a2e041c0ae83e502e514d631185348613110c2ff41f583ea16242c68587033a06ec117825509ee188c34985250b350ac61da8377071e0e34158827483eb15042cf85a30b4e06ec117863d00ce034427b84f909f613c430c84ad01160244011802702b6057c341415b80fa019c0dd84870d6e056c0fa81f70612108c22982df065614722a0c06701a2150411785b70bae0674014825b0d2a02422a0c25709ee13ec31184ad011602440108029004a175c29ac51b03761adc296c12f03c5149622183b90889148e083814e8a3706ec09881e28a23059c36b829c8a1f06cc28281d30987183c273431188be0c42101c1cb039200220dbc1b7037211fa0d2c45f0986080a04ec209034a06ac04e42cf869e147424182cf090e0dcc0d7409d8cbe011404e81fe8a1b0724103443f887e0bba282c1b303c914060d981e28987028c004411588f211fc261851707ce04521f9c17b07e60a7227ac1bb0c49121e27a8486898b13d426244bb89ea12ea14bc535052d00fe29a803e800314d400044818ab61202279c55b0ab113462b38504893315b424c44bd8ada12f223dc56d08f5124e2b58492817b140405e40118a020042260c50109a112fe2b4850c894f15cc27944a58a821442027c561009d12862b08550893b1584287430b8afa0c2a077c57d01dd016e2be805a885b1594216430b8a5a0c2a167c525059d126629182ce852f146c14b40ef898203ba05ec4bf0179016e253805a809f1294027403f894200fa249c499007d121624e803e8023124c0084001890a0002240c4810001121e24380008cfb06ec33e4205840a00fa325c1b9036e042423f456386a60a5c325853088f711ec00044f18afa13c20d7c57d0ac5069e0d781a700891b5e22e82008aaf026423ec00108fa12da28ac297082214542b685568cbb19740e946d585660ad40bd467f8c5a076220dc67f08cd0ab615682b308350e4e1fd83928c2315f4308449f8892119a102c55b093d07fe102843b03fd1b4e08585c08da306cc34944cd83aa13340a446cf884e0b6c1c244dd88921372344c41d083e0acc1ee829c8b5f044408185ae89bb137434484668d9b0ddc1bc84148d97112423b44798ad611e400046c983a61b1e31d82de8a3b147414b46c585e601b431f46c38386083c0ee463f812218fc0e946c18366079a35fc2ed087e077235ec53d06bd1aee21182de8d7306cc0e846b780fe01f430f466d821619b235ac1d50cbb10ac16f44cd8cba133233fc67f05bd1a7e0d581a5008912ce17b869e895b15a42564495892a12ca24dc49b007d1ace31f80908d6313ec27486928d5f0eec222448f891e1332356c621029d132e2b484ca8d570ecc1c646a9837608bc09986930c9e0532310c6210995145e28b82968c7b034412b45278c7a149a353c2f301b6022a352c385084e0b8234fc0d30d3d1a8e1e184448d430bd434fc02901211a7610f84728d3701b41704699820a053a28cc52f09070a5c2418518896315042584617886e0de430b846c8d2f094c34ac62109591a4e09981e288430e0c21084648a7f04cc1d6814a88271a1c23782af0ce504ae06d853f08c904a6094800502550dee209837b07451a4611b82548d1f188c2b7468d836a0742345c44908c91a262b485748d0f11cc238867187e20ff433840478092011c12c468580da0bd40e9842b05c11a0e22881f68d03109423b467f8aea14a62b485288cfb09040f2467b884a119a25ec515052d124624884bc8cf3059c103465f8496197a33bc21908e119d61e484448ce7115c338c459053919be31d82e08cdb06cc0ea4549870a152424784df03b119ae1bb838a86cb0fdc1c640e587c20c4c23640bf86ca0dac05f80e48cd30ac4157846c8ccf096c0e7c4f90366073a332c44907d21192331c44d08cd19862218282856f10c41c6417984e20e3a01ec17702f20adc01e465f849a011232ec48f09bd15162b985448cb70ffc23744b58ada12d226ac57309a9196630784f88caf0b1414a45478ad2151a10dc4710bc6086c2e64399873211d21cbc39708e9195622183b50889189611786248ca7122c29c465183ce193e31184c689cb13942be84a88c9b00fc14b849b0c9715b428a4497892e1392172c43d05ca0e3a24bc49709ee095a324c33f05d5191e1de84448af70be42bd4645869211c22bdc33d05d514fe313825a89df150429f44db892a13ba245c57d0af5073e24584db039d190e2c084e98ad213a2320c0db04b1138e24a84e28c7f136c31ec573095518ee29584e08ac7158c216463980ea077231bc03702fd128e2838489807e1224251463582060742319c11103a118c61fd8123071918be08581d08c5b12342ba452b892214aa0b6c1b503a503ce0bf817b01e605b2314c0db0c5118ae31382568c53095c233862789f215c62b985708a9f15f42a74625833a04cc12981e309ee188e2be84e48c4315a427d461f800200fc23d856d093511fe000847d88fe11f230ec5610a91186e0d981d289ff125427f46198ae6149a30bc33306820a7230ac33d08d9123624684dc8c271134232461189ca0792307c57309b51836099839d0852078a305c27105d1) (ReplayFast.packedGroup 6 0x1402355c44b08cd1a9e233846505520c5c28b46a583c604fc0e846a1846e140212dc1a101ba096a34ec6b303b11a6602e831305d51a560ec81d10ceb01a40db442385f619d2019c0330121099e03682670af215d427185290cb9099e036867b08ce099c21186c683ab09940ea468589161b2a338c2570d2a023a337c3e30d15192e0e9864b03b1199e193849e8bdf0f242f7463d8d1608dc315452786de149a314c6290acd18be317838a83170ef41c582ab083e105c0c584148c6f0194259462f803609d2314c65903a518960d9862e80f7110c17d86ae80f301e4001807a8a1f01b428741d580da0752304c3850a9a181e27186b88987042c09981b303c6130c0e845f9835e13620edc1db03e117de1e1838a8bdf0bf4222441387ee11bc20984370715179e27d82528bcb0d0423945df86ee0e922eec6ad04b50d961e083648bb308d406682568baf18ec0e94281888a0ee41e482808bab06cc11b81e48a97183c30c868483ab042c2a58429084e19bc0ea45d384f6134428b454b8216152a2e2c01904ed16de0de81bf08f51696138838f087a0bb229ec4ad0a79168e31a810309be123c29f459b835a15de10e82608a4f142c1f4861d0aee1192285c3e90a15064e22183a5074604ee0c9813a811b149c046436b858a0bf41b5459783f201642c7c1f703f20f5c04c84bb0a39163603380d10d4115ce16583190ae6119a037c22300de0772063c3d9035d024e04980c7015115f619086288ae715d429482dc8257067409541ab835618da2b6c2cd05c115ae0c2851483eb0f6c0fa423f837601fc11f4555833608e412a451983761a4a1f6c3ed052f0a5c2aa440d881a11d2197c1a101ae096a0fdc519065d052605b81f880e701bc039800881db06bc07681fa81f303e423f80210d3103e607c812f029115a60f180cf03c9114e06b848485bf108c229845505be147211fc23f03c9159e06d82568a5f0fdc236419f833e053a281c249048e126a241c0d504ad0dce18a835c85470dd41cf42a185460a841714331844a089c2c442df85be0a9c170431b890614bc198430b8d26058a04bc2cb012e0c6c18582cb06020b7a135c06d02d90916249849b0a0611ec16682df05c20a9c1354031838200c2055c45106a20912018c0fd06e61b3c0d74011802216aa00ec0ab05c600c4131801c8acb09440f845618cfa1394353455d85960c5416f4245848a11da2adc23103c11566118863c8a970e142a6854b09c614ac0ea842b0d3511e617a84788aa305b430784f90a8308c412b453582061b4a299c65904ad14b625084de8a37040c333423b847208ec242450b820e0e0a27ac0db01a2165a279c3770d551356131838489a70c5418f851c896f0afc15d80d88023004430044a382660eac1b7839e88f30ebc13286a4802300442ed41f5813207ea06cc34f06a21932044c02501b20242008c011011209040fa43e582be0dd4077432b8042052a02dc2cd00fa016a0fac32b0be211440dd804f04ce1364270862309e2122c258847708ea16f428081310cfa01fc03e81bb0d26114434181f902c2104427983070a6612e41a9809905e6034c0fa43bb859a0b7a027c21f0d3a013c23843a78c8611d2008c01104a20cae0e681f084cf01b40e94011802218020b1c45108ea07ec0c383db02bb00fc2ae8410802300440ae822902b500061ed800109a6058a0aec15d002108f622186ae802300441288687044e07c2117c67108e5086e1fe829c83c3067412a4199848206ec0f0867c82bb05740cc8601043608bc0b9858a845f08bc0dd80d10c7a13dc27d8623095a0bc40fa41998b9605cc2fc415d82ba06642ee821b82e617120ccc1990b1605cc2ce4199845e06ec03380d10c7a13dc27d8623095a1a4c350819883eb019c048808b004200940f0c0cf03c506661848251088a07c40b98609077617ba0b9c22502b505762ec8593037608bc31e84f70c461a4c29285f682b711c4239804f88ae1164202829c802316ac2de80110be2013c04440cf8262033a082c23d0a3502262f181eb0b99013e1788595033a019c068825b09ee13ec25680910116176c1178104806b12dc04c40118be20224027815b00220bd401a81730cea07d20adc5a103d61692027c5b503d616e2008c04f0021041601280210a69033e09786b6809f00d40b986748023013c008858b03d6163a027c5d503d61712008c011006b179c0f585d2806712b435e401180ce05cc22281f5005200cc06980c7019e013c1b58011011a12a4311867c80230ae41d380350482004201ac029098e14240f0828f04ce1adc09881990299004601481bb00ce188c278851b0d26057414685130a16130430c81e102b600d41338105002100ce0b981f5005211141d38067012212a425584af095a188c2788619091e14f4019804f06460d7c17182bf04ce078433e86b7047a056a0f0c12f01f2052a019c06700520244257849d0952188c1d3836b05720a3c133867d0052123c03f8033047a07840a6814b033e03e435b40338376146c3498032809f173c0f585e480671274146815d033e00cc02741f58bbe07ac2e44173885e086a0aec4a304f902262f8815d0b2a16ac2de85db033a034412d84fb099613dc31182f509ea05cc33e8309011211141d383bb0786053c083860682e714942f6415d83ea16542d585bd046e)) (q (ReplayFast.packedGroup 6 0x7a20efc0db06a2033403f86530a721094308414f83da116c06d85ab03da01ac0cd849b04ae13dc311840c8097116c06d82f304b213dc27c84fb09fa13fc311848b0c32151425684cb09de0dcc066835f05420afc15e804b0122023c0f681e9028f0184035814f028e04cc09781df046611fc2a985170762113c1b88475085a0f4c16d838685430bcc1af8373051201ac0f685ab01070b04041849a85130bcc04882e305420a22249c49b081b0b040f4c65b0b3d020e0988147010607a2160c5b70ad10a2614482c10a42147c25e8493089e10321f6c19d07f106de2e6816782ce178a087c23701ff11242b3850109ee13e41a7848b0c1e15c423a868b093e0f4c154851d0a2e1a541f680ff021e06dc24343ed8cea145c1f68101022619de08a81b7836e017c31446758216040c1f6434b865a0d2a335c0210121059e0b385f0859b0b2c166809882cf059c2fd463388b618ca32ec06d0c35059e11b81668baf0c4c238416780da059a2b6c65909f1144630785108733116c33b42ed846e159a153c2a705520e2208dc2710d7e046c176406380c6175c2b641af836608dc311848b035e0e643504397846e188c24583970d4118ce10c833a831b063431940cd86a2033226bc1b300c6135a06ec0dd04b201341af456d80c615b232cc60f0d7114562aa8514854b104428a855f057a122206ac0d5064e0d2a14bc2a5052d0eee03183ba8c771144101864308ed18ae31585e70b6904ee09d86868c73196c2e0462b844e08a42da462784fe0012158c2b108e1135e16686c8834704cc101403f807e135c0d140c18182095a1f7c04b06bd0a5e14b83ee85bb029c16e460b877a104a1a5c62b093d001622183b5000904ee1a5867281e30e941d180f102750cee238852d056311bc19d83f1053900161bb8193074a001407882b08807100c21e444b8c46122c22543c784e20f1c14945f9879a17e22f9c1b50be5149e30084490c0216ac2ff85fd0a4e16f2303c2170b6917e616382948a170dbc1d5850a877f09c41df829086e70d3c1b944e389c6150206cc4750472102c06c45f38bf21a322f6c2290bcf196c1ff845708b21716239834b053910f622d843c8b63183c30c865c8b2f115c14e451b88ea143622486008477121411d819b04b10336066835c89c71964346431185a20c4226ec19d0a351176081868d0cb2156a0ecc63b03b105260a48596887b085c237427384e60a72050c0a103a110861f8821a87e717cc1a1859287bf0cf41ef43e587ca169c1d485b087cb0ebc1d585ec85d710f41f0838c849709c41f2824a80330ba400c82ea87bf0ba417586690b890b4e26e81d083ab17a42f881d50bf905fe106846e824f065c0bf411b8236049c1698008802f005c017437d82060762091c1230d850a6e09981e8840706ec101414b8216052a127c0290a7d081e0ce817d8d22189c3454175868611c20b3c1b30c51045e17e827e8183196430d40a189be123430e8575084100ee01d8167000a028410a80c107e6117414e8401022e05f208cc06d06420bcc23185790aea138c29486b4822f059c04e8117023207c201dc0050142085401d81750535069e3038578818307240b382150402081c0608175000a02840c8c1a707e505d60b38005014208540e4803b006e0a7432f837d0a1a1174060824f032206540ba83de87e705ec20083f28b47046431c44e58aaa13922b9c2550cb21892296c46f056611c2101c24103c5028610a80a108be080c33c424b85f6182a0ffc24b03fd0636246818c8a4718642b8866a8a23186435a450d88ba1432280c5670d0a13da272c4490cde1a2c23383e7062e1932260c60f0ae207640e886750d31125e08480fb08fd115626585e688971a0434943f9875e148a0f3c08f09ca07a20dec1330052079c0de43f587560dbc099866d0a5a0e7a0dec1330052136c260869303d214fc0a681bd021a06840cd86b68623028418843e5887a0e2a0c5c3f903150a06330828080b7018402d43b38366168a04bc455012d0e0e09e8010853707242884051879201420e5c44b0ae5071e0e083e480b706fc02d400388be000a037c1c700dd06ae10e81aa834b0fdc1d9417988620f0c0bc416b87ea11ba051c4970a01001e1b783a90705000e05181cb000e000c14d81a502d6081a2e9c34f0ba5177e01d80f2876f0edc2ef46b384420d2c23942bf857e03741af46998cde1a9a207c41f0d32107211cc239081e11d2357c3e307ce14720c6c5750cc905ae0c6816a8d57140c24d835108ed1a661ee841480d3036c34c402380d2008c0484279802e09e20eac2f5075e075234cc02905ee02420c8c18d032203d2335c6bb08c518e611186388a930b842138380863b0c74355453385d60ba402e82630a910e760c2818307390ece1d9866a808b038406f8044810b020c042853303a5187e19082f304cd0da6098812f0c3d0c360e9869908cd04960d683fb07160e3420f8125055609d2028c2fd058a0a4414a8017005e0144029836b06d20c3434446ad8ae21a2a329c4770ca60d7211ac0750c9108ce030806b08f5079e11a823309b613040a5814d021a03f40d086b7093616dc0f34635826608dc22481b30a021a9427385790b0a183c232846708ea1b2c31286350552102c18083ec8d4b06cc27f84e309b61a9412a43a7874a0e8c0968409074e) (ReplayFast.packedGroup 6 0x11bc238852d07e20ccc14e40bb8c4a136431186a1026208dc2b9847708ea068405d815c819b0d0c1cc405d80ba1802040c299031500fe06b803e80bb16ac02e83b90886002c2f7844505e20202063c3e707c615aa047c4870d5d020616a86270bfa02041d785e8810308dc2f4839504ca072c014844901020f9c1f1851709a209f414585090a26122c27f851508e9014617e828100a1021e12b8087018a0cd41b54087858a0f2412a8257032e0314344836a80e7165403985bc80bb01742ff40838192114a040c2370892119431e817d0ade15d406480d70336188c24585470912126c16084750abe09a4086841107b20e1a035c1f701d604e2030c0290299017609982370892002c1ac805d0aaa095c19780c90912141c29b806100d615bc3458467065219341e983d508ea16142c184db094218341d083ad04f501ae1a9844a80c30c6416584670ade188c14d80870102106a02ec44909ee13e4311848b089615c414d847508ce01fc20583290632158a026c0d10695012e1c085490852109c16e81f880930f041fb86170715011e1e68656806b0fdc30b8364806713dc31184f1029219f2005c5fb04a20b540b3800b0b99003e03e8556801708dc07981ed001616cc0078033044e176c0258586801f002c0f6800f0bb6012c07985b30b0e04ec06e400f846e07b400580f30b66116c04780dc80170bcc06d823701e6002c007856709f613f425684ef00d60dcc01985db009600d2019c2130422023c2ce400f85e6036c11b800b01ee020c2ed84510096003c0ee81b1024600cc27b84fb09fa188c278848b095a13bc33e810504061a4c23a806b06e601f409781410122011c1af82d9018e0122023c481054a12e40fa403385e6036c11b81ed00c2020c2ed800b01ee003c0ee843b0c8207840a2813f0342080c31d81e7028e13b403e84b100d600cc026835e801f020c2ed806105e6036c11b800b00ba003c189804709ee13ec31184ad04060504048404783c2011a041c061046e002c07b81c308b6077402e85d7001d01860798600801f0bcc06c80db029e03340488641095212ac311848b0c32020c00782e2806b01842b384f7091602ac27d84cb09e2188c228859d0106088c0dd867d0406170c0fc807d028603e401a414f85e603640a280cd0c81002e12882d5001603ce11b80f28017002c300414781b60bcc29c85430c46122c27f84950c8201ac0414123847e190c05540838342066c0414073807601cc091406b80d619aa079c4490af903b636a82b5055a063c079400b8bf606dc00582130bb60184025c32300ce08c402540618662084c2ed823100c1023e19180670097036c179808e801706dc005823701b60bcc02580670646023e241808f0199012e02585db00c3036c179825709fa13bc1b9845109ee122c23a80ab09e2188c0dd867d04061a0c0fc818902c2018403e8099097212ec10284d3011d018606d825709ee13c40dd86830c46080c0758451091607e417984fd09de0dcc055806b00c2155a066c4fd09de036c17980cd0511012e22d80db05e607b402580dd033a036412c84fb09fa12b4277808b00fe175c144404b83da116c06e85d70095020e2b482c1084a1aaa025c0db05e6067412c84fd09de0dcc27d84cb095a13e42a284f7091613fc04180250095037619d858681070bcc0ef80db00d6067412c84f709f6188c2658082801708dc00540d981b602240d08696809313c418a831f064601ac03082d909a6145c23f84bb03820264076404782b616f2005c1b7001600ce18986868017036c17980330bb61144329834f00160124047804705b60372047c4fb09fa12b427783ef0121012617980db00ce07b402480250342096427b84f909f613f427f848b0a8a12b426584ef0097023c1af82bf057a051a024c5870bce167a005c0330bb6036c025825905e6114432983510092036429c85430a76188c24584950c3211d404882e3030a002c0cc803e81b307b417980db06be00cc02485db00960964228865306a2036401f8185030611d4321820281b3036c025855904b20bcc228865306a20d3c0cd82050972058c22c84570376158403e8099029e0bcc06d845101b2194a0b1c35101b609640cd8205097215641a782f30376158403e8099009a053e01080910952188c278848b061501262ed80db0096156417984510ca60d4403581ed029e14e4311848b009211d20a7c2f301b60d7c030806b0bb6012c12c81970ab211443298351009a116422b821b029e00fc2c3859f053a06042ef414f80c201ac17980db08a2194c1a8834f0336081425c809901b306ec1a884510332139c27484a70b02058c06c829f053901360f480db04b215641a8834f033608ec102849b0972026426881bb06a21144206836908fe139c27584e9094e12842c0816301b20dd415d827b073e0eac305863880970bcc228865306a213dc27e8623091613bc23a828900ce01ac0f680498092116422b821b033217142c3404984060624249403381b60bcc025814f019a0a84026804900650b6e29e8090819b0d4406686530a76186435d42a18096053c22d81ed01b60bcc16d85390a8614ec311848b092a186404882e30d760a8216dc0db0512159a150c00b08ea0614249428985e60d7c1b984f709f213ec2458619095a0a220a7c45b05e607b40ef814f0342))) (q (q (ReplayFast.packedGroup 6 0x12e0838070800f180406080070bf6043c02540078182001c05d80730bb616ac32a80f88143032405c40738caa08dc2d580a101e208dc2d580730bf503c60a185e8817703040a08449000e09fc05d85db046216ac07c8443076a0ddc1d180f1081213cc23a83e10d5a15fa07cc2310bf6159c06bc4f70c4614642ff40bb84fe031c05d85ab046e028205dc27f018e02ec2d540c788860ed41bb83a301e2064c1c6838f05ca072406b40bb8bf608dc17880738b9a17a42ff83ad01b6159c28084f709f213f4311854f0ae213bc30680c7017601ca06bc3dd0882117c13940a1889217ec2b385ff09ee13e4245860f0ae211d4050840b0d4d031e224848b08ea1b2c193846906be17fc2f483d3047212da060c007018e030406b8237078a0ddc2218449027d035e00381410182031c17c83c506b20b5422482370262188c24585050d9601fc03e85ff035e0c141a984990a61032606880650aa102e60da8231089213dc27c84f10916183c2b881f90d9605b4345866301720c1c02f8120818f012c060c141000e09440f882f9077a191c21886310b5616f4224819d046e1a4427b848b0d9611d418480bb846e067434884f70c4613ec26584f90ae21a4c2058207037e19ec15483010bd2145c1d680f881431a5424b805f0c95001e0038600811f08dc2b685668103034403280c080330dbc09c40078bfa02040038141003208dc06380ba803317a40508111046e16ac2de808f0b2a0cfc17c83cb0352111421982e9003209dc1558401083d028611b807506b2112416a81b30d7200e416984d909be17fc0d7861d07520a9c05040c78202044c08884490bf6159c28084f9069e15c434586990cde19da05dc4490bf6130427c8566811f0404089811101a2019412b84f90c1e15c40e9868b0cde0c740dc81148103001c05d85fc80eb034403281cf04ad001e003860080e306742ee4007800e17f2026c33f0c9200640388008800f001c026406f846e0352026c04b0b55001e2f4800702820ebc01485ff0072050c026810d01fa023c2fd404d818e17ea01cc2f90a49001e0a085e9005211241d58395027a051c2e685270b2a001c04080750446013407b857900de1b0c23280090bb60f8401c81270d51001e0148449046e14fc0408145098e15342bc85850192035c22580070cde119c11c8122828f051c07e810d01a208dc04081330c7a095c2bc83e707c613dc18e86230a2e078c0df847e828f03440148145846e14fc310825682870bdc2fd40bb8c6a02ea050c42b01420b4c1f1830303f5023e11b80db0ce2140431e807d069e023a063c23701b6112409685010c7a177423a834f018d04ae1f4812a8283002c2f8413f84fe0e9a00dc01b001104ee19e8647085e14ba09cc5f3059214ca05dc449046e189435284d90af21614311866f01761412098c1b3089213642b786b9061a1a2c07b82ea825b16142bf84ff0ae2096c2ec84e482470f9c180864c82430aa42c7406b8376188c278848b04061a0c23a818907b601ac20884c50abd045e0dd86b10ab50316062838280d706ec228806b040503ae2458623017202dc34081e4810b086410b858881030ebc0de4067848218ea016c02d0bf1018e1e1824a80bb116c0bf404d838a168a024c117050100fe10986068063055420f400b801600c401f83c500ba012422183770caa17bc08b85e9076e04b40a8838f04c6152c27386a0809317fc01f803100160b541ca8283009a00d41fb80490242185c031404d8c0201740058081046e01b4026861b00ce17a2040c60105ea06cc11b806d0892099c30d850f09b213840428623091606bc1cb84a50d4211d416b839b0515018e040827505fa055c023403f8bfa00fc018805d0796018c075828504ca09fc17a806d0a96139c11b81b30c36078c27084df0bfe0c24096852b0c3a0e94171836d086e0c4c23683e107fe0e1c079c1110b7903661ff843c80c7002c01f803100ba0b541ca828300c617a4041c3cb01b1018e1b783a904ca0bd4036854b09ce08dc0d9850f0c12078c0318113020204dc23f86b70106009c31f40eb801617a417e80e5847a17fa06cc2fd058a011c2f78291085e19a413c4097844e05d201fc5fd0c020174005803100da04f401f85e9046e186c0268067891a165427d8086807f1124036806704ca152c27c84e70afe08dc34885d504ae11d40c2807f007d019e33281110cfd0176018804b83da1732018c5ab00160144005805d05aa037401882d503a900c6005805d05aa03742f4800b00ba03642e8800b01ca176c118845108c200c431585b50b16012c07940318462114413283af00520bd40058359033a041c1fc84c70992133c26586190a8a129427d847907120a3c129803104660fac06b85210585012e13283af00520bd412880a500ce163411584a9095612bc0b784f10c32151424e82e1012e012c147842b052e0f5c0fb40e584ca0ebc17a845b019a162c033858d095618642a282e301ca152206cc1230bb608c4075813101b2115c22c821b0bca0a72075c0eb027216541a1822f02e903ce32d80f30ce504e611385948263089c11285990b8203442c6819d0d2d048e22d821301b103ce1a0840508e503ae11b80d100ce163425484ab095a188c30c854509f6080c23c813f04a503761de83f70c2e0e341c5801b04ea0a64313818a81b3) (ReplayFast.packedGroup 6 0x38c2fd408f85fa17ea043c0070bc5009e104809d02ed00060da844d0cc6009c169856f0c4613c42458000810b09bc2fb408384f60a8a034c39500d100f61ca803c8103031c2ff407b8c4e17fa002c0050bfd01de1ca83e480eb0e9c2ff40738a4a17fa038c6550bfd01be1bb85fe80d70e541414069832a1052031c32d0b61018610f816a80bf02b4018405b88b6083423840578442015c33982b080b31964264405787fa1aca028c0d300a10156022803102ca02bc0bd405386920fdc110847280a30bdc0148074809b188c082848508fe025402d404b825e057c0774047842a00c405a404181a601d2016c6d10d1e198a006c21f0cb50006016800d048219f4101868308ea015c0748000807f0eb4030403d80a60104163840e807319b426f861d091e0ebc085836f07ea14fc143838480630854022816503fd004e17d80130cc21a8a017c4310c8d00b612181f7030e11d2015c45b08e1009e331862d02d9008e0b881f680330c3c1ab4015836a1b22007c1d50b55002e317838c800f001c005807b0281002e00a8007001605040078237084610bc3228072801f003c00a85fb046e180407f85cc801f001c0a082fb0506003c00c83c700460bec1e784448033050400382fb0506003c1e7800b058a17bc023802d052210c421a84330056054c0ac815704da107c20e83dd082a101c0c780f5009a00f200ac1ed001d004e17d83c30025003e0a0800f0016001c211842f0171004e138829305220154017801500261692007c565000e050403d800702820bec007800b0506006430085ab0bfa08dc00382850bf617fc09680db0a02159c28d863d09ee102c1f3854f0ba6128a00cc3c304e20a4c1488055023601dc017400b806200640038039007e002c2e680270bf617f411b8073011e08a4079402785f60f3c013403f83da00e6003825102820bec01c83c3088a076c0bc4039800e050417d80310096173401c85ab01b600fc04285da807f036c10b8219007d00e600c85ad0c0600e411b84c308861812025c007028200c410982250bb608dc2d585bd022e012603d85fe807f16f40388594807311141e480068017094400540318c02001c01f8019007200fc16a8019006217342fd805f0bf900c60f68030807f00c400c825103da002a018c601028200c400c8007007300e42bc84ff05da17ea01ac01f0a8a135414940338cce019433f40318c0209440f880190b5617ec06d85fd0062176c11b850101aa0d3c01940318422083c224812b00de1622013c07b04e2111414182930047055c0bc4019800e006401183c3058a01441fb80310069008e00382fd003208f401183cf088a0a0c2198027067a15ec01f80b306d500fe0038251058a00b405f402785fa08f41418082804701440034019800e0bf40a080190c02008c0e68251007e176c1168237004e001a01fc237004617f401f86650222069a01fc5bd042a016201cc68b093e0f841898062804f02840434023801e173200cc2c500920efa007c00703da0142003c039028208dc003827f001e0064078803f0bb601a42e685e908a217ec2ff80db0ace028c27b84fb026a04dc311848b072e12b425f867d08ea11dc011840b073612dc35b8027051900fe13f845b00d214bc3198313068a0cdc2e684f501e217a412b84fd09de17ec2ff829d06ba0d7c05183d1026e12da00cc00f0282012c003400f8072006409e8237000e00fc04085db08a203c42f485cd036a01cc05285fb01b6159c27b84fb0c4613c424584ad03f202ac23b8023060e028c035867d026a003a040c63300e7173402cc0810b2900fe0a08019000e0be41e58445086610bc1ef403983da0062005c00b0071006611b8007003200fc2ed85ab012201cc07880590bd101a61de84430a4a06941bd82e704e611642974059805211442e685fb036a036c2b3867109ee13ec278848b095a07e423b80ab00d2008c183805900ca155c09780a2812301cc07883bd07ee182c11385fb0ace024427b80250042188c0cc409189ea114412b84f709f613f4278848b095a13bc23a8091081206ec20b81f90bf6165415c80a706bd01ce06e804b85f204ea01fc5ab007e01cc2f4804b01e200a431984f504ae13ec25680910b9a01942ca404b88b60cf4297403f8426182a00cc237000e00fc2ed85e90b56012c00c809701b613d42e785ed08ba16fa04bc5cd010b150427c860f012e17f201cc1670b9500661ac804b0016114401f808505f20cf401c8018812f042c34640198bfa17342ff810b075e0062042c4610b9617d4064810b07e60314271404b8bd2050404285ab00960d24113822f0c89012e01484f5009608940b9865b068a0cdc2cb404b8bfa012c2de4085828202142d580390b2a035c2ac408585f2025c21c82348097067422a83f8807f02ec319803f009501d6032869c807f050405d80c10c6613d401f85ab0c66116c05c8029042e095c29a84fb00ea132c2cc83ed010900fe22d803f0171012e2d385c90bd616440858074807f012c01f40c188b60be430a83df05a2108205dc14108b6084c05cc52d08de11c41f88337053901ce00582510b52172c0b380cd0806164c2dd80d100e3019426e404b8b4217441d780290095017e11b80db089206cc12b808f0c7a140431484f702260f9c1f1805f059d00ce0dd8231089218f412b83e70065)) (q (ReplayFast.packedGroup 6 0x42c00085db003600f403880b30cbe02e401b80d9017607f414e8347008d00360f585cd001606cc006818d0bf9003600780088017000c0f7801304fe002402983bd000e07ac2e685e90a1a002c006801100b2093a008c103004e0042006c1ef0006004c2f4800703d617341de827f0012014c28680050c02002c1d6813300520bdc2ed80bf0046090403384eb04c600b41ad849d051d002e184806f0102006403a40098b2a000c00481ef0026001c0f585cd000a17a431b8051095601ec2b886670c0100262ca80070006002c024813303d617340d98423085e0a1400280650bfa042c1b783ab0cda00cc00484cd09b2137c300854f091e00341ce80c7013e020a005c5fd03d61734003800500ca19b427084b1096617a2004c1eb0b9a000c00383c905f601241b7813301a201ac1d580348007000c2ca81eb0b9a17c4002861f0012002c02e86008023082c07b8103018202f432f805504c1002e1f0800b001f015c300400b8be2001417981eb0b9a01b400381b30642002c22480290232148c01f80fb0212139c255847b01120352005c0050be20c8417981eb0b9a01b400381b3089204642318523021603ec084856f0af215d427384ab00fe14a40448569048e0912004c5db000a07ac2e680070be2000c0d9806d05e6197426c84e10c4613c4258852b020a08fc044855d0936122425a82df048219f40fc807d0131000e00281eb0b9a17c430f860103d6173403285f10016003c005800501a617c417981eb014a01e42e680650646001c0f781f301ae0834015805d016216bc1be82b30a22010426b84e1016a12ac00f8021092214ac17f8003011600740548009016e026c073847c801f001406982f30646001c0f585cd03de176c0d9826b002a1b1426c84e1084e008401284910126013401885af0095002e00280d30be20bcc0f585cd00ca0c8c003837f077a01ec1fb841300a2040c1be805d04ba1444020808509b213842ed841909560084012806f0d9a1244295808b0302024c12280cf038d001e0f785aa800b004400283c9011e001c0648004800f005c3308444800b00bc0398007014617340438011001e0ef4002800b0c0202f40138419083e17c4065806d08620de4366864700d2010c17880a700e201142ed859500c6139c0d1402f80e6001c05185cd0022003c1de8005004e033415b80f70366074430784c9049e17a200cc2410bb5003e05185cd00760044017800f00ee17f2007c0110b5617a401780a30b9a17f4007809d0031003e00380a30b9a042c017836f012a021c299800f003316540328038801f024405680c501860062003c0870022018400383c900d6005a003c5e900e60184008800703d617342d78133049e131c26486230a8a017c00780bf012e016a039c0110b5501860f585cd005e0324003803b8022003a017c09500e500460f78086800f0ef400385e303de00140f580610b99002e1de80070bc607bc002806b002e004420983f70a5e00ec12e841f014202ac017800a800b0c24066800480c3001c2f181ef0b560ef4035813d002e02342f44017811e005a028c10300a100c606b800d00c21164018829c80c3115c030407b80f616f2022c0450b7900c601885bc8037006c2de407180e216f206cc1910b79035e06c85bc80c301842de405580aa16f2023c0470b79003600685bc800705bc00140cb824a16f2062c59b0b7903060d585bc809f013c2de4037806e16f205dc1690b7902c60b78128815f08742de40a383d6021a04fc025033d023601483b280bf180428585fc808b1a7c2bb403b87ee02ea018c405043e06b4076804e804f0fec2de401b807602c407080450062017c0b2809f015e009c00d843f05de10e40514071835a08241304005800a01c2000c68d00020c5c246857509b213c431181b30892090433186130cfa0c940a44035818a00d4273403f80da0eec03e808c804704cc22881bb0482068c06084e709d603dc253848f072600fc01185bc817b06b42de407f8196092403f80eb06a202f206ac5030ad10206040807081a304cc36040cd812a1112064c08f01c9020e03f84850d6e134404140b1816200c2063c10d065502ee04b846c800b02ec04780048147197c100403d81be0934130401781460a4414a803d002d03160d986510295030609981bb049e193c0f140bb811e09fa042c38b071a098c07b81d905c500462308437085e111c22d845708b202ec06280f707ee001c2ed8011023a047c0f783c501820a742f085b9071606d414f8263055e111423981d105e208ac26c84e10482143c03680a509e214ac03f81f703f21a6c171816105960b3418d84bb09a5004600385e303d600441de80bb07ee001c2f0845708b20a7421b838b055e0aac239825d083d01ee10f860a8023116c00383f70176116422b843708c20a7403d85c7077a004203dc45708b20a7404280bb08b6176c06280f70b5601b40da81d709b2188c0d1807a80230e2c157801108e502161fb84370109004612f8010818b116422b821b018a116422b8437072211cc157829c818b10dc23583bd071903060f785c6817f080c2ed40bb88ae116410d8273086e0ef41c540b986720c4205ac359069902ce1ac8354815b0d9c2fd40ab86c217ea053c3630bf5028e16285fa81430d042fd409d867e17ea04bc33d0bf5025617c85fa8123) (ReplayFast.packedGroup 1 0x10e0024001800d00020d2402740018c020014004800d015e02f40f585cd0006002c05280070bfa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724135 : (runProg 5 (evenMask 217) (s1724135,get4 s1724135 0) p1724135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h27 h30 h43 h56 h58 h60 h63 h64 h92 h107 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u120 := (R (R (R Z4143 u43 43) u56 56) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have good : Claims4 f s1724135 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1495,(R u120 Z2795 120),(R (R Z4145 u43 43) u107 107)⟩,⟨(R u12 Z547 12),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3323,(R u12 Z547 12)⟩,⟨Z873,(R u37 Z2278 37),Z3620,Z873⟩,⟨Z1129,(R Z2562 u58 58),Z3883,Z1129⟩⟩,⟨⟨(R u12 Z155 12),Z1542,(R u57 Z2923 57),(R u12 Z155 12)⟩,⟨Z635,(R u37 Z1906 37),Z3388,Z635⟩,⟨Z906,Z2341,Z3690,Z906⟩,⟨Z1199,(R Z2620 u59 59),Z3981,Z1199⟩⟩,⟨⟨(R u71 Z321 71),(R u63 (R u27 Z1566 27) 63),(R (R u121 Z2945 121) u122 122),(R u71 Z321 71)⟩,⟨(R u71 Z745 71),(R (R Z2034 u39 39) u56 56),Z3477,(R u71 Z745 71)⟩,⟨Z973,Z2369,Z3763,Z973⟩,⟨(R u57 Z1253 57),(R u120 Z2686 120),Z4011,(R u57 Z1253 57)⟩⟩,⟨⟨(R u12 Z444 12),(R Z1656 u128 128),Z3158,(R u12 Z444 12)⟩,⟨Z798,(R Z2141 u58 58),Z3569,Z798⟩,⟨Z1032,Z2472,Z3830,Z1032⟩,⟨(R u27 Z1358 27),Z2753,Z4070,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1528,Z2806,Z4160⟩,⟨(R u12 Z555 12),Z1831,Z3328,(R u12 Z555 12)⟩,⟨Z878,(R u37 Z2296 37),Z3652,Z878⟩,⟨(R u7 Z1148 7),(R Z2567 u58 58),Z3961,(R u7 Z1148 7)⟩⟩,⟨⟨(R u12 Z161 12),Z1546,(R u57 Z2927 57),(R u12 Z161 12)⟩,⟨(R Z675 u30 30),(R u37 Z1913 37),Z3432,(R Z675 u30 30)⟩,⟨Z912,Z2346,Z3710,Z912⟩,⟨(R u120 Z1221 120),Z2650,Z3990,(R u120 Z1221 120)⟩⟩,⟨⟨(R u7 Z340 7),(R u63 (R u27 Z1572 27) 63),(R u63 (R u57 Z3106 57) 63),(R u7 Z340 7)⟩,⟨(R u12 Z764 12),Z2064,Z3509,(R u12 Z764 12)⟩,⟨(R Z992 u28 28),Z2374,Z3780,(R Z992 u28 28)⟩,⟨(R u121 Z1279 121),(R u124 (R u120 Z2690 120) 124),Z4022,(R u121 Z1279 121)⟩⟩,⟨⟨(R u12 Z454 12),Z1732,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u12 Z454 12)⟩,⟨(R u1 Z814 1),(R Z2164 u122 122),Z3575,(R u1 Z814 1)⟩,⟨Z1058,(R Z2486 u128 128),Z3861,Z1058⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2771,(R (R Z4106 u43 43) u107 107),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨Z61,Z1532,(R (R Z2829 u39 39) u56 56),Z61⟩,⟨(R (R u12 Z572 12) u28 28),Z1865,Z3337,(R (R u12 Z572 12) u28 28)⟩,⟨Z882,Z2325,Z3658,Z882⟩,⟨(R u71 Z1172 71),(R Z2592 u122 122),Z3968,(R u71 Z1172 71)⟩⟩,⟨⟨Z247,(R u63 Z1557 63),(R u121 Z2936 121),Z247⟩,⟨Z682,(R u101 Z1937 101),Z3437,Z682⟩,⟨(R u27 Z922 27),Z2353,Z3752,(R u27 Z922 27)⟩,⟨Z1235,(R (R Z2668 u56 56) u60 60),Z3994,Z1235⟩⟩,⟨⟨(R u71 Z365 71),Z1606,(R u63 (R u57 Z3118 57) 63),(R u71 Z365 71)⟩,⟨(R u12 Z770 12),(R u121 Z2096 121),Z3515,(R u12 Z770 12)⟩,⟨(R u92 Z998 92),(R u63 Z2392 63),Z3789,(R u92 Z998 92)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2700,Z4028,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z473,Z1752,(R (R Z3207 u122 122) u128 128),Z473⟩,⟨(R u65 Z840 65),Z2223,Z3589,(R u65 Z840 65)⟩,⟨Z1077,(R u57 Z2493 57),Z3874,Z1077⟩,⟨(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u120 Z2781 120),(R (R Z4132 u43 43) u107 107),(R u92 (R (R Z1441 u76 76) u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1536,(R (R u120 Z2907 120) u128 128),(R u65 Z70 65)⟩,⟨(R Z621 u5 5),(R u101 Z1892 101),Z3382,(R Z621 u5 5)⟩,⟨Z895,Z2335,Z3666,Z895⟩,⟨Z1183,Z2607,Z3974,Z1183⟩⟩,⟨⟨Z290,(R u63 Z1562 63),(R u121 Z2940 121),Z290⟩,⟨(R u7 Z720 7),Z2011,Z3446,(R u7 Z720 7)⟩,⟨(R Z940 u3 3),Z2362,Z3758,(R Z940 u3 3)⟩,⟨(R u57 Z1245 57),(R u124 (R u120 Z2678 120) 124),Z4002,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1631 u28 28) u64 64),(R u121 Z3137 121),(R u1 Z398 1)⟩,⟨(R u12 Z776 12),Z2124,Z3563,(R u12 Z776 12)⟩,⟨(R u92 Z1013 92),Z2435,Z3822,(R u92 Z1013 92)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2712 37),Z4056,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R Z489 u76 76),(R Z1763 u97 97),Z3317,(R Z489 u76 76)⟩,⟨Z865,(R u124 Z2261 124),Z3615,Z865⟩,⟨Z1124,(R u121 Z2519 121),Z3879,Z1124⟩,⟨(R Z1470 u30 30),(R u120 Z2791 120),Z4138,(R Z1470 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1496,Z2797,Z4147⟩,⟨(R u12 Z548 12),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3324,(R u12 Z548 12)⟩,⟨Z875,(R u37 Z2281 37),Z3632,Z875⟩,⟨(R u7 Z1135 7),(R Z2563 u58 58),Z3884,(R u7 Z1135 7)⟩⟩,⟨⟨(R u12 Z156 12),Z1543,(R u57 Z2924 57),(R u12 Z156 12)⟩,⟨Z644,(R u37 Z1907 37),Z3390,Z644⟩,⟨Z908,Z2342,Z3699,Z908⟩,⟨(R Z1205 u56 56),Z2641,Z3983,(R Z1205 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R u63 Z1568 63),(R u124 (R u121 Z3027 121) 124),(R u71 Z330 71)⟩,⟨(R u71 Z751 71),(R (R Z2035 u39 39) u56 56),Z3488,(R u71 Z751 71)⟩,⟨Z974,Z2371,Z3764,Z974⟩,⟨(R u121 Z1268 121),(R u124 Z2687 124),Z4015,(R u121 Z1268 121)⟩⟩,⟨⟨Z450,Z1712,(R (R Z3179 u58 58) u64 64),Z450⟩,⟨Z800,(R Z2143 u58 58),Z3570,Z800⟩,⟨(R Z1046 u5 5),Z2479,Z3833,(R Z1046 u5 5)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2758,(R (R Z4071 u43 43) u107 107),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1529,(R u63 Z2817 63),(R u1 Z39 1)⟩,⟨(R (R u12 Z569 12) u28 28),Z1842,Z3331,(R (R u12 Z569 12) u28 28)⟩,⟨Z879,Z2299,Z3653,Z879⟩,⟨(R u71 Z1165 71),(R Z2588 u122 122),Z3962,(R u71 Z1165 71)⟩⟩,⟨⟨Z183,Z1547,(R u57 Z2928 57),Z183⟩,⟨(R Z678 u30 30),(R u101 Z1932 101),Z3433,(R Z678 u30 30)⟩,⟨Z916,Z2347,Z3713,Z916⟩,⟨Z1222,Z2651,(R (R Z3991 u43 43) u107 107),Z1222⟩⟩,⟨⟨(R u7 Z341 7),Z1581,(R u57 Z3111 57),(R u7 Z341 7)⟩,⟨(R u12 Z765 12),(R u57 Z2070 57),Z3510,(R u12 Z765 12)⟩,⟨(R Z994 u28 28),Z2375,Z3782,(R Z994 u28 28)⟩,⟨(R u121 Z1280 121),(R u124 (R u120 Z2691 120) 124),Z4025,(R u121 Z1280 121)⟩⟩,⟨⟨(R u12 Z455 12),(R Z1735 u33 33),Z3193,(R u12 Z455 12)⟩,⟨(R u1 Z823 1),(R Z2166 u122 122),Z3577,(R u1 Z823 1)⟩,⟨(R Z1072 u69 69),(R Z2487 u128 128),Z3866,(R Z1072 u69 69)⟩,⟨(R u124 (R u92 Z1433 92) 124),Z2772,Z4108,(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1533,(R u120 Z2833 120),(R u65 Z63 65)⟩,⟨Z602,Z1868,Z3338,Z602⟩,⟨Z884,Z2329,Z3660,Z884⟩,⟨(R u71 Z1174 71),(R Z2593 u122 122),Z3971,(R u71 Z1174 71)⟩⟩,⟨⟨Z261,(R u27 Z1558 27),(R u121 Z2937 121),Z261⟩,⟨Z690,(R u101 Z1939 101),Z3439,Z690⟩,⟨(R u27 Z926 27),Z2358,Z3754,(R u27 Z926 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u120 Z2674 120),Z3997,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1627 u28 28) u30 30),(R u57 Z3123 57),(R u71 Z366 71)⟩,⟨(R u12 Z771 12),(R u121 Z2100 121),Z3524,(R u12 Z771 12)⟩,⟨(R u92 Z1004 92),(R (R Z2404 u39 39) u43 43),Z3794,(R u92 Z1004 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2703 37),Z4032,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z483,Z1755,(R (R Z3210 u122 122) u128 128),Z483⟩,⟨(R u65 Z843 65),(R u12 Z2236 12),Z3591,(R u65 Z843 65)⟩,⟨(R Z1098 u30 30),(R u57 Z2497 57),Z3875,(R Z1098 u30 30)⟩,⟨Z1447,(R u120 Z2783 120),Z4133,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1539,(R (R u120 Z2909 120) u128 128),(R u65 Z71 65)⟩,⟨(R Z625 u5 5),(R u101 Z1901 101),Z3384,(R Z625 u5 5)⟩,⟨Z899,Z2336,Z3668,Z899⟩,⟨Z1187,Z2613,Z3975,Z1187⟩⟩,⟨⟨Z293,(R u63 Z1563 63),(R u121 Z2941 121),Z293⟩,⟨(R u7 Z723 7),Z2022,Z3449,(R u7 Z723 7)⟩,⟨(R (R Z964 u67 67) u91 91),Z2365,Z3759,(R (R Z964 u67 67) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u124 Z2681 124),Z4008,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z410,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3138 121),Z410⟩,⟨(R u12 Z777 12),Z2126,Z3564,(R u12 Z777 12)⟩,⟨Z1025,Z2437,Z3823,Z1025⟩,⟨(R u92 Z1325 92),(R u37 Z2716 37),(R (R Z4057 u43 43) u107 107),(R u92 Z1325 92)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z3319,(R Z492 u76 76)⟩,⟨Z866,(R u124 Z2263 124),Z3616,Z866⟩,⟨Z1126,(R u121 Z2525 121),Z3880,Z1126⟩,⟨Z1473,(R u120 Z2792 120),(R (R Z4140 u43 43) u107 107),Z1473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1497,Z2799,Z4148⟩,⟨(R u12 Z551 12),Z1818,Z3325,(R u12 Z551 12)⟩,⟨Z876,(R u37 Z2287 37),Z3645,Z876⟩,⟨(R u7 Z1139 7),(R Z2565 u58 58),Z3886,(R u7 Z1139 7)⟩⟩,⟨⟨(R u12 Z158 12),Z1544,(R u57 Z2925 57),(R u12 Z158 12)⟩,⟨Z652,(R u37 Z1908 37),Z3395,Z652⟩,⟨Z909,Z2343,Z3703,Z909⟩,⟨Z1210,Z2644,Z3984,Z1210⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u63 Z1569 63),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z758,(R u120 Z2054 120),Z3506,Z758⟩,⟨Z982,Z2372,Z3776,Z982⟩,⟨(R u121 Z1270 121),(R u124 Z2688 124),Z4018,(R u121 Z1270 121)⟩⟩,⟨⟨(R u12 Z452 12),Z1726,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u12 Z452 12)⟩,⟨(R Z805 u76 76),Z2145,Z3572,(R Z805 u76 76)⟩,⟨Z1051,(R Z2482 u128 128),Z3841,Z1051⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2760,Z4072,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1530,(R u63 Z2821 63),(R u1 Z43 1)⟩,⟨(R (R u12 Z570 12) u28 28),Z1843,Z3333,(R (R u12 Z570 12) u28 28)⟩,⟨Z880,(R u101 Z2304 101),Z3654,Z880⟩,⟨(R u71 Z1169 71),(R Z2589 u122 122),Z3964,(R u71 Z1169 71)⟩⟩,⟨⟨Z186,Z1549,(R (R (R u57 Z2929 57) u58 58) u59 59),Z186⟩,⟨Z679,(R u101 Z1933 101),Z3434,Z679⟩,⟨Z917,Z2348,Z3733,Z917⟩,⟨(R u120 Z1223 120),Z2657,Z3992,(R u120 Z1223 120)⟩⟩,⟨⟨(R u7 Z344 7),Z1582,(R u57 Z3112 57),(R u7 Z344 7)⟩,⟨Z768,(R u57 Z2074 57),Z3512,Z768⟩,⟨(R Z995 u28 28),Z2377,Z3783,(R Z995 u28 28)⟩,⟨Z1288,(R u120 Z2692 120),(R (R Z4026 u43 43) u107 107),Z1288⟩⟩,⟨⟨(R u12 Z456 12),Z1749,(R (R Z3205 u122 122) u128 128),(R u12 Z456 12)⟩,⟨(R u1 Z830 1),(R Z2167 u122 122),Z3578,(R u1 Z830 1)⟩,⟨(R Z1075 u69 69),Z2488,Z3868,(R Z1075 u69 69)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R Z2776 u56 56),Z4109,(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1534,(R (R Z2858 u103 103) u127 127),(R u65 Z64 65)⟩,⟨Z605,Z1869,Z3339,Z605⟩,⟨Z887,Z2330,Z3663,Z887⟩,⟨(R u71 Z1175 71),Z2594,(R (R Z3972 u43 43) u107 107),(R u71 Z1175 71)⟩⟩,⟨⟨Z264,(R u27 Z1559 27),(R u121 Z2938 121),Z264⟩,⟨Z702,(R u101 Z1940 101),Z3443,Z702⟩,⟨(R u27 Z932 27),Z2359,Z3756,(R u27 Z932 27)⟩,⟨(R u57 Z1242 57),(R u124 Z2675 124),Z3999,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3124 57),(R u71 Z367 71)⟩,⟨Z774,Z2117,Z3528,Z774⟩,⟨(R u92 Z1007 92),(R (R (R Z2433 u103 103) u107 107) u127 127),Z3816,(R u92 Z1007 92)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 Z2706 37),Z4050,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z485,(R Z1760 u97 97),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z485⟩,⟨Z859,(R u12 Z2238 12),Z3613,Z859⟩,⟨Z1121,(R u57 Z2503 57),Z3876,Z1121⟩,⟨(R Z1468 u30 30),Z2788,Z4134,(R Z1468 u30 30)⟩⟩⟩,⟨⟨⟨Z87,Z1540,(R (R u120 Z2910 120) u128 128),Z87⟩,⟨Z628,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3385,Z628⟩,⟨Z903,Z2339,Z3670,Z903⟩,⟨Z1193,(R Z2616 u59 59),Z3978,Z1193⟩⟩,⟨⟨(R Z295 u69 69),(R u27 Z1564 27),(R u121 Z2942 121),(R Z295 u69 69)⟩,⟨Z728,Z2026,Z3456,Z728⟩,⟨Z970,Z2367,Z3760,Z970⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u124 (R u120 Z2684 120) 124),(R (R Z4009 u43 43) u107 107),(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z440,(R u92 Z1643 92),(R u121 Z3149 121),Z440⟩,⟨Z778,(R Z2138 u58 58),Z3566,Z778⟩,⟨Z1027,(R Z2458 u64 64),Z3824,Z1027⟩,⟨(R Z1339 u122 122),(R u101 Z2729 101),Z4063,(R Z1339 u122 122)⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3321,(R u27 (R u12 Z496 12) 27)⟩,⟨Z868,(R u124 Z2266 124),Z3618,Z868⟩,⟨Z1127,(R u121 Z2532 121),Z3881,Z1127⟩,⟨Z1487,(R u120 Z2793 120),(R (R Z4141 u43 43) u107 107),Z1487⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1498,Z2804,Z4153⟩,⟨(R u12 Z553 12),Z1822,Z3327,(R u12 Z553 12)⟩,⟨Z877,(R u37 Z2291 37),Z3651,Z877⟩,⟨(R u7 Z1145 7),(R Z2566 u58 58),Z3960,(R u7 Z1145 7)⟩⟩,⟨⟨(R u12 Z159 12),Z1545,(R u57 Z2926 57),(R u12 Z159 12)⟩,⟨Z659,(R u37 Z1910 37),Z3401,Z659⟩,⟨Z910,Z2345,Z3708,Z910⟩,⟨(R u120 Z1212 120),Z2647,Z3987,(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 Z339 7),(R u63 (R u27 Z1571 27) 63),Z3105,(R u7 Z339 7)⟩,⟨(R u12 Z759 12),(R u120 Z2056 120),Z3508,(R u12 Z759 12)⟩,⟨(R Z991 u28 28),Z2373,Z3778,(R Z991 u28 28)⟩,⟨(R u121 Z1271 121),Z2689,Z4019,(R u121 Z1271 121)⟩⟩,⟨⟨(R u12 Z453 12),Z1727,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u12 Z453 12)⟩,⟨Z811,Z2154,Z3574,Z811⟩,⟨Z1054,(R Z2484 u128 128),Z3854,Z1054⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2770,Z4077,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1531,(R u63 Z2824 63),(R u1 Z45 1)⟩,⟨(R (R u12 Z571 12) u28 28),Z1844,Z3335,(R (R u12 Z571 12) u28 28)⟩,⟨Z881,(R u101 Z2313 101),Z3656,Z881⟩,⟨(R u71 Z1171 71),(R Z2591 u122 122),Z3965,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u27 Z1554 27),(R u121 Z2935 121),(R (R Z188 u67 67) u76 76)⟩,⟨Z680,(R u101 Z1936 101),Z3436,Z680⟩,⟨(R u27 Z919 27),Z2351,Z3746,(R u27 Z919 27)⟩,⟨(R u120 Z1224 120),Z2663,Z3993,(R u120 Z1224 120)⟩⟩,⟨⟨Z360,(R (R Z1604 u91 91) u127 127),(R u63 (R u57 Z3116 57) 63),Z360⟩,⟨(R u12 Z769 12),(R (R Z2086 u33 33) u43 43),Z3514,(R u12 Z769 12)⟩,⟨(R Z996 u28 28),(R u63 Z2385 63),Z3784,(R Z996 u28 28)⟩,⟨(R (R Z1309 u28 28) u30 30),(R u124 Z2693 124),Z4027,(R (R Z1309 u28 28) u30 30)⟩⟩,⟨⟨Z472,Z1750,(R (R Z3206 u122 122) u128 128),Z472⟩,⟨Z833,(R Z2168 u122 122),Z3579,Z833⟩,⟨Z1076,(R u57 Z2490 57),Z3873,Z1076⟩,⟨(R u124 (R u92 Z1438 92) 124),(R Z2777 u56 56),Z4112,(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1535,(R (R u120 Z2906 120) u128 128),(R u65 Z65 65)⟩,⟨Z609,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3341,Z609⟩,⟨Z891,Z2332,Z3665,Z891⟩,⟨Z1182,Z2601,Z3973,Z1182⟩⟩,⟨⟨Z287,(R u63 (R u27 Z1560 27) 63),(R u121 Z2939 121),Z287⟩,⟨(R u7 Z716 7),(R u101 Z1941 101),Z3445,(R u7 Z716 7)⟩,⟨(R u27 Z935 27),Z2361,Z3757,(R u27 Z935 27)⟩,⟨(R u57 Z1244 57),Z2677,Z4001,(R u57 Z1244 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3136 121),(R u1 Z389 1)⟩,⟨(R u12 Z775 12),Z2122,Z3550,(R u12 Z775 12)⟩,⟨(R u92 Z1010 92),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3820,(R u92 Z1010 92)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u37 Z2710 37),Z4053,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z486,(R Z1761 u97 97),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z486⟩,⟨Z864,(R u12 Z2241 12),Z3614,Z864⟩,⟨Z1123,(R u121 Z2516 121),Z3877,Z1123⟩,⟨(R Z1469 u30 30),(R u120 Z2790 120),Z4135,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨Z141,Z1541,(R (R u120 Z2911 120) u128 128),Z141⟩,⟨Z631,Z1905,Z3386,Z631⟩,⟨Z905,Z2340,Z3689,Z905⟩,⟨Z1194,(R Z2618 u59 59),Z3980,Z1194⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u27 Z1565 27),(R u121 Z2944 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z740 71),Z2029,Z3467,(R u71 Z740 71)⟩,⟨Z971,Z2368,Z3762,Z971⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u120 Z2685 120),Z4010,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u12 Z443 12),(R u92 Z1644 92),(R u121 Z3150 121),(R u12 Z443 12)⟩,⟨Z787,(R Z2140 u58 58),Z3568,Z787⟩,⟨Z1028,(R Z2461 u64 64),Z3825,Z1028⟩,⟨(R u27 Z1355 27),Z2748,Z4067,(R u27 Z1355 27)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3322,(R u27 (R u12 Z499 12) 27)⟩,⟨Z869,Z2276,Z3619,Z869⟩,⟨Z1128,Z2541,Z3882,Z1128⟩,⟨Z1494,(R u120 Z2794 120),(R (R Z4142 u43 43) u107 107),Z1494⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1724135 ok1724135)
