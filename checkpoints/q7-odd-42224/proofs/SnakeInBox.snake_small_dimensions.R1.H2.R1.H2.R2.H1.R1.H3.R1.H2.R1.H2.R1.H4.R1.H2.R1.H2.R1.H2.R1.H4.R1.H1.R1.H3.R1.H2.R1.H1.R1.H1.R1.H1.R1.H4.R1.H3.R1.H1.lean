import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967589650476) (lf 57349) (lf 57349)) (lf 58827831861283) (lf 62128917192721) (lf 141304358904033)) (node (node (lf 3288473609) (lf 123158187999296) (lf 3288473609) (lf 3288473609)) (lf 132504104607917) (lf 53332555767885) (lf 3326247)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389140525) (lf 7315431461) (lf 3408225)) (node (lf 8265006124671490523280) (lf 13691846853) (lf 7584210993) (lf 14362402902))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 97318390292621) (lf 1531274456545771588) (lf 3162371)) (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 139103322218701) (lf 3359031)) (node (lf 990879889489084556) (lf 34638576148527) (lf 1925227) (lf 3285391)) (node (lf 3020234789) (lf 972891882211819716) (lf 1007667) (lf 105563317338136))) (node (node (node (lf 40134926082057) (lf 105565330604086) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 999917878962077846) (lf 3211529)) (node (node (lf 116560313417877) (lf 2031823) (lf 116560313417877) (lf 116560313417877)) (lf 11437512780695877238806) (lf 140202833862875) (lf 3440961)) (node (lf 14966579355) (lf 140200686117023) (lf 7584194605) (lf 3539325)) (node (lf 56628540203047) (lf 1925327) (lf 8523833451) (lf 100066027552796))) (node (node (node (lf 647185) (lf 12482895930) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 136903762026649) (lf 3408153)) (node (node (lf 963870386419851398) (lf 138552827412566) (lf 963870386419851398) (lf 963870386419851398)) (lf 12550750362) (lf 1585320401323032608) (lf 3342673)) (node (lf 53330676293649) (lf 141300197630113) (lf 69826572574827) (lf 12080021511)) (node (lf 26940786663433) (lf 15906611405) (lf 14093884496544902398014) (lf 98967321215016)))) (node (node (node (node (lf 286727) (lf 11543273516) (lf 286727) (lf 286727)) (lf 96218878664867) (lf 123709085524113) (lf 141304224751841)) (node (node (lf 9731940489) (lf 138551351017536) (lf 9731940489) (lf 9731940489)) (lf 132503030800529) (lf 68725987057693) (lf 3260715)) (node (lf 119857371906203) (lf 8389042205) (lf 16040911015) (lf 3539297)) (node (lf 10699336765825203077155) (lf 98530627489893313900199942) (lf 13577312605488510795824) (lf 16107233392))) (node (node (node (lf 581639) (lf 109963242962996) (lf 581639) (lf 581639)) (lf 792728653582860428) (lf 1531274456545656852) (lf 3252619)) (node (node (lf 29138736029701) (lf 131954818023496) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 121510330736797) (lf 3522871)) (node (lf 2214846487) (lf 69823216705567) (lf 1941739) (lf 3482023)) (node (lf 88253503491431971867082756) (lf 972891882211819656) (lf 8523800663) (lf 13892780056))) (node (node (node (lf 110512261177481) (lf 13893025846) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 122060220711062) (lf 3326221)) (node (node (lf 30238650343447) (lf 17047347326) (lf 30238650343447) (lf 30238650343447)) (lf 12752183462) (lf 140202699612375) (lf 3547567)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 132507057873069) (lf 3441023)) (node (lf 127004935774371) (lf 5436448837) (lf 2072701) (lf 109961632350236))) (node (node (node (lf 1187975) (lf 123157785346106) (lf 1187975) (lf 1187975)) (lf 62126769446929) (lf 136903761928345) (lf 3522841)) (node (node (lf 1261021641035644936) (lf 16644833376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362559517) (lf 8302034753247350751392) (lf 3490133)) (node (lf 106113677910169) (lf 1153027620231053472) (lf 69826438324271) (lf 12482723847)) (node (lf 10920688686960707141640) (lf 647239) (lf 141304358756543) (lf 11274838056)))) (node (node (node (node (lf 1335431) (lf 116559775957036) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 8855446076609906966672) (lf 141304224555201)) (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 8855301943827497320592) (lf 123709890978005) (lf 3178801)) (node (lf 121506840682651) (lf 1564735) (lf 843817) (lf 3506533)) (node (lf 11476983971) (lf 1035941177416278150) (lf 1153054011731837104) (lf 16912539772))) (node (node (node (lf 1630343) (lf 117659824472116) (lf 1630343) (lf 1630343)) (lf 1062946280693858444) (lf 118761551593620) (lf 3350935)) (node (node (lf 46732801187861) (lf 14227767375) (lf 46732801187861) (lf 46732801187861)) (lf 12148048020) (lf 9298154428528259072156) (lf 3195197)) (node (lf 4228112407) (lf 106115691405495) (lf 1925291) (lf 3449251)) (node (lf 99517413531813) (lf 876621) (lf 7986667575) (lf 126454038577176))) (node (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 123709622509769) (lf 3260687)) (node (node (lf 47832447049751) (lf 131955623329876) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 9371954918370892693662) (lf 3457353)) (node (lf 53328528793625) (lf 9371810785588483047582) (lf 132507057627309) (lf 10200743943)) (node (lf 127005875298467) (lf 6241755205) (lf 17181941980) (lf 117658213859356))) (node (node (node (lf 1433735) (lf 138550948364346) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 104576584825608357357961242) (lf 3391773)) (node (node (lf 119307280507029) (lf 16644882534) (lf 119307280507029) (lf 119307280507029)) (lf 8389091381) (lf 9445746396616225063072) (lf 3424599)) (node (lf 123705863938201) (lf 581699) (lf 140203907735727) (lf 1105987)) (node (lf 92919873962120) (lf 1695943) (lf 140203706269886) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 131952938975276) (lf 2483101701) (lf 2483101701)) (lf 1053937981860438178) (lf 6107619411) (lf 141303419248833)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 121510733455517) (lf 3424565)) (node (lf 121506840682637) (lf 35738356211743) (lf 925769) (lf 3391851)) (node (lf 29139809902627) (lf 5436416071) (lf 1007735) (lf 94568200896536))) (node (node (node (lf 40133315338245) (lf 16644472884) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 12618104419007622332438) (lf 3514795)) (node (node (lf 117110136316053) (lf 15436734566) (lf 117110136316053) (lf 117110136316053)) (lf 65425170161703) (lf 53332690001951) (lf 3277119)) (node (lf 12819112095) (lf 106115691372719) (lf 8389501035) (lf 3391869)) (node (lf 1368103) (lf 1695949) (lf 2040024) (lf 139648178307096))) (node (node (node (lf 112711552966797) (lf 139650191573046) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 136903762043033) (lf 3227927)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 104466155389082) (lf 53332689952801) (lf 3260747)) (node (lf 53328528777241) (lf 4362592289) (lf 1080994218401956012) (lf 11274616839)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 69826975096895) (lf 16644276252))) (node (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 122060556427418) (lf 3522851)) (node (node (lf 972861642219094152) (lf 138554572243056) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362510381) (lf 15705358498) (lf 3391835)) (node (lf 123708011454617) (lf 5704851525) (lf 9372022478413690945710) (lf 1695879)) (node (lf 25841543503907) (lf 53331750395977) (lf 141304359002305) (lf 131952670539816))))) (node (node (node (node (node (lf 155653) (lf 100067101294636) (lf 155653) (lf 155653)) (lf 10994520702001000833058) (lf 101553901283135817486237712) (lf 141304358904001)) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (lf 132503030833297) (lf 68725987057749) (lf 3457321)) (node (lf 10404369013426501148690) (lf 8389140509) (lf 195720318058532) (lf 3440993)) (node (lf 1335331) (lf 14228750533) (lf 62129856716849) (lf 15033491552))) (node (node (node (lf 73735) (lf 102266661453876) (lf 73735) (lf 73735)) (lf 130304007577771) (lf 1531274456545771540) (lf 3187075)) (node (node (lf 15944596496389) (lf 117661166649416) (lf 15944596496389) (lf 15944596496389)) (lf 3959840803) (lf 123709890863261) (lf 3408183)) (node (lf 990878240020267148) (lf 34638576148511) (lf 7449960491) (lf 3309935)) (node (lf 3557105701) (lf 7969930299079227113608) (lf 679987) (lf 10201096216))) (node (node (node (lf 79791760605864921497911300) (lf 12214362166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91277957943850287122169894) (lf 122060287959190) (lf 3227913)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 140202833862871) (lf 3473729)) (node (lf 12819095703) (lf 105015911309487) (lf 68727060930637) (lf 3359103)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 8523833435) (lf 102265050841116))) (node (node (node (lf 647199) (lf 13893058618) (lf 647199) (lf 647199)) (lf 62125695672337) (lf 136904298930377) (lf 3424537)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 104466155389082) (lf 141302345490653) (lf 3375445)) (node (lf 87045020344130017658339344) (lf 106115624206496) (lf 69826572574823) (lf 12080701492)) (node (lf 3288670247) (lf 14832738445) (lf 14093884496544365527102) (lf 100066832859176)))) (node (node (node (node (lf 548883) (lf 109962706092076) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 132505178546321) (lf 141304224751809)) (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 68725718556749) (lf 3309867)) (node (lf 1286173) (lf 8388976669) (lf 130857387475110) (lf 3391845)) (node (lf 11208532131) (lf 98531217785703672605851654) (lf 141303419363505) (lf 2031623))) (node (node (node (lf 1122439) (lf 12080242740) (lf 1122439) (lf 1122439)) (lf 1062946280693907620) (lf 120960776315076) (lf 3285391)) (node (node (lf 46730922074117) (lf 16644636744) (lf 46730922074117) (lf 46730922074117)) (lf 12148048020) (lf 139103053717661) (lf 3359035)) (node (lf 4228128799) (lf 69823216672815) (lf 15906726059) (lf 3359091)) (node (lf 95119098552483) (lf 972891882211803272) (lf 8523800631) (lf 116558433779736))) (node (node (node (lf 110512261243017) (lf 116560447045686) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 119311441764553) (lf 3162383)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 12752183446) (lf 140202699579551) (lf 3227975)) (node (lf 1318945) (lf 140200551866527) (lf 139104127639725) (lf 3473791)) (node (lf 100617059377319) (lf 6241787981) (lf 1711436586065690716) (lf 10469629980))) (node (node (node (lf 1302673) (lf 126456320278586) (lf 1302673) (lf 1302673)) (lf 91882494582086001678942224) (lf 9150593986187843240136) (lf 3195163)) (node (node (lf 1261025489527685128) (lf 138553498501216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8389140539) (lf 9445746397716005191840) (lf 3539285)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 69826438291503) (lf 12483354682)) (node (lf 792726454291169416) (lf 778319) (lf 140754603065566) (lf 109962437656616)))) (node (node (node (node (lf 1327238) (lf 117659287601196) (lf 1327238) (lf 1327238)) (lf 102816082649251) (lf 5839167571) (lf 141303956250849)) (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497287824) (lf 139103322218715) (lf 3309873)) (node (lf 121506572230805) (lf 35738356244535) (lf 7584145481) (lf 3539301)) (node (lf 1368227) (lf 1035945575865442438) (lf 1085498367919390896) (lf 17046757502))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1761367) (lf 3416479)) (node (node (lf 46732801122309) (lf 14228774996) (lf 46732801122309) (lf 46732801122309)) (lf 12148048020) (lf 1826911) (lf 3277117)) (node (lf 6375596055) (lf 106115691405487) (lf 1941613) (lf 3187075)) (node (lf 94569275629730) (lf 745551) (lf 17181909208) (lf 131951596797976))) (node (node (node (lf 9887797112474236461060) (lf 131953610063926) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 136904298930391) (lf 3293455)) (node (node (lf 84022336846697872777953286) (lf 16644735060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1531963) (lf 1843297) (lf 3162443)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 139104127393965) (lf 10201653272)) (node (lf 127005875364007) (lf 7315497029) (lf 140754468831452) (lf 123155772080156))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 14967087323) (lf 3440925)) (node (node (lf 88520954929289) (lf 138553901154406) (lf 88520954929289) (lf 88520954929289)) (lf 3959791645) (lf 1925351) (lf 3490135)) (node (lf 106113677893777) (lf 680003) (lf 140203773485287) (lf 13422362631)) (node (lf 96768366002312) (lf 1827023) (lf 141304359002361) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 16644407340) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 1744981) (lf 9482770506747171569856)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 139103053766813) (lf 3473717)) (node (lf 121506572181645) (lf 69823350956087) (lf 925737) (lf 3441003)) (node (lf 3020202019) (lf 44535120437257) (lf 974931) (lf 98966247473176))) (node (node (node (lf 22541666164741) (lf 138550545711156) (lf 22541666164741) (lf 22541666164741)) (lf 4228243499) (lf 12618104422856248573974) (lf 3522821)) (node (node (lf 117110136348821) (lf 16107044943) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 69825498701855) (lf 3350935)) (node (lf 14966595743) (lf 106115691372703) (lf 7315742765) (lf 3416479)) (node (lf 30239321546787) (lf 1794253) (lf 17181909208) (lf 92369446043676))) (node (node (node (lf 112161729937549) (lf 105565599039546) (lf 112161729937549) (lf 112161729937549)) (lf 35737416622121) (lf 136904298930389) (lf 3277079)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 12752216234) (lf 1585320401457348688) (lf 3342667)) (node (lf 53330676293661) (lf 1441187619047604256) (lf 1135037413930401964) (lf 11275395112)) (node (lf 1384489) (lf 14832738501) (lf 69826438225983) (lf 138548935098396))) (node (node (node (lf 1140957193) (lf 13893107776) (lf 1140957193) (lf 1140957193)) (lf 97318390276241) (lf 1810525) (lf 3309861)) (node (node (lf 972865490711134344) (lf 139654083887216) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362510365) (lf 892997) (lf 3277149)) (node (lf 123708011454609) (lf 5704884293) (lf 1974385) (lf 14227767303)) (node (lf 58827026571307) (lf 62128917192781) (lf 141304358969585) (lf 16644374568))))) (node (node (node (node (node (lf 548869) (lf 102266124582956) (lf 548869) (lf 548869)) (lf 10994736874783114616866) (lf 132505178579145) (lf 141304358772929)) (node (node (lf 5436088337) (lf 131954281152576) (lf 5436088337) (lf 5436088337)) (lf 106114751733905) (lf 53332555767837) (lf 3195179)) (node (lf 102815008792731) (lf 3557138461) (lf 1892455) (lf 3490145)) (node (lf 2617548835) (lf 1630279) (lf 62129722499121) (lf 15436144742))) (node (node (node (lf 188423) (lf 105565196386356) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 1531270608053633044) (lf 3195139)) (node (node (lf 29139004497941) (lf 123158724870216) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 139103322218653) (lf 3424567)) (node (lf 990879889489035404) (lf 69823216705591) (lf 13355992209000642732074) (lf 3342703)) (node (lf 3557138469) (lf 936859236700815496) (lf 1666398940255895602) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 109963377180726) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 118761685827734) (lf 3326217)) (node (node (lf 17044108140563) (lf 16913129596) (lf 17044108140563) (lf 17044108140563)) (lf 105015642742935) (lf 123710025162911) (lf 3506497)) (node (lf 14966579351) (lf 105015911309471) (lf 8389501005) (lf 3383707)) (node (lf 96218610196643) (lf 128657491869900) (lf 8523833403) (lf 105563585773596))) (node (node (node (lf 647215) (lf 116560715481146) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 123709622395033) (lf 3473689)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 4362559541) (lf 123709890896033) (lf 3391829)) (node (lf 88521357631641) (lf 140750441922736) (lf 69826572574767) (lf 12214255623)) (node (lf 2751766537) (lf 15906480269) (lf 14093884494345342271550) (lf 102265856147496)))) (node (node (node (node (lf 548899) (lf 11543371820) (lf 548899) (lf 548899)) (lf 102815948431523) (lf 8265082710607389065360) (lf 141304224686305)) (node (node (lf 11879456905) (lf 13422362691) (lf 11879456905) (lf 11879456905)) (lf 7084346957107568115856) (lf 68725718556701) (lf 3391789)) (node (lf 85837127537679366701088780) (lf 11658900736126495326236) (lf 925799) (lf 3424613)) (node (lf 11476967587) (lf 127008023060679) (lf 141303419347121) (lf 2031751))) (node (node (node (lf 1237127) (lf 13893009460) (lf 1237127) (lf 1237127)) (lf 1062946280693907596) (lf 990910679573102740) (lf 3293443)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 1482916) (lf 139103053652125) (lf 3391803)) (node (lf 6375612447) (lf 69823216672799) (lf 1958123) (lf 3391859)) (node (lf 99517145063587) (lf 647245) (lf 7986798679) (lf 117657945423896))) (node (node (node (lf 756688309946753158) (lf 117659958689846) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819226795) (lf 136903762043093) (lf 3211535)) (node (node (lf 47832447000599) (lf 123159530176596) (lf 47832447000599) (lf 47832447000599)) (lf 12282282134) (lf 8265145767599913156766) (lf 3342663)) (node (lf 18144022470681) (lf 140200551833775) (lf 139104396091597) (lf 3506559)) (node (lf 127005875314855) (lf 7315529805) (lf 140754468831452) (lf 13892812828))) (node (node (node (lf 1433745) (lf 131953878499386) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 8265118743802991411352) (lf 3244315)) (node (node (lf 1261025489527668744) (lf 139653010145376) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959857197) (lf 9445746397716005126304) (lf 3359063)) (node (lf 88521223381137) (lf 140750441808032) (lf 110620845065368920025317422) (lf 12885426183)) (node (lf 96768366002340) (lf 909391) (lf 140754603065534) (lf 11274936360)))) (node (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (lf 129205167055019) (lf 6107603027) (lf 141303956250817)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 123709890977949) (lf 3375413)) (node (lf 88521223348365) (lf 69823350956091) (lf 7584145449) (lf 3359079)) (node (lf 1400995) (lf 1646665) (lf 1153054011731607728) (lf 85772107743256))) (node (node (node (lf 13745036271621) (lf 126455917625396) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 12618104422856248672326) (lf 3449251)) (node (node (lf 99516339658901) (lf 14362001487) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 69825498701915) (lf 3309885)) (node (lf 10805829787) (lf 106115691405471) (lf 7584194667) (lf 3219847)) (node (lf 98967322140834) (lf 876623) (lf 2097401) (lf 16644243480))) (node (node (node (lf 9887797121270329483268) (lf 16644489270) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 136903762043081) (lf 3326223)) (node (node (lf 84023517546408279781031942) (lf 138552693194836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178124557991190806554) (lf 53332690051153) (lf 3195211)) (node (lf 18143888220177) (lf 1581121) (lf 1135039063399416012) (lf 10469212167)) (node (lf 6715398561535624495238) (lf 14027432133) (lf 16980476124) (lf 126454307012636))) (node (node (node (lf 1695903) (lf 12885450816) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 14832853147) (lf 3522845)) (node (node (lf 119307280507017) (lf 139653412798566) (lf 119307280507017) (lf 119307280507017)) (lf 8389091373) (lf 1892515) (lf 3539287)) (node (lf 123708011454621) (lf 1613893) (lf 8855513644349823500462) (lf 13422878792)) (node (lf 96768365985928) (lf 1958095) (lf 141304359002353) (lf 123156577386536)))) (node (node (node (node (lf 4630814725) (lf 138550008840236) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 51132995624981) (lf 9482770506746634698944)) (node (node (lf 29138736029715) (lf 13422420040) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 139103322218709) (lf 3506485)) (node (lf 720662262378037388) (lf 69823350956079) (lf 598057) (lf 3211631)) (node (lf 3557072931) (lf 12101424440460528091144) (lf 974899) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 139650057355316) (lf 22541666230281) (lf 22541666230281)) (lf 7449468971) (lf 119311441649815) (lf 3547567)) (node (node (lf 116558702772373) (lf 16107823216) (lf 116558702772373) (lf 116558702772373)) (lf 11437512784544503578662) (lf 69825364418591) (lf 3375425)) (node (lf 10671579287) (lf 140200686117047) (lf 8389533805) (lf 3441021)) (node (lf 30239724216359) (lf 1925325) (lf 17181909208) (lf 94568469331996))) (node (node (node (lf 253969) (lf 12482797626) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 136903762026697) (lf 3326231)) (node (node (lf 819742003801809030) (lf 131955757547606) (lf 819742003801809030) (lf 819742003801809030)) (lf 12752216218) (lf 1585320401457348640) (lf 3178833)) (node (lf 53328528744465) (lf 141300197744817) (lf 1135039063399170220) (lf 11543085063)) (node (lf 26940786663461) (lf 15906480325) (lf 14093884496544902529118) (lf 139648446742556))) (node (node (node (lf 5435957261) (lf 116561118134336) (lf 5435957261) (lf 5435957261)) (lf 132503030833321) (lf 53332555817045) (lf 3211559)) (node (node (lf 1269787) (lf 16913465468) (lf 1269787) (lf 1269787)) (lf 8389140533) (lf 892965) (lf 3318163)) (node (lf 8265006124671624773784) (lf 5704818693) (lf 62129856946257) (lf 14228185172)) (node (lf 58826892337187) (lf 53331750395921) (lf 141304358969569) (lf 138549740404776))))) (node (node (node (node (node (lf 155655) (lf 105564659515436) (lf 155655) (lf 155655)) (lf 10994736881380318609451) (lf 132506252353737) (lf 141304224751857)) (node (node (lf 5436219409) (lf 16644571200) (lf 5436219409) (lf 5436219409)) (lf 132504104607913) (lf 53332555702301) (lf 3244331)) (node (lf 120409073885339) (lf 8389042221) (lf 13208400242012120989734) (lf 3514795)) (node (lf 2885984291) (lf 56630687899719) (lf 7583965233) (lf 16107044871))) (node (node (node (lf 319495) (lf 12080144436) (lf 319495) (lf 319495)) (lf 130303739125901) (lf 12544200348022960848916) (lf 3227907)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 3557187621) (lf 139103053717709) (lf 3506487)) (node (lf 1302559) (lf 69823216705583) (lf 16040960235) (lf 3457393)) (node (lf 3557072901) (lf 972888033719779464) (lf 8523800679) (lf 10201194520))) (node (node (node (lf 110511187435657) (lf 12214460470) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 999917878962077846) (lf 3178765)) (node (node (lf 30238247673875) (lf 17046683727) (lf 30238247673875) (lf 30238247673875)) (lf 104465886920854) (lf 140202833862815) (lf 3522881)) (node (lf 14966841503) (lf 140200551866551) (lf 139104396091627) (lf 3408255)) (node (lf 100616656707747) (lf 1679437) (lf 8255266875) (lf 10469531676))) (node (node (node (lf 9961593105864873607174) (lf 117660227125306) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 136904298930329) (lf 3490073)) (node (node (lf 1261025489527685140) (lf 131956428636256) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4362559533) (lf 9445746397716005191888) (lf 3424597)) (node (lf 106113677910173) (lf 140750441922720) (lf 69826438324327) (lf 12214919222)) (node (lf 3288670217) (lf 663631) (lf 141304358887615) (lf 105564391079976)))) (node (node (node (node (lf 9518817198302440767492) (lf 13892943916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 8855378520966094717072) (lf 141304224686273)) (node (node (lf 14026940553) (lf 14227767363) (lf 14026940553) (lf 14026940553)) (lf 8855234388183685070992) (lf 105181121517887267174711324) (lf 3457327)) (node (lf 88521223397525) (lf 11658900732827557789724) (lf 843849) (lf 3457381)) (node (lf 1351843) (lf 963883583378350214) (lf 1153054011731837136) (lf 16912449543))) (node (node (node (lf 1368199) (lf 116560312827956) (lf 1368199) (lf 1368199)) (lf 1062944631225090188) (lf 120960776315028) (lf 3326211)) (node (node (lf 46731190509573) (lf 139651399532616) (lf 46731190509573) (lf 46731190509573)) (lf 1482900) (lf 8265136760400524181660) (lf 3506491)) (node (lf 2080595991) (lf 96111964126363120197550110) (lf 16040943787) (lf 3252619)) (node (lf 99517413499043) (lf 630851) (lf 7986798647) (lf 123155503644696))) (node (node (node (lf 900803498022609030) (lf 123157516910646) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040452267) (lf 119311441764505) (lf 3244303)) (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 9371954918371161129118) (lf 3424585)) (node (lf 35736342749209) (lf 140200551833759) (lf 139104396091565) (lf 3539327)) (node (lf 100617059360931) (lf 5436448781) (lf 17181941996) (lf 116558702215196))) (node (node (node (lf 1302663) (lf 16644522042) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 9150593986187708924056) (lf 3277083)) (node (node (lf 84122774184073) (lf 131956831289446) (lf 84122774184073) (lf 84122774184073)) (lf 3959857181) (lf 9445746397715736690848) (lf 3408215)) (node (lf 106113677893785) (lf 565315) (lf 132507192058031) (lf 12886007872)) (node (lf 792726454291169416) (lf 1712335) (lf 140754602934462) (lf 13892911144)))) (node (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (lf 129205167022243) (lf 5704933395) (lf 141303956119745)) (node (node (lf 1812111379) (lf 2031683) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 139103053766869) (lf 3391797)) (node (lf 121506840682645) (lf 35738356211759) (lf 6912811049) (lf 3359083)) (node (lf 1351717) (lf 44535120453701) (lf 1153054011597390000) (lf 92369177608216))) (node (node (node (lf 22541129293829) (lf 131953475846196) (lf 22541129293829) (lf 22541129293829)) (lf 4228259887) (lf 12618104422856248672278) (lf 3482023)) (node (node (lf 117108525703317) (lf 15435874383) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 69825498701911) (lf 3326269)) (node (lf 10805829783) (lf 140200686117051) (lf 68727060930667) (lf 3375485)) (node (lf 98967590576290) (lf 12175328519692063703106) (lf 17181909208) (lf 138548666662936))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 119311441666201) (lf 3211543)) (node (node (lf 100615985504407) (lf 139652204838996) (lf 100615985504407) (lf 100615985504407)) (lf 105015911211163) (lf 53332690051105) (lf 3244363)) (node (lf 35736342732825) (lf 4362592305) (lf 1135039063399415980) (lf 10470088732)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 2089087) (lf 131951865233436))) (node (node (node (lf 927837191354318982) (lf 109964048269376) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607919) (lf 14967070875) (lf 3178785)) (node (node (lf 720660063086346376) (lf 16644964464) (lf 720660063086346376) (lf 720660063086346376)) (lf 8389091357) (lf 1925283) (lf 3359067)) (node (lf 106113677861009) (lf 46734412161093) (lf 9372026984762365821102) (lf 1105999)) (node (lf 1400875) (lf 1712209) (lf 141304359002337) (lf 126455112319016)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139649520484396) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 90673421184014633310388236) (lf 51132995510293) (lf 9482770504547611443392)) (node (node (lf 46730922074131) (lf 13893173320) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 123709890928797) (lf 3522869)) (node (lf 990879889489084564) (lf 69823350956063) (lf 7583899689) (lf 3244399)) (node (lf 29140078370853) (lf 119311039013001) (lf 1007699) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 122060287959238) (lf 3178761)) (node (node (lf 116560313385109) (lf 2031695) (lf 116560313385109) (lf 116560313385109)) (lf 11437512784544503578646) (lf 123710025195735) (lf 3408193)) (node (lf 12819095707) (lf 140200686117039) (lf 7584194637) (lf 3506557)) (node (lf 56628540153895) (lf 1794255) (lf 8523849851) (lf 98966515908636))) (node (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 119311307448473) (lf 3375385)) (node (node (lf 963857191877664902) (lf 16644751446) (lf 963857191877664902) (lf 963857191877664902)) (lf 104466155389082) (lf 1585320401457250336) (lf 3211601)) (node (lf 53330676293657) (lf 141300197744801) (lf 1957999) (lf 11543830572)) (node (lf 22542605918217) (lf 13758931085) (lf 14093884496544902529086) (lf 94569274638376))) (node (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 53332555816989) (lf 3309863)) (node (node (lf 10404224882845128286226) (lf 17047683198) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362444829) (lf 565285) (lf 3375457)) (node (lf 8265006124671624741008) (lf 117111747322053) (lf 7584211025) (lf 14362001415)) (node (lf 58827831877675) (lf 62128917192777) (lf 141304358969537) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26cc23489ce93ab28243e4436186b60b941b04639848a030c041807f007200d400c8017003600cc4ea863893c30cfc1a08076935f07cc0c581f4931f120c27046e98c1616d231cc9cb0f4a1e843cd87b5074e1eac4d782a90d3a18e43748a15131d26be14a829713c1263e4c785bb0f6e185c3d78483135e0aa4178829513c31e7c3ce8331059526be4d786969397278445587d9110e1e3441c816f01f626344bf80130dd218e434e82a9052a0a5c42a886f0662272a4f0c9a90eea21dc41487c902de03ec23084591142228c0098413084a1ba431c869d05520a544e0884493ab00e44ea882913c222aa069c46101a5278601a80390f4a09143e480c300f200cc4f0803500721e9400b801b08c2116445088a30826000c4f2c937084927863ba889f01f60594009807713c20be440549d5806a27543cd89e50f6928662f985b293cb00d44f28035002e006c001869d0c721ba450a85b8942f0bf43db4a1588aa109420987ac9427117c069c0b701f1000e122803500ba006400b800300020aa4172829501a603fa508c3470595283e17c82fd1039275612280c30066282c4ea4a0d895610ba505c45f01f202dc504c9a90fb1275612280fd0186020403f8079002e006c01989d488cb13dc1e2417188ca05c407d49d593aa26342dc88d2940f20e4502c2fd11f90936126807693ab2754234897f10721b9431986bf06b60b9418882dd10dd27564ea80fb07aa00c42dc87d910720594009807713c2280e17c881a848b00dc1228a0180721fac01a89ab93561e5a4ffc1af055919c639d867093fb17ec2d9436186220b743cf4245806a09141b0879b0ea600cc48781f113f7064c00945cd88f617324fcc27d0a9e165a4fbc3dd07b617324fac463132127ce23389909347153c2e640d39346034a122c24506c30bec1b049f187060e8a4f7c90f05610b8e10682e293db0e3422249e993c2004a4bfc9a712f509160618039006625fc12289e9122220a24f4c9a9107206c40f881f504fa23dc00981c913cf1434478437f86fe0f524bfc0310ec61dd43c6897f08d20f52122c03300f200e41b089e706aa27a4405882911560c2c456890f03e2091414889eb8c0e16d24f4c36113520bfc40d49e783e607d4017896a86c300d41b087a113ce09e4019875303e625ac0fa49e7806a0d8438783050f3127961d387aa93c71d4c4a843a788ba16e21b0c36100720e9c43b49e1835609b40e281ea874f26a4443437f87520e9c1bf841093bf0a5415449dd88c2263a4edc17908ce03ea4ecc33d0bd9275e0e3801293ab0ee41f783f107060e9219ac33500ed274e23489cd818203e21b0c033139a0d824e8c839139f1e344a849cd84f207d40f981ab005e004a4dfc1cb137d272e0e382c693931c1c39f49b3854a26ca4e3c247138b04e403b49c3802627060e382cc937f0ce416349bd860a20e24ddc273039607ca4dcc3ef07e20ea24dac469131d19d631e867486c300e41b0880b060a26ce3ba895110510d86061807900660d844da875f101e201c40d8469136526de1398076936b1d7c4a84361818601e40198361060a20944da81b68e171cec38549b58ec620b4139807702d203ec2348838936703ec0b4807704e606de0fa81f3031606da4d8c1ad05590d864a8802f0ede0d843c649af8c661c0427043d587520e9c1ea8382935b18d438149ab8ff626a623485b8934f104c21249a58a9e173a4d1c6570cd71cd4335468d8e761a321b0c36103e526863c480128b7b1e34009436188d216f41b080fa933f13844abc9570dc926760d882b09337266c13c827d1109266e4038287103126663b18012932f1d7c00946858e6a1a12387c75312a21e6a31bc6370e1e140a4cac4690b79264e30385bc932318242de498f8c1616f24c6c46908be234a4c5c77d116601da4c4c76f00251c36398870c930f1dac00946898e421a224c2c46502f203ea4c1c6350dce10a24c0c28703e525fe05c845f01f125f6412883b0c1620e24bdc46908ae237a4bcc2870b2925de2ee89758e861bfa4b9c3db070125c622685b692df004c4b6c18f055925ae0c5801292d30c942f0496781ce1a8635087450cbd259603383b70c9a1cd436a496385920b340a180de92c3116c4afc49f085d257625585d092b71b14382c7070e09256623085b892af1cec380495581720aba354c63d0d51254e242815b09b91d0e3a2874292a3243c156494f85b60654009494d827a03724a5c10708f1252625b84dc928f12ac2ea49458e921a9639886a492870734164850b09e609542bb4941886e24fe3a4893d8e621bc234fc63d0d3d24ee34b89398e76198249bc9210d3924d639585a49267019c021864b0e6618fa498c10505b924be05d82b2925b0834009492b80ae08c232ac0670c621952494c28106d1249e04d82ae924b104c2d2492388b2228a490c6390dd11ce639d8738923f11842db47158e8a1c5248ec6bd12371d1435049198e621b02314c00f00ce189439a864c8c4f003c3148626922f1ca438746c78c7a1b1a48ac73b0dc91a6631a86988c5f003c318862e92271cec34b469180ce09ac32587330d2124460d882ac85af0b5c116490f835a004a486c85f10ca242e1bc8420831b063400949098b62033421c4907893612b41e2490581a212e418c84370b460afa243c3fb090e1382481c2e71035) (q (ReplayFast.packedGroup 6 0x181426184ea959b104c06684368d73196c328c65100cd060600781810cad0cbe35c832e8c4b189400746ab8e8a1aaa4e3c091138d24d626085ee84e30a0c13880768dab1d1449a43b7876e15b436a87350e392b2e259843e81b7036c1654ac988e617ba1a7c76f069d0cd6017802d0669242e016802f058d1b960dc81f28cef1cec372890a872f136c1cb843482c7019c0b1864b0e6619da563c06d00d60d4a562c30905e21f0a223c38d088d1c8629e85ca8d731ae403346518e421942561c2f1107d2b0614a8a2c957f11d416e4abd90d221cc25b8866924b0c441b4472b8e8a1cac49244b1821612c255dc21105b52ae627f8428956f104c2114ab58f0a004a559c04915520b22558c5950b2e0f8429383c4955f11cc21f4aad818610da555c21705c12aa619d833900ed2a9e01780310a152a9619b82dd06d204145104aa3898610fa550c285136d0d3e4eb82c8869b0d341a78076953f036407d4095808a025254ec3f507de165254dc41308712a66165802d00252a5e16481cb00ee035c1654a9581b22a4e0e682cc9523030c2598442951f14bc10c4a8d835608341144a8b809207ca544c73d0b952a1e2df85e0950b015c0b681248c431ccc310800e950708d415e4a81809607ca321c72f0c850eae234804b075526b626e86f1935a1bc253fc8f50b5e216253ec8e30b62216253dc27906c929e617e888a8db71b6c1db4a77852a0b0253ac2e510e5271616682cb04a22712539c70309c129c6019819703d529be241842294db167c2114a6b8192031c3144a698346277a533c2a90b46108a224c4b30891299630b8a6388a616da530c1c712c5297e06685b1057d0b6608282d8939309fc13780768cc7198c398870314a5199e4e486668cd31cc4331463d8c7a19a2326c64d00cd297605d82ae94b707341644a59814e28f252bc95b09c1295630488ec94a70ffc2704a5188f610a236bc6d7076d267e4cf8a428d071a0c3948664927324e43724a4f81b21112526c4d701cd292e0af80e6949311642dc4a47890a290a522c379134d290e1bc842894830c441644a3f88b216da51ec159147701040764a3988ce16da51bc60b0ba528d6056842481e703cc0f546d9838e0b22315c3b70c561b62519c0c313d928c63838666923324643314a2f842208ba516c5af037e0af2515c6150b691bb63a286ec94530cc416e46b98ca21c8435c4a278276024403b427584ea01da512c757144713d40094a21851609dc03b4a1f8a8e28762a683c48da70e3421f42498122092403b46238c461b4c1db44cf8ac612dc2f141818e6a18920bec17d00d6060223bc08100fe0d6a0a0c14108ee133a2f2c413086d178e2f285990bc5286e2ce85a10bc128560d1883884a7094c12481f294271cf4373c7310dcd282e2d58325057d280618187ba93d3083416d4633806e01dc0b8c105068a0b7201bc20b0c65000e01b8003140100d61398363002f09440f94003806a000c0198079002e05c43da47a98a661752387c5f90b9d0d861c6844882e31e8438787530f521ba43db8309060e0bc43ca87990f3e09e4126817106c60b640b3820b00ed005e01a80030066005c00c807900fe02041b0870e93a71b541db4697817628321b0c7a90ea60bec3ca82e505f21e7c3cc817106c118ce1a182da86c31d4c3d482e105ba0d8410586bf00ee18cc1a2869713be1e720b8c10502e127362f985d093971dbc4a849bd91d60c0440a4985907e0bb4401497f8dd61a7c4ef492d898617ba44fc1ab03d519ce08282e08c7308341704635816e2832318c34505950d2632e83b70c621b6a19ac331058d09361998334838b12dc2f04135925a0b6a01cc135007105c64f4807680730b741708139049900561368076800700e400a8002829302d415740d3861623f200ac9b31352273a001c0c3010601fc01c80790032005c00d80330006042c0a48015105222ac06988a10eea227c17e82e505f222b442f880b038a119c22c88a51146104c21286e50c661c0427084df08f612dc2e885f3115d0056019801b002e006401c8003021600540a4416584260b6a0a4c0c31395005600180c30066284c019801b002e01e403f80c3000600540b888e910721e34460808311a60b9417c886f103607144bd897f0dca18cc38084df096612dc47f834900ee04140b2834b02910d2610582e386920b6a0e2c0fb01f2059408a80770026084c13681ab0451005623480f9016e005401883d4802b11a407d8165137201dc00981c5031e07c2001c03900f2000c00a424583960d0c163401590521f2445582fb10ee1dd444f82ef06120c1442f88ad1016182c13c836d06ca05a419980768007000c061807f007201e400c80170036005401982451396030c171845f01f626a4460878d110e004c0b4807704e607140f581ab137a206a171c0c305c6234c443898511d2121408686730c6a1b9c4bf89cc85c7030c4e94245818600cc1228a0b13a61f62122c2fb135220e2001c033006e030c31c80390fd600d43cb80030fc209143dd80b50ff611a407c4003806e18e43fd8037006a18e43cb80390fd611a412287bb0eb603f4061808100fe00cc07d816f00261f9c00186970c661afc1ad82f905ca0c443ef82e30fc9275625285d08c7300d44ea89e30c7128263be895093ab00cc01c80c3048a18e44ea80b501f2) (ReplayFast.packedGroup 6 0x2c9e31686cb07152c963db88d5015a21c414e81a305522c9452688e0964b2c1c5914a4d819a104c34a869d0dda28c44908a4c95b32c1c56c4a4d8e6a29342114b21815a0a741928b2114be28b450588e111e6030c5178b238a3a22b2590c6a3163f244c58ec1a305512c6e41d896d0e612c4e47e8889053a17fc48083250c2a23e42e2861711d616ac58986a50e92178425b88e115df147c57785b89627297c5168a0b11c223cc0618a2f15b3147c4564ad3812e2b4c56c886e95a7025c5698b12963317e42e84b13962617424e9c9d30551081603386510d1619bc102810105a92c5e25a84bb12c92c5601e815d01d92c4e443860f1623146c47b4ae389ea23c2569c09715a62b8a587c99311cd2b3e2298ace943b203c50e8818961b105c2114ad395a60c942e88af18c1617cc4454ad395a61742570c45510ed2b4e14e860b15c217cc3038885111616ac2e28ad30d4a1d2428f85e10bbe21dc25984b70ac621fc578888295a7297c5168a0b10fe220c0618a2f0a3e21da481c48109c1025e04b886f05ca025c437890315ce025e04b8ad305ca21c2569c2e515a5025e04b887110761d7e3af82e710392c2e01983d4961323844568b0788aa16ca291c8f309ea1cc211ec5c50bbe0b5411e852300ce1c8c2b6475f93fe1cc20a0c51b11f1025e0a0875f012e2b4e3cf85d10c1217cc303886910e621b40af85ab0636099c1ad86bd12361d0c28a851f10d6217c5698a1b09662af4578c4550da5025e04b8af10f35025e04b85d0960b27fc3834b03906e2bde4ff89a095eb27fc399418393fe1ca204bc6070be6182410d8af506261a8c353891b0d4a1ab451886bd0e92025c4768af711f5025e189829d021616ac2e285df0bc20fb4580815f097612d41ad826504b6099c3c380670ca21a2c337809705aa148c10281831341025e0808097018e039a580c51b11cd2bd630385f315ea2bfe28d88fa95eb0c4c14e8a2d14be282c06186070a362bd257dc3fb12c92bd646e88ef145e2bae28e88a895b7147c450475f95d6050656d81410ebe20143cf8af5063627344394af584be174430485f30c0e21a4439886d02be16ac1ad86bd12361d0c28a851f10d6217c22a8ad3157a286a3afc75f05ce1e623afc14106260a742e886090be6181c57c86bd1236297c3af8afb05ce202c28f88188ebf238c47d84550a3e22ba0a0caf502821d7c173876a95fb065c1564af58f320b9c3cf41418ba218242f9860702822014434887310da097c0af85ab06360d6c35e891b0e861454435851f10be2b4c50d84b30da62af2569ca5f057e2b4c4334a33883e13820a0c2b5053a0c4c57c86bd0d82246c3348a5f145a2bd457d88e311da23d40af838d1466026c08f894d0282110257dc313053a28b452f8a0b01860b9c4098a2f102d2bd61898af90d7a246c57a88af0a3e23ea57cc2e7102a206457bc15f04ce0d6a57ac313053a282c52f80c315ea0b9c4094af5888a0e4427a86f28cc70564242866314b12bce19285ab053a282c56e82bc95e327fc3974aef88aa22b2575caeb10462bb64ff898695d70ba43df8ae993fe1c6a573c83915cb27fc2de4a339466039a548ca9109b92b8e56a87a095bb06f456e4adf862217ba56dcad715b62b7a570c60b0c12220256fc81b103a2b544034adb95b621bc17987d895b72b641798ada95bb06ec4824adb8f8a2b543ed4ad990b62b544384a738cd229ca56bcad70f7a0b9c3e14ad785d20bfc4024ad58c161742569c0c3145d2b462d582bc959b1fb43f4862881c304f40704ab187e21be43144aa58356071c16682c901ae0d0c03b804504f607aa4e9c9130d451df614c829b0c4d0b6616c80768ef30a5415f4757852a0af23a2c22d0a920f1239dc603154900e603780388e6b16c456647338f06004a398c79100251cbe3a980128e5b1d9c00947298efa004a393c78100251c6e3ab80128e331e4c00947178eb6004a383c77500251bf63bc83c48df31ddc00946f78042004a379c03100250fc63b8801287270fc41c9438f87e20e3a1c8c3f107211aee3bc801287170fa41c5438987d20e221c5c37107150e261b883888d6f1aec35b46818d761a0232ec6bb0cb9192635d86488c8b1aec32240678dfa019a007c6fd001d196639786588d971cbc36546c98e6a274a312c7350c491ac639a86b08c771ccc31d41898d92062200fc6c9003d1b3e39886ce8b4b1cec2d2464f8e76193a325c73b0c951ab639d86ac8da31c1c37942438e52090a347c7290e4d19e639486d08ca71d1432944718e8a11c22d2c72d0b49149638d85248ca71c5c292464f8e321492238c6f708e1192e37c847084871a3c12141898cf20622033c65300cd18ee32580668c5b193c033401f8c76007a007c62d001d29ae54e8ab0920b009453543b78b62241203ac3ed076d00e603a80389267008c4994a2f88aa27b2513c54b145d282e14e8a0a8387009c0e1440387ce100a2b6c3ed0ad9010e0118042871700a41c5438980520e2206ac02501a909261fa824887e70fcc513404d80560132027c02b009d103e1f7840e881b0fbc206441187de104206fc02d01bd038601680e081bb00b406e41d7805e075a2bac3f50ae9075601781d483b300bc0ec457787ea15da266c3f3099913461f984d08af30fd42bc4a8f849e2a3a0a0c3f302812536016894c959f))) (q (q (ReplayFast.packedGroup 6 0x2ec4569874f0e9a0e2c36387050d96304c26f84010c592f1e2da86070a3221b2519c35b178e1622367c15f07fe09a401f835b0d821b1433486cf0e0a03b4519839c981f12041bb8b7512af255c21046cd87fe217c22a88670b52117443284690f3e0fec200876910ba21843768743182e179406586cd0716158c2678bb1063a2ce62e08c0e8d9b1b343658655167215942f14c1788aa117443388650b523056209843498270c7412e835a9823158c0df85e30b822c5a607c5c312c91ac632686b1061d303624b842e95f7100457d4c0b819a302652f85a3086d28f60528a3c980f10dc2cf81c4980b0e1421d4c038b46166c29f495b92b60d6a600c4970ba12ffe22e85b297fb24e45254bfb87c217425fcc91508452fde0af835a97eb2fbc55b4bf3867e15d25f8c60b0b9d2fbe23d85d097db0ab44114beb87fe267e053899e973b24dc521499f82b212144cf49b797d22e745548167136e0d925f4c173141b0a141b646b5889a2832186c6b506192f9e4328be588c21e7a486c91512192f8e2098423086a24543774be1815a29345344bdf8c1216d25eec9210d4d2f6e2a583c497b3108c5ebc93901cd2436209841b12192f563048a6297a7064c2dc81ed03e21174046804e97a30564073491d945a24741ad4bcf893a18242e84bcd8a4e173a5e5c1ad130d25ce4b9842e93ef27dc1c04bc985fa0bac4114aed85d62bb2060c0fb01f205b40604bc78d1e1b0a5cfc75f05ca20ea5cac85b172a0bd45cf8806978b113421f4bbf84962efa4f2c0a913ca03b43308913122a0aa400e8a349787069c15449e58032006c4f24bc193d21cc25d3ca5f174e1cd25dfc191043109d61448274977b184c2d949e593ca0aa25ddc2fb11112a4651887051521028e01d80a301d92ee614f82a10c492ede4d68734976b19a43814aed85fa0c044118aed10092ece30a8bac976316a425b85dc975f10a45a6837712c92eb6140836c975724e40744ba98c26101c23184f0974f1b44353497792ee136a5d2c4130906172c39b873d0e7e1bb4373870508460394056883c882f120c20b85ca974710040ae898e81cb120c20985a9096e29bc21b80e509b92e862ff85b4973f0ab40d78988973b2aa41b34983835e268220bc9830e7904ce20b8424825304a409984dc97370a8c2d24b99847201d25cbc7550f8e25925b3c6c917062d9c4b24b9585d60bc44124b938ad2177a2a1c36301b62722245c48b0a86172a5c8c3e707d6136a5c7c37306de10825c6cb3d16e225925aec03f01d92b761b68b5d06cd14fe15e8add057d14d629f85350a021b6c3178417013e10925c5c8c507892e2625985e0916722cc1e24b41968215344424155807a05540764b878a9e154c5c2c8bd07892e0e196832b0c992e0608580bc96ff0ab4397818b05912df623e84dc96f7009401180ea96f30f2c1e484288d6b003c35a4b7787ce0fac26f4b7587f6120426d43d188460f442124b73945a08f25b8c37306de10925b7c4b701a911c620a847d096a11c20c0c413082e060406a4b6d825604b42f04b6b87da0fac2ee43298b8a12ec19443278b8a0c9c5b3c5650bbd025e04b87fd16ce1fea5b4c7ef07892d9e3f285d10c161f9c1728b5b0fc12d9628c87ea96c714343fb4b6194161a845254b5f8742023c0264b2d8b56033425b8b2c96b70b9c3ef8b5193fe1c5a191c3150871025e04b832310ae21c447e851b11f22d4441d8a2b16b52d7619d8a2096a323e45a5861516a12d6e3af888896b3118c2dc4b57855a20740d7873096ab062c3984b518f2223141768b4510392d2e172888886470c8c4378b4b16a217425a9c5630b4e17725a8c8390a3623dc30782e5110d2d3e26f85830bc52d3620a847d08450ca619485e096970ab40c785bc95c716f42888ae29693153c2ea429380e601ac1494b3b89ea16f256dc03301d90c8e19188650f56174430586090be6181c43e88cd11ae23440af831504ce0d6c35e87431666232c1908ada86472cec1914b4781860b325a2c36d06ce0cec4e44b3f91ca2cfc46d443d887a0b325a1c0c305a12d0643d83c4967f104c58e4b3d804a008c0744b3b8ba2182c303851b10da0b944424a919522039a59cc31d063e18b259bc4030c461b7252cc0a7090a296459ac661122a290a191c3230ba12cce2e2831503892cc641683c4965f0b24166814301bd2c16582880a9607057c0ab87d295f321241e24323812e0c8c30586090be6181c28d886d110a23ec47385c5062a2c0c46e81c50e9e1b1c57c4b03910a23ec18a8b03064222a2581c8e702be20dc157809b147628c43628af996062be2596c41314962cae21b86ed0cbd2ca6128818b03ad2c9628f885e964307444c34b1d814e12142114b1b84a2075a589c5c5038910e62e281be86471e7c21c832295a7177449f8434887310e42e84acf88fa120436d44398c160b943d043238f3617443ce879f0c1618242f987a10f5e1ee42e2831506461eb42d484b70bc21d3436885e501860b2c1668251087214140eb818b055910e63ce87b103a21cba191c60706421e9428f87b2838b16a40e2432188aa16e20dfc5a70ac6177a04bc09715a623543c788c311121edc43888fd053a2c4c58d80ad1642240459288eb159e23842098b1d019a16c414e86950d3a246c3768a3114be0b0421c80e906460c840df8041007a) (ReplayFast.packedGroup 6 0x1cc261bc87d0c162352618c9890c2a2682613c02b005e07ca612c6ed0bc9307e198836497f317cc2da4b838b562e0c32684bb0bc12fce5fc84dc97db26bc0ec4be78bfe185447d4bcb838e1c9a5ddc5a9119a23543e784b7091230ca5d4c1c70e6115e62938578884f0dcc1b78426971301240fa4b2b82be28ea562c13d01bd2af62468ab692c707b404681f084a7073412982c90b72258c553c2550b1716d40e68a6513a6162c0f94963839a142c553838f08d2258a551c3091775094e2dc8a1f0b6a07344e981f304a6162c0e68a6589e60b242f38576943f073421e850a93a700ac5114987805a288a3e6c7cd078925864ab84da921b167c2ee48678c1e25e2431c8c1143d21861c6850a90bf167c5c4847890bb1bf400947c398620b0229aca6d0b9514062808535082a109223fc47f096a13723b5c28504e62aa403b82cf81ae0b3a3b4c38d15451b9606b80fa8a9b12b42a685d48d9b05cc0b380768ccf04b443745378a8e173a25ec16f06d9122e19e836706ca2c84124441988e62b245f985ea87e7020c03f84de8717168452f435387fe24ca096c12d00662f9c3f28353071620140d5898687172f9c3f2838b10e20c1c6124353871621c45f387e515da216c0fa8279100a0c1c5f6423384ae07ca0dec44d085d04b660f838b10e22f9c3f2812d04f22014183882317960ab20a6c28504e617fc4f0836707e617ba096c1bd0d9a217c0a6823310ca308c433812d107e03342d88869071621c43b4885d10c216fc25b8abd06220cac1b283630c2a052c43680eb0cbe19a437687430e0610dc5d884df0832158457d4233829a21a442f838b10e2218c3b5876910ba218424183530bfe1854439886d0b7e12f41b1814b0cce208c05680ed158a1984334816702e61ce438180770b96122c5d48ba3046614dc58b466790be0e2c4388927184e03b433385ca897b1b342ff887317ce1f941888abd10ce2b1c25e89af130d18a614a80ad13a61d5a25ec85f01c60c840274353829a21a45f387e510be1b3441f838b10e2218c3b5836506da0c440a5813906a627845f4808b0f86029c076865f0cc2246c48a8a6f0b46166c37282bc86a70c445f387e510be038c366887306a62af4036825110ce16ec0f98455009d053642f838b10e2185c0a6836d0f86052c0a78865014e12340768661122a2adc5328866829f116c592414d8c2e05d41b6412d8d9a20fc09685a30b62217c064814f10d20534075865f0dda10dc25e890d0b69053e0a884b9165603aa0a6c85f0296053c42d861706d904b6366883f10be0324314865f186e03a4075809b02a2053409688690f862e9c4b08864986f1b3441f885f019204ac07546298d9a20fc42f891b14be0c64196885b037b2e8443941bb837a06ec3144be78a222f9a618c1df01d130260af8ba989061372535c463186101362318613080e0ea4026808b011a2ea4277847314d52af61c588710b7e175c366883f10be03342d8843310d22af40e2874f0e9a1aa43688c08986b057c0e280eb0c7a1d3a619c5e112ea13725f3cbe710d530c62fe85b2985f03a4616c09f0156189260cc0bb12bd217e3cf8c191352217a612cbcb104530862fd85b4983b17f451c4c1b8622052c1b14c198a3221b42da838b183a21c2592c6170b6d10d621a84da8d9b1b342da4b21826e0b2a539ca7301d924362fe88728d9b0e2c43886cd10d2185c60c46f1863a0c7c4b246cd8de21f943668c248de30e2c43886f11836216c30a886d121a2c84612490d8c2a21b461084b70b520e2c43885bf121a1e7c2ee87470e9a2454368870501ca21941d38b24985715942b089649853104c0568a6e9643158c590886a984f0e2c29e8870984b243461084330ed6258a610c38b10e2308460e886c984711342dc4c2190ce1464190885e97f32fe4380490d921a185c60fcc1b10b524361c5887110d216e4234845908c2217c43388650906306c42d85ff0c2a2af443683ff09b6243438043978e0a0e5c21046f190e617fc60c44358de210d260ec6151831306e1c58aed10e1110e22185e905953066576885a982f249c5374c0f817610ba603c5ff0b6d2f9e27a898697cb0ffc26f496792ce1de206ec44501ba10fa569c42b070205162a985d481bb051406e49418b062bec2e085de8d4f1a9c35286d10e92301a366c1c7130d0f4616482cd0622030c4a085e2871716d42f988730c0e21b4374885b17be21a42dc8ad307a20e2c18f84bb02a62f1c26f85870d9a1af41ad4bc78dfe1c243a186c70bc616041ad43d18b6a16e45ef86070be621b41e88c1915790f465ef88690b6a181c43683fb0b721ba442d83d116ea137c432815f17c90f462da85b90c0e21b41e8886508ba305a1e8c701122a16d42dc8bdf0c0e21b44348c1910ce104c60783d110be026c234879f015a0abc4114ad38b6a16e45ef86e910b6181c2f9887310da21a425a8ad317ce1bfc5e388671833115460bc51910bd2f9e26f84db02be11f45f34bc7883216a425a85c30dda1d0c21b81c501860c4418d82cb107d2b4e25a83ff0d9a217c37f846908ba1e7c432815f16f90e2e2dc8bdf0dd2216c2da86070be621cc4368869178e217c22a8abd0a1a217c22e886508aa219c20984690f3e057c3b4885d10c22b4c36b86cb0716305c37a86ed0d8e1bfc6098afb09bd2b4e2d485c10ac2)) (q (ReplayFast.packedGroup 6 0x85402c4bdb827e01da5d9c88510ee144c44144658aa62f6a02cc05908c91d1611685510e892d8e41b81bf10692c3658685110a3623ba586cb630ff12bae28d8aea95871164234838e930b17cc424cbfb0b9d180640d85fd103d140644585fd11010d7e47f88e90c0223da159c32515a108a624b84a715f108560838638841302b45e18501055105960568422822f027c586411586660b7a02dc7671092016c0b98115049a20fc08b8c97042a215a08bc8211092016c0b98767022a093441f835f022e17441044115822e059408a822910062f4442b8c9f107d08a60b2883f05ea325c42b411582ca0454410898502ca20fc08a8821022e2f44104c2f110ad045602d876710921b340b38a21192e215c561880305660454396820904512b0e0b28ca4842b0ab4178821510410b5e2ca83d90b2105963b3884900b60594366405b80b60a041b18ac300b60a0408b87671092093402b812105ae041c2a8854915f12b0e41f811700b62f4442b8bb300b63244156405b80b60a2c651836c9253120c214405b8ece212402d883f049a2b0c16e405b9006016c647836c80b721243b38803022e28846478367027e048402d83e5125231e2647c60f18f30bd442b4ac3849a0414510836282cb059439649298c1e31e208ccc570fc5045e08c8821022e0aba120c5e10482177201ec15d007a03aa10ac2f51922200a08ec333042904664948c930232328c08b8c8f06d232ac56187671092093402b811d05ae11d41f08af8991f0a0465549298232328c649876710920bc4183883f10060a0449485490422323c1264215842a0b6a08cc1191947185442a411999261d9c42486cd022205cc08c8ac3049a085416f411999261d9c42486cd02ce28840ba884f02de1e74088814b08f6328c42580ad023214cc29a870109c20fdc2ca8255049e0b7c5614535922a1ce429a41198ece212436681671442044408c859104aa093c11682df130932ae1838802995324545334ca7850e0db208bc117194306543964117822e200c0898c9710ae0bd46504ca585ea20fa649c8570c1e324a651c4a909322be2650c2e1107d327e6488bb385e2208208bc1171766215264ec10705b9326e29582da9933126c2e84c978c1e32562e88c938b9e153424d854715f132460d7872c8cb7194432d80d4991f015c1164c8d8912056c25b8c32991731a45114c4198820ab2516ca1b1459322607586a1058530ae04581ee975f15442a48b8a96cf119c5de494187ce2502552c5ab16cd06061b981808abb004455245578aae0ef42ae4b6796d62d9a213c427175d2f4e0c78bd290bf166c42f441987861062605c3ed18552bee1f38afa8377009c0dd4c0386e6300a58bc5b118152ac637b8ab093730fac58b437f93720dfa0c0c02503012e5e3e58b96959b1d6456649c598d22712530c01114c12f7630785d0972b2bb45ca44718b8611c25cfc2eb173d28765c38a1c807301ac01c4bd981761ca25ebc0b50e5d2e1e2a58b8697a3183c4d14b89901e0f12341c8c107890e4e0188392872300c41c841e981d61a0c0f449638c0e269248cc54b0b9d23260668bd08c53246407342d991920f12111c513105101261118c8910b20a543c988c9015a0b640ac87dd0092240430583210ba231d4471847b06222adc5ee8a5e80930b640a5822306aa322442c82950f262324056848305e20c1c096881f04f20db41b18be7062209340248b8903e6065c0dc82a90c521a6429e859915110b661118c8910b202b416c8901191602b461480cd17ad0b6630583210ba2238c23d826d882603345ec42239912216414a8793119202b4445815f05fa0bec17282f912021f74096881f0642238c2d880cd149a259c52582a90622197c3308197123624541608ab7037211ec0f689630baa09b411182d899133224645c32111c5322607187930866298438c4c878d820d6a642c9b10e31320e25b8ba690df0bc4641833110dd320e183836304f2206a5c4c28517112ace59d88f081b72acc142827301b532060e385bc956707345594c7f805a00c42224501833a140262fc33118bd26ee0e68b2e871f00c41c7404f80da013c4dd40db9552036c03b4c7d86620b2263dc1cb06860b2263cc4ad0ba531de30589b698eb0d941b382730d99291e0538a4683ff07fc3294c7398d2004a50fca1f0b71050e16681430591024e2c8859507b2024c20645798b2e15e42ca4c7193622ad2637c36d06ca0cfc3664c6d93ae0b32635c9b10e6125ce2f685eb028e1332218c973086131a6016802f0599319e0f689630521319616e8ac50595318e36c899898c30bc417a880093af00bc4eb4c5f85962b145144ab3984e2aca09ec33105960b240e58c47050a01dc09e8a2887a316a41e84bf38b4e0c742b585de9763056c2428bf28afb120c25b85bf0e7a1c0c3a485cb09b615f45d84bbb8f9e23340ac8bba98bb26c43994bcb97960b2262dc1ad0e4d31660d6899698af0ab40d6872c98ab1cf4386c70d0a052ea65d482c898a723ac30388e698a306b43994c4f91f217cc47d4c4d8c0e2682625c8d50c0e2342624c81d0be6207a623c6cd06c531160e68ab4988726bc4c449d3839a274c0f94ab3956607ca620cb55059130fe61f86150c1623e261fc8850c0e22225f3cbe7111617ec4424c3d91de18544414c3b90fe185446e4c398c16) (ReplayFast.packedGroup 6 0x153c3ef4353809a16e42d487f308aa01345b2412f890629bc37382fd06121cf442087c10b96016c29e88528253166c0b286e70e061bac31e86c7015a01342ce815f1826292c09789e501da1384094826906a52eae17287e49717093c2bb4b4989ea1cb2568c2fd0ff9284e1c680dc813b1c44333404d8d16013404e851b0b52308c61d85b489330bc4333404d8a36284c04e85a90b4e1264441887f10fa013422a851d10ed01364428993111202b40ed80e30b3616740d1851d055221dc34e804d124229bc4404499942602742d485a7093230f456844998b52284c5a488dd0a3a12644544b499456284a587c1a30b361674056851d055222b4452869d124229ba49bc93705512b4646d85b708aa2a7628e88a6942702742cd859d110e234c05688c511fa284c40d819f05521a74490816508f6146c5ee88f694270a9450a809d110e234c46288fd015a166c2ce82a90d3a24840b2847b17a22c424c3c14b01cd24ee40d85d10942124c48c8682918b0bc418483070cce1c7e3ec871390361c4613e82710b79027617e809c8933261c517404d871a0132247c4f51341027604e85a9093223f4475848f177a050224cc68b013a16a424c87110b52027424c8bd50e251c761f287ce8e2702742d4871289331c7422984988e3b2364231851d11451c4e4c888d88e23146c58746b589ea1cca345c5a7156518de17d87d88933115428e88a4891f23f4475845311c1081e17d87d4837b166c0568bab02c904be0af859b02ca1bac37386c70e0604ba04ec1a30b52169c04e809b015a029417e82f90a3606f434284990786081c24784ab0fa21f5c2268992891f312c4088b870b9d081e27988f283c7181c3eb412f89ba17641ad409d82be04bc04e859d05521a7434c8a310e0a1b045bd8b2b162a2ddc1ad831d063e176431d83cb09be1b7428d8402825f167401d80a901da24ec154409d84ca099c12d825f02be04bc17e82fb05ca0d5c0f184bb040e0f341e48637015a027428187130e221c14247468591a61f6425588fc8c6f167415484a98c6e1a6a103c15f04be096c1338265025e0bf4172835703c612ec2ce84a9075a16a42d5809b015a02740de847b09c21c2431e8b7b0c5a019c32686590d16035410381e101d5078e1d885a70b3a0f2c37f87090e861a7c31e85e305522dec2b6809d0e3a1a140f182068c9723cc51788ac879713741e584de825f0994133825b04be057c2ce82fd05f60b941ab812f09530aa434e8a3103ce03b20c4c455088d04be2d485a70b3a026c056809d037a11ec24c85210952192c26e86ff0e121d0c31e85e316f604bc2b681e10e3e1c7431386850311192e25a84bb13722e5c3c784ab0ef504be2d3859b0b322dec07589b909ba1bfc38087430bc62e642b6864b0e3a04bc33580fe8953225c44887c7111e1ad444c449989321bec46288d2893323543ed84a909322e2a462c6fb189620444d288d08df712ac24b84a70f9906f646086fb0ba2312c30381bd11b9230647e881b169223da37dc8e1037a2352247cb770c7a2dec2d485ab0c5a194431d80670c9a196437d86dd0d160354075804103c2081c20184e109be12d424742078b3a0ebc1d886250313081c0c442338c7a1b1c16682c901860c44075835b006608ca45ec63d168e039a45cc2fd05f623f44ae87d890f70de451a46a7896e1a9a433c58709bd20b622c843e8cf7006c499427d84fa143445c41a9803224ca007c00f0cf606a2407c533043d1fbe2cf8b528d77104c25b8bb08b1f063c0d943f597ee1af448d86ed162d0fbe1bc853d08420efe50985ca83ab06440ea427d917a23041fa83ef04fa0efc43d86150b1d0efe1df86bb11890efe63a8301077e203a35dc8c104fa22f430385ce877f27fc35d42b3853a0aca1dcc4b7038a306c26e427d84fa144445c427d917a0efc3f783b9170e2ebc13e8911105909f6460827d153a185443348b9917213d435d486785fa21ea1dcc3b90fdd0f0614a831b15a10ee6407886707820ee42ad4867917a219c41682ad035a1aea433c3ef07ea219c17c887a98eb0bf44164c2b8af613d463a8c2b195e0ee41e0887b0c16173c2e88559041a09e4170811106d932be0088caf0a1a220a657c60b17d130ae63a84f507552f4e24d894a87570eac28688b887cb18244ea43ab875613dc65743ab9362212425686090baa0f941ee83d90326063c0ca82db05c204141d5842b08c22f4a1d5c355196200441d580bf024a05fc4e38c2a9963143428c88a6995f0f14083819505c1325e17c883498eb13d428688f297d32fa41268c7497b7050c63d8076961b118c229838e826304c4073467389661cd2161c91b05750aae05a82aa85770b0c2ce82ba8c731b1c5fb4215815a120c2e587410e7a1a7c3738a6680b316a4418401580b2083410a80150ce6325a00ac215041a016431c846502820052310c6210c7d2a3605687b48ce711945d74639841a016464b40158ffa19cc00a427189ea09c44f4401580222a3413d801484e318e41388b0c8c7301640088a8d04f6091c5ed8638995b1fe40d18836995723dc29e88fc994b0bf44414ca385fa20da3a2c83704ce1f82138c20d05b60b8409f8059002208541388744993f1fd413388e6992f063c1174c93906e20a428f87e0992316fc0e24c8f85fa1f9a63cc2fd11012fee14a8a5e80b3)))) (q (q (ReplayFast.packedGroup 6 0x200c2a582288e1f252c5c3459d868e0b422b9c049167501365a0804d00922312026c04d15de17a4302804911fa15cc46f892d067a147442a88ab0b5e11443b488f08ae7181402485ad0b6223c442a833d13b224d42b986830942174202dc05b10a5013602488e90e1e02b4026804911fe2bbc152859b0b3a2854154869d124229bc0b288fd08f62c62387c04915de234c647804d009223fc2fc895d0e1e30f43ec854b060a206a647c8c511f91c4e3898666987b174442484970d0507460e88b2e978b09c46394aef95de17a402482a50b3616743fd888711a602b417e88fd142a0aa434e892102ca11ec2e885f516212ea653282fd05ca283c661887095df2bbc0248a05110d2d0602487fa961f22142a38b4095e314744554aef80921fec2f48049110e012428d88f70bea22e22f4c04d009223fa2ccc90111ae23ec4768cc5115d140659187fc8917122c4ec41bd8ba2152c24d88b2809301242da41358936152c5b44049809a17a40248b0f0a01012602685e917ce2bc40de813515de01242ff8cbb10fa0c841f7ccc510ed0126026859b0b32235c02483ef115d2bbe5778c230bfe32ea578c1bd0b922bc42ff85e9163f0c1c5328a79198e201a578c1bd026a01343c985e911160bc43338309027a1f7252accdf11e917a617e81bd809a17a40de8c210be6313c61e832113cb146445641bd809a1c840de8cd9026a012448088af0c0e146462745e9809a06f466c81350bd217cc2ff888905f2312453c88bd868e2f022f4c04d0e42012448088af15e2057c2f4850f11e917a6056859b039a22f4375887a837b01340de8aef0be6308c61e41bd81c6013409a89e50be606f447985ad11c20e9c1c88bc50bd22ea24f2cc2311c616b447a81bd8b7207344f24135809a06f409a8a54961f185c2ff88ec826b04d42ff81bd191e013417e851b17cd04d626981bd0b9204d402687ff10b216c44718321161e0134577c8590b62308c47141bd826a01340de85f30bf61ff461e8aef189d06f602681350ffe21642d888e3064214744574135809a336c09a8b1f19c104d666d85c9026a33842ff8ce305fa120c43b87e714f201041a382cb018606f2671c0e319c217fc66d85c905fa29e443e834718463192670ccdb009a32d266fc5ad11c532d62e482f1061232d466ec3530ccd336e09a804d19ba17cc2fd87fd19b622b266ec04d026a1ffc48088af0c0e336e28f8c4e826b013409a872114ab295458fc5ff05fa140252ac7210b9223b430b89f68e431c8452a89008e4317cc2fe88ea826b01342cd859919b602b409a848314de1b9c17e873d0e422f9a09accdb026a17cc07185b908aa2e8453c834718c904d6056804d0b3a1ffc480860715e2313c13382f9103e04d41888bf7163e1afa66dccdb009a0e9c46b8ba105fa21f266dc04d074e336646b85f311a9335624d83c499a7334c66a4cd790fe16b4441404f893a013a669c5af19a5335642885b111b5334666888e099a716b44264cd18b5a23ca667c38d15953336138872c999709c438b4ad389562b4a483c2710e3109f613e890697d309f45f44bdb84fa2f6a06dc27d01b52a8613e8aa088cb09f42324c6f84fa31ba00ac27d002909c613e8270988f09f4623476b84fa1daa63bc27d18ed04f613e813c936f09f44db414d84fa0532366c27d0d9909d613e82748a8709f42a14add84fa2b725a2c27d1689272613e89c88abb09f42ae43c584fa0f12554c27d1551271e13e89c6869b09f41a649e184fa278239dc27d0e752a5e13e8a96938b09f44e24a2184fa2882319c27d0c65093613e824c928709f44a1407784fa01da664c27d04e2004a663c27d04e22622652cca511e533162cd859907df120c1f74cc384fa09c43984cc1987a0bf465d4baf975e221265fc7d7197b14643e44cb399660bec65dc8410b6221fa65cc49b0a960b6265bc4f50e3132d640f830712012c3e58788d699671f042d887d0987b215c2d888e09697283c4448307100d29e63338b951695299655187db05fa1f124fbca79120126ee2e888490b9e0f9424987cd0a961ef245bc2ed0ccd0d4e13e87dd04e21c6209ac2e50cce242c09a4143815a292a097c2fd05e232c4443404d809a1a2a094c497094e1a0a027c9f7085501362d5804d0252013c42b41298b5601342dc85a9109a113442580ad08a6213c2cd8599025d013e02685ab0b7216a44268455108a16d4303851910a5013602685a7009e1fdc0a1812911e5050e13e85a705fa0c2417888830faa199c634813c825309f42d3804f0b7216a446d845311ca113446788b70dd216d4441860711de0b9417c81290cce205c23d84850baa1f542a5827109f1013e2dc804d0b52038c027845313761fca027c353039a050c2dc85d701c616d461e8455143e274c33382e5009e15ec1788c3e809f073430e804f14c930f62d488e105fa30f443f4cb198fa199a657cc3b18eb0bf44704c3d98fa12621a9c27d028601342d487f30ffa0bf418482f1060e1f9c3dd87e50fbe31f41988c6903a61b342a141438b5217241a985b50c0e050c46e8c3f13a6306e1728666828716e41a986e9028611544e9866705ca2ebe28c887693a7287c63d858a828709f42d483530dd2073443f89d305ca0be4333881318f609ec634814300ed27962268b2e86a701341a987f90c0e28ac3f382f90b9e) (q (ReplayFast.packedGroup 6 0xab407882cd16520b2a690c7d10e4e0bfc4ff8812966f0b340c58c7282a7322c0a988870fce220c234851710ed054e6458153166e23a268fc54719a92cde3fa88e508d2145c45241539916054c41c883508d2143c4144ad189062cda0a9cc8b02a62b4258dc2cd16360b2a568cad1140a11a4652851705fa22b20a9cc8b02a623fc2348d1f115d0b662a382d89a3f1ffc28b88f482a7322c0a987fb0fee11a428787ea82a7322c0a98cc51a0b0bec675c7d908c21f3a662c2fb05f21f643ea87bd08b211a46758513150b258c3eb4449998a11aa1e8c8df08c2232a0ebc4490bc1054e64582e505f2199c0da83d108d2054c0eb85170ee50f462308d0482a70b9433382f91916075c0da815308d2145c44e41d7978a205a0a9cc8b1a3e0b9433382f9036a11a40a9850f111906d60da8b1082a734840a985171015054e20984b718d209c401b863303ae01e416482cd07a20c4406180f10ad6179454286ef0dda24f423d89150dfe1d2426d84dd084207141e481531671348628b88a29a3f116422b8d1d91e2145c4554d1b8482137426d8b6d010a058a59bca8706b2137253ac81f120e29d21e5c35b0796137c1328b36808f00ac0234d1985f2204a68bc2f910210646168819105b533a66748d1590020bfc3df411f8936047a4f7cc6913dd344e38d83030e61344625b88e0816312140588ab6948321fc25b81cd14812ab627a899894831bb43a18a410b3e2ab41664a41839a29040e24d0f902a343668488689a172054684c2710e65341e26e83cb08fa1b2260ac4b718292c9e1f48b269a0b33fc4084d03804a00a454d877e8ed3125c3b44d0188f633f667e85d099ff09c4394480590262ccc4024cfd8baa153c30f4a0f941e20ec180880095a32b443f04cfb82a6137267ccbc914f220ea67bc99905fa1cc267ac95511a533ce46a8c8d8b7e3232678c37907fe2582677c927176133b617d87ce99d7228c66887c899d30bec17c87bc99cf1fcc3f887bb19a312dc668439788261d1c3a689150da20e5a672c87713d6147c4424ce385f21f7a66fc2e50259335e661881c984b030c6124cd384e21c9a668c413195d3316255895d0c3e05c42ea84d11296218a660c1ad0b7932ee46b85a9119532de45785a9114532ce38c85a90e4d01660248059107932be0588bb0969300543994769894e13cc1e24599802a1c9a1f7c9af0b79012602485990f6a0fbc5a4876911e2169c2d788ff10aa0cf406c82ca98771c443ec4b498b322cea54ac17702d201da2ccc5990b6929fe47d85a911b928e648085a711e5166602483ef0bfe182c30a861706aa16e42cc8459089a1ecc51c87b68b33338c2a8892b08d211842cc85a9119630ec66288a294fb0bc40964a398f5e1eac1908cc50f4924ae47685a911b1154648085a911c1152640d85510a921a0a1f7c3ef110e0bec17c82e50fb2206c33383ef0e211676279893487df0fbc024859d0f42292465d459d87de24ac02482fd0b3a2fe452487b6942f1e9428c87b2917b02dc21841358f7604d43ef459d99a613cc6608cb30be6261466a85d087df01241f787b50b3a22f406c8a1199020b3244fc27b113e16f22cec3ef110e24ac5088a1700921ed406c82fb05f20b943ec881b0cce09c401b81d70b39285e1f78b3a94230fbc45ecb3b0ed114262a583c4869b31a41a68a968887012c1ea43ef92560fbc2fe8049117a28e43d043ef9256012415283ef0a12284422187a0942314241528a11142e110e53e8443072129f622c8a4e8887110c06c845918d20b2c657834c8887036422c8443123d2846508850999ae2fe417e8cd087df24ac0248509117a1e84440845901b2308c43e8a191112175c2dd89ed07de2f9a508c5f3147e284245ec92b17f229e45a582fd117928460248cde808f011c03b450992562fe450b8a7914ca0d1c50882c905ba035c0838509099a17c2495c92b14fa29fc2d385ab10a129f653e8cb685b3126c16c4a7d8b562d224c8ca7d0b5616a4426492b809224ac4c888ff0f6a169c2d488f1152a237a553c25314a926460248991149201241298ce0932329540e68ce30b722b0c2858aa7059124ae4c88887140a26444438283836a2c443fd41b58b921e3415282fb05f20b943ec881b0cce00542a78633050606d449549919322222c2d3888309ea26224c8c99117512bfe17e8cc293232bfc024860914c626442338ce38f7216a43d64a178092285a57fcaff0b6932e62e888490b9e1f7465c881e99bf0bec17c82e50f2a1e643cf82710ba221242e7849b0a962172657c04701812bfe57f861d0af601244fb85a9142e29246574a17942e1e8257fc60719be2bfc5248ce295ff181c2d48aff0ffd338e3f9851b11b9337e0248cde94ab29542d385a911b533863dc85a70f61337e3d08cdb85f60bf417c82e50f2a1e643cf8cd9802a1cba647c553095a17525a0c54b0d0515ce5a5888905ca15ca577c88705fa2bbc44346b591aa0bc443245e98d6a23922b9cbc110e104be43e82fd11a9013643e82e510c901262f4804d009215cc47885af10aa2d0409788869683012458cc2fd15df0bec17c82e50fb2206c50ac66713b300542de412f8f1a04bc47e848b8bf2122a49ac49b095a1a0a19ac2f110d504f619a813c90df0c1440b412f8f1a0c24437812f0fb2072c366476991be16b447842298b9e) (ReplayFast.packedGroup 6 0x20cc44082e505f2343a068c0d108d2116402383970fce1f8c3f587f10fe60c6c30d87fd13d625821cbc0d108d21164085804701c60fbc43c876d10fa21fc43b8413096e15ac44485bf09060e5c68d86778cee1c022b5c0d108d2011c67283ef88d211642b5898d02920fbc378831b138620a430d883a93870bf4591498d88d227ac575456b931a215c17e856a931b11a40a4884510420be440189630a3e214a2cecccb0fbd03460a480d10fce1f845d587e1036a1f9a068c0d1110d0f2e6638b4a81a30f2c068456b829220821e5c04706362152068c149110e034441c82fd05f223f440d80f98b3a33f2068c0471a3a0e5407c88d3096e215420988bf112e1e2c41c88f1158209d435286a70d7a1b8c37f874901a2071426785e30b82170c2b583cb02c2195459c8acf09b60f24210411f820e047a4b0c5190ff1243e2e888490b9e126c2a38b68837b173c2a981bc8c3712dc24183971921033e15e82bf019e06ea2aecccd10051126138870688870de4405427592361d0c51640f992f622aa078c31b062a20fa023c61b008e23fa077c2f905f629d43ee404781e216e44438443008e03c407c802b04ea288c077427580962632077c0f1008e03e40258391149e110c474804b008a00ac07788f10aba16f40e38bda81df1c9c4e080ef089103e6221804701e203e464582748dcb026c52240f9817203e4158802d121d09d613a80f1008e270c1c983d484eb23a407880470722293c634844304ea237c25b86e5119e229c477841306f20ffc4b0848502921f52372c6e50a1a22a2372c51311ed09d613a8cc103e909d613a828901ae2714372444381e216e42214aad98f223aa502c5cf0aa6152c2e8849707891fbe3f784368887221c50388871916110a4fdc5d10b9e326c49a49ef84ea07ca221c8390c6e011c4f780f1138618d41c9844293df23c428788aa9387036452789c10de5157645588d30aba199a111c223106926b657a8814931b02e421848b992da31ca3c1c2fb0fad1b463ea87d70a261f22318c2f919ad011e023861b81e216e22f2ccc90f7d011e0238ab2868b33dc00a8a0e8507208c5998830839f205c0c9c271156903065568834808f23a44438047018202e405b816d8c6e20e207dc0d9059a31a44fd40c1850623f415782fd1071011e02385e511a6199c06088df096e2ccc3a6870512a61f6405a82e51071030606c85bd03260b32023c5e5013603c406088d311fa011c50288df107212dc20980b50c35011e3c6850501b2111416682cb16360e440e7834500ee011c07d816d06061f620a9c3030f9d03062f2809b0a0a03c406088df11a612dc20981530292186e5d887d8818303642228c6916360b341658391039e062c1a28077008e0ab406045e585062814594883885070a0c157883888d71efc1d5c2711331091641c8637042716f41388a02836b1c5c1388ce282a71fec0da883881eb12d45be40f1991603c447a80f508d2143c45740f591fe03c610980f102a6322c472861b08d222943c180d701ea091413a851311cd09164d7873281e3054c12289ef18d203c44e142458426054c645824501e2270455a846108d20eac25b809b0e521c1c289838713422f8c4f584830e610eae22c8726848b084c23481531916091401680d701ea0eac5d9827518850eae109846108b2322c1d588b908c211a422c86d113190eae12280c30426118422c8153191611ac41a88cf11b6104c65284b7086e24f43a48b330cce27ac47783ab156911ae12280f501ae00b4109846108d2054c23585e51142144c31845e5896e030c23485e50dda24f437f8749135a1b6456887070a262d4a568c4b715a12d4e4d089eb0e6126b606b802d018612dc2f2893d0e922ccc3338c7b00ee03d418882c5099e07cc13a827b106e0be440c446b81ea035c22c8bcb005a0b140f9827508d509160a989c1048a26224c6c831105220bc3df84b713591b4617d8a65198a1f3a111c223106d09160a982131382118422c82450da122e641a88cf11b633443ea46d193321c9c3948cd10e3509160a989c119162ad41098153048a04b44e0846108d2116439387290e0e157659983870e9a1b4460a446b8a1a2372122c46b048a0b2c1a28c6900ed084e0a982130aba263407888b8931b084c30d815291733144158455d8426054c41988810aba0b94434455d91020be440a855d0e65186e4e087328b1b06b4394444998b60ac21e8c30311c1084e69188871916084c41c88f111a6263422788ab07a20e1c25b858d018610ec49e87491666199c17d87d90892186a2c6c8d30b1a186e30d88b88b1b234c2c68d048a0f08d4283458d82a6163460d46f1825e20ba318c8d104ea26bc394458d816e11ac255824512ba18c42ea861f00ee1634613446b808a05b407b43ef98ea20c21a1c2fb060620ea109c153191611ac63680c3005a035c478897b096e1794376893d0dfe1d24599866707de01dc1a182db042616f21f7c4b70f16225c45f807907de23dc2678b5316ea1bc21f7c04b04ea0fba378c5c10b861bc2636cc6d02a5075e2cf81d697e7177c5f98567137111ae0a9841b08d603646364d2982921f4a693c73313fe0bfc40a49ad870e056c24289ad1829349615780b90e521f3c4ff82ff10212ca647e830302921f620a9c15319162ca2691c2af055a03c459b4b29855e))) (q (q (ReplayFast.packedGroup 6 0x23ac18187d305fa20cc05a899d137906ae0d581c903dd0aae2e882ab10923352155c5c911ce314c29b416d808e02bc0b68c5d106505b64348047808e2564443804712aa05b4155883b068b0c0c21787be85572ea40b6c04712b20aac0858047083605b469288388557011c0b682ab12aa1efa155c047055602dc15742ab907205b6023895902d909d642888530a2621120b6c0470b92106c17d82f90d0a0e5a023c0af02da2ab40238aa302da1f14023827482db011c057816d05560c0c0b680af008e2ca41a282ab15da24441d54345815e0d14594c7bf13621c6a1a2c149141d05b617d82fd008e05b415287db05ca0d140964a758602202a155cc6b107505b602380af02da22245be8a7482db05b447e8b2905fa0aaa5bec309155905b608589cf02d92dd618182ff103929d653a8aac85571f641558838965323f4180881a855706c415541338fb60c043de4047808e02bc099887d141220bc676887d141220bc66f8b290b9230ac3944b298b92312c2da4ac390fe20b61908876808f2b0c023813308d227ac5d7467790620c8441443c18f920c843e84047808e0c6c09980af078226c437981490e36271425984b7105a1c9a1e0c13307820bec2dc848508b211a44188829082619dc30d43c1808e04cc1e085b8958716e409943c188d20f043df88290dca166628c88368783337c56184690b320be41e08b2912c632fa5a9c5190fad2ca656184690b920f0400a89630e0e110e28c89a087830c6c209880b08862d4c48d83c116512d4e371842108f617443038b498a322062594c4b70dda1d0c60a85e3070e157c28588168b3311643e88d190b92166258fc7a90a052c6e0c281c2961f12ec67d4af786b6138411c826a95eb05841ad808709c102ce0598bc2955b272c4124133826627440574a1585fe1f6241fc71b05fe265a099c83f110d02860508132907f285441f4a4593b21f6250ac5c905f61f641728a14935b0fb41f585e2907f206c17c8886808f011c05789ad100620fc4888820907f21042e482fb0f820b9441f80150e5926b602380af135a315c41049ad85f22102057c0af110226b4556883315ea26f2434c5c910d222024d6c0af1102291441989ad05fe34a2522c5c910d30be440a82e505f621a45a487d2815f02bc3a2c7e7131213d4522472585d604b2084c2db02120b8207cc3dd0ab102be057895901f10ff63df815b0e8a0d6a03acafb0ada01d439283fd0ca902be0578ad191fa0276181809d0fb118d615081ba885f283c1d58bc8815f1fec07c80af0c6a20e405c842f0252144427988f08c6b2ea417d80f9015e18d43ec4acb910a30fc4b185d10b9e201c587849b060a1f12560cb1f111129d613a87c4949f20944b7c76f12dd291628888828ef31a9c3bc4a2d92de004438b49c5890a056c619859f19dd270e6058b390bbd26362f185e10b86302a1e0c1b9078125865a7835a92af30cc26e859f12ad256e57b8818821304fc084494195d21ef207cc0f9015e16e2460c5d11092173c24d854711651f9640c876984e22682378c6e50183030441b46e58c0e15342e885cf0936151c59840c18a2a0302369c8190c0e17442e7849b0a8e2872349c96310a5111e3038c9487df138403e810c81f303e444343cb8da6220a13ac3cb14f103e607c87fa84d7021c03389410d2609aa07cc0f902b60fbc18d889711a6111c25b861b04ea256a223c0f9015e0fbc46f88d30636111c35e86c50e0a254c259851111e206d4578444791be234c18d815b112e0d6c223827584ce096c242831b02b6254c61986ff0e02167c2e085c30e8609d448a85e308420dec03a461b896e254a22fc2fb1071113e17d882e81f303e43ec409d8602206c175809c81f3052407c44478966111c28e86d31155111e28888f0836b1d0c48d838d088e030c22740f9940e03e43f082e5036a1f9207cc83905f2206c28880f911e1113e15f8acb14350f4604184e081a3200c4f4872c815f02bc23088e9015e118444380af08c21fec02380d1015e106c227846119d6215418d845f07a2323447e445f808e02bc230844f08be034420d8ceb10aa22ac46f8d1d02b60c6c25b83990b920bfc3b488c08733099c4ad8be4815f034405788810fa60bec6938832819f27fc00940af81a202bc43e87c5110e1164234887f10ee12dc24280cf0dc61b9c3768703182a0e6426d40cf882612140588423124e2092057c0d1015e1fc43dd87fb08b2339c3f987e1096e104c67740af81a2011c057845908d21b9430d80cf06361bc467988ca8de3056c24283031132238445684b70826254c28b8c330dfe1c2438085c10b861d0c36389150bc60d6c4b084208c371f0467587db0fa21f2418d861a8dcb11a422c86f1131a0c6c425884d108a12dc2098953195e1c0441089150dca0aba4c6c98d0a3a22824c6c15b090a2634362870512a612dc4518a5313d623724c6c15b06b60bec3a282af01361aec690474599d2258c3a2496184ce0ddc5cc46f188d215ae28e87c8819f0c0c42b40af81a20fbc18d88bf112e234c3ec848502b615ac46f84b70826254c61986ff0e12168448d86ed0d8e2ec41db835b015e0994067456b88ae2bc21f7c04710a903460688461110e03441f7846111fa0c0440d82eb0cce118438843ef81a229740688461095620e417c839799fa206a068c0d10292) (ReplayFast.packedGroup 6 0x1e1c05682a5122a002c5a68197054e32b40d1819d034e050c4298967018e189c31786250cfa089435e81c303b9089602f815f08ee03b432f866903861c0c5678af483eb057c0eb896311761e1c17c80ad03ea1afc351866106b6292c076822510a60a5406482bd046a0784348422585ca04b44b182a5044a090e0cb81431959089615a815f0e0203d4056866101da292c35f835b12c622ec44a878704860894375869f0552168414d8a1b0bbe12ec1d58af6844b0b9409689630ff21c0435f88bb112a1e1c35c847b0baa2e1c0838143044a0b82121c15f03ce0d6a0fac15f05ca04b40eb8963117622543c380ad054a24540058b4d032e0a9c656819d034e050c4298967018e07b648286270c5e18840eec6d7159e06061bd8428828731a4319805704f608c45c3849b020e0484050c08b03e9002e48986d5055211ec50d85d509661c3a002cb1906a6057c172812d03ae323c05680470286002c002874f0e8e1d343a586c70d3e18f435489150e0a304c1ad8a4b01da07bc5bb82670102003415380190142031621782bc8143057c05680ed16ee2d34525800b030211ec24085d50a96196c57c400d815a277c594400586a602b40af814300162c64172812d03ae323c02389ad000a09a4200835b0d7e1b043628913122a19a438281ef169a292c07684e1000611ec24085d50a6628cc2b086d70efa0aa40ce84ff0142189a002c0ad02be002c00280c4801700944b38764800b057c0568005001600344218b71052a259c06486e30dd6246c363869f0c7a0af4609835b13be03b40dc81dd159a095c53840c5935a057c32b89ad05f2057c0568913122a299c15381e5018a259c06380c903321af436086c5123619a438282bd01da061400c86250c5e2414320862100862b3c5294199815a2d344d6815f182625840f640c583ca02b45a689ad02be0dc436086c30d8a19a43828a4b01da060423d84810baa14cc2a5838515f212ec0624181803202b40c08199030e061412e856504850dc60f280ad169a26b40af8c1303da11ec24085d51386152c25d837315f1031608380c483db057c60989ad015a1ae421184290e12167c00e863d0bbe178407685610976109c499414396320d4c0af82e5025a075c6478271015a011c15a8143073a0dc43a787470e9a1b1c31e89150e0a304c1ad8a4b01da07bc5bb825704ce2ca40cb82a7033211ec24085d50a9607b40568b4d16d2196e08380c50966252a0ccc15f16ee2c3c0cc439d80f231a43194371935a0ad40af80ad073a0dc40058b710dc61bac37386ed0d8e18f43818c1518260d6c5258b4f0976196a1cec9ad02be0e7432bc6bf0e0203d426acb6f07f712041fd84e0873b244c48a84d4828700a401181430cbe199437686791a060c843b983ff06f20e7226ac0ad05ca04b40eb827114ce065c15381e509aa31a4319805704f6289c0f6c4f9039a07b226ac0ad169a26b4647815f09aa11ec24085d50a66152c1c28b6909760dce08383730189135621184290b3e177c2f085650ac20dec4dc41e5815a057c1338bf70d8219a40f280ec83af0be436982f9101a20240af80ad155a2e64401829512ce135448981d705521d3c363863d0d52304c1ad80ed057a020432b44d582be1afc33085671205075e056815f12ce030c14a8c8310260324406875d1012244c48a82a9169a075c23d84810baa14cc1c2805f04d210041ad8a330d7a158c2b0891b159e0af43408b1a870b302c4e184d51319075e406875d0846167c0eb81bf0bbe0e1440b85650ac20e3440586cf084d2e663ef857b0eba20240af82e5025a0ad40b88c6918f601dc03c89031652065c5cc850d102d2e660e68c6696fb158c60885e309ab097426a8a3296df304c1ad89c309762d3a481c80d0eba202435f87010e8e304c1ad80f5169e12ec4e1826b12052ca60af80ad122624541548a670e9e1d3431e8705149601740764aad85f21d7440480ad04ce2fdc35e86bf0d821d0c48989150cd22c540d18a6683032c3c0c0842294cf2d341548a670b42286c24085df154712ec6054a838c0e26762a685d11a3e173a1a9c3531631258624089c2920f041c08f812300ae089c0bf813905bd21a638484e086a7011c172835302591b564898ca886a70bec3ca82f906a5066600c80ad02ca10a427081810736020c0cc89328d7302b45a6815f02ca2c3c2cf865c8acf11dc07641c38b82246c3a182bd0bbe159c0e146218b820c6c2b485df0e9e1b1c3548a8306b50dce32f86690e861b043818960818b069c056815f01da031435e874310be0dca062c15f015a03b452581a7033a0d6c60986b90e9a1c145f289330086031431046b9834e217c5a783730dfd0a662d18299053621ec31286410085197657b85de86a70d4c3cc40b38166061411a89048caf0064217c18512090eae1d581c50bbe035411c86b8875712042e08b39159e08e432e8b6f0bc50dce43d80430c821b542e086c880bb168c14c829b10f628d41be86250c82195c021805d16de0fca1a9c5c919b107be1b9836f111e28d43d14143804a1dec0a18750839305b440f40af920e207a023c047111602bc48082eb10e60c0440f830306a502be023888b015e20f40a487dd0e3227fc17f881e82db27a438c40af808e222c17d87dd0b92222c17c82e5103e21cc00a8718808f011c0b68881015e)) (q (ReplayFast.packedGroup 6 0x1ecc4f5819e840b278c3cb41ed97ae1e520f1c0470f5e000c3cd820503c612143ca81ed0a361e5a0f6c1ed055d0816188831b16fe1e720f1c003033e011c3d7879b0ea21e8c3d381e30136146c3cb81ed0f2a056c4e284b5097612dc3d683210f4a294c37f87090e021d0c363891506b6304c214826903eb0ddc4e141ed93622f5a0f1c003008e0abc3cd41a787aa0e0c5af419f808e1ed200ec59f06f60792001c003003a2b020cec965065e25fc5a6401f8076007a00ec003003a07b4108401d83c600740238003042206740d187e710b60c944208311069d067644087a110fa1db443a887905a6067c3e28159090a06740d381a5040a244c15381f4840b1c0410241f5815a24545a684230852045c104859f06f6189c34386d70ac2193c11d8202833f17240cf827b0fcd067e3b7819f1992201a0f1c00303c61724565888683c7000c43e8047110207d444384850f8a00743d080ad0a361f9c0f1885b052e0c9415488410d2a143428c822483eb000c023888110fa1e8444380ad0daa1c0428d87e703ea1f140ac820589c213741ff84b7158507d63d08887015a07d442d829705521a744908ab714862b0a0fac1e3110d00762e48003003a2b2c10841ed8b922b2a0c2c42909c203b40418b790736100c02186450dc1007610880031102011c0f6887d0f420a9c00e81a30fce061442d87e70b8a06740d381f50e8e1694209887f0a3220b20fac0ad0eda21d443c85df03ea17842b0884109ae2b3c4b380c70c5d0616440801d090a078c3e2401d854e220402387a10eda21d443c81a30fce007442d85c505da0bbc10c86e30dce246c35587430e060ca419385df03ea17842b08841096a2bec50582bd018e13840c2815d040908660568ab8803b011c3d0888103461f9c056876d10ea21e400e86e30dd61b9c3a1863d0e06078c3e2815908fe03b42708487003210041ff81e500861704311863e83c7172413d401d808e1e8444080ad0852045c55b801d10fe078c3a6870504321f140ac84e115220ffc570421985a617243b68875021606740d2830c83c710a40f1837910ed0846001888683db000c43e88870b9207b41088c3f0b6908463f380470f42220444382110d2a1a7448d874314622484382822b10820a5402387a1110202b44438219090a1f142408b4d0b92320c15e887f0372090c42d827b98562622121c76d10ea171421c85e10bbe079444184d70abe2184076803f10ed08ae3a181f50b3e21ec286822590ee220c1908a4084332d343b6887510f2108c2cf85e10bbe12ec2b2856103c62bec43b84e102ba109a108c7e7008e1e844408887015a1dbc3b688750552277c2d085a3052e210442d8c7b03ea1d3c3a3863d122a2c7451a87c502e201dc03c837d0a1a0a6444180e9039a2d1a0fac1c50bbe06fc43f855f143e220a0f6c003008e1e84440887d110e1724056851b187e147443b8b0710fe12dc0f682a90d3a24845fa41ed94361d1c5f786d483cb177c55185e083c7108c55b859f10fe17840df845509660f2a0c0c481030107761f980ea83af0c0c3e9400380062ea20e1c5690dad013601d80ec8007000c676800303860132091c0cd0ef1047e083811f0246015c0bf41c38386000c67f41c38006345a059c849016506662e48c530555050e2a582110455000e58c800305f2205417d82e5025a34243e9400588f612140f185d08007000c1888b1905ca04b417d82f9000a017454287bc80bb002c16e8819020e181c2a685371711001600182f905f60c6c1888b1906a60b9409680ad000a198452580c300ba0b2c3e040c58a361eea059cabf095d0176188831b0016017202fc5190a3624ca02ec2cb1005001600182f905f60c4458c80050f7a0b94096800d93d21c6a002c00306222c64172812d000a002c3ae400596320d4c172812d00060c44023891503de0c6c0028401001602b440182db001a11ec2ea8c9b177e0b22006c15f09c21c2431e853114962efc5a1400585ca04b4188831d063e0c6c002800b991e09c455d82dd020e2172002c2e5025a245405685c9101a200c32a82db02e207dc00281a30fbe30ac63d82cb0432037c2908321159e109c4054005922a2d3448986d5055211ec2408acf0b42175460585330c9d000e58c835302be02b417d82f9000a1d543e587c70f7a258c3eb80030e9e1d1c363869f0c7a1aa4609835b149603b41338269001a0a9c00c800b018a1f02005c35b04ce1eec129850d0fa9000e0af87bd12c61f5c3e387cb0eaa000c35f870106b603d413484d48007057c3de89630fae1f1c3e58755015a244c48a8b4d00161f0414a8967018e277c02e805f04d210041ad86bd0d821b1448d86690e0a0af40768b1509c2061400184810c4e189436b867d03850176056815f12ce03240638295169a07940cc86bd0d82246c33482bd01da061400c81ec80171f5c0af80ad001609a4200835b0d821b14334870501da137c01f84b70781002e056891512261f5c3e3875514ce07943dd82530faa133c28983c0800b2c641a9815f05ca04b405681d712c6001444a88bb00161d3c3a3874d0d8e1a7c31e86a90e0a0d6c52580ed08ee01744298295057a02cc4ef405d92c622543c382a5056a090c48a80ad0552079c02e400b82be02b40fa800b0d7e19842b3400b83ea017c0af82e5025a075c4b188bb112a) (ReplayFast.packedGroup 6 0x7c043808114e50dc65da80ec86a71d7448889630eb2099c3c3426b89762c3c619870103eb2454536401f830a249c16981f5003e05564d88911132d007e0af8209003e1bfc384870112361d0c31e8915135a03b42148a6d06de055200fc15f16ee03d4270801f0fbe1fa44b187f904ba294c135874f0e8e18f448a80ed0cf610a200fc2090b92096c13386510c9a1acc1878353075e2de41e483cf0dc61bac00f891b00e90d4e32a86e114b2100a0aac01b1866177c25a823902aa18b432683770c8601d402141f5830a31a44a882af124e057c1b886ff0e121c043a1863d122a26b4076842914da0dbc00d8c330bbe12d41a98239126607d43484371855e057c5bb84e106a61f7c4b185870ff10d4e16985c904b619443598b81061d085e27080f50d7a1afc3608743122a19a404c4023804a008c0138c8884131f8c0f3c267014506160af835b0d7a1afc36086c50e8624543348705161e13840c28083124e03b20c2c4e101ea249c04c4155935a19344e1810281332dec4d680ed085229b45bc836f0131040e051807501831f7c4b187f881471a4c4014075977214fa02ac2db0baa07dc407405380aa014c18a83110cce0b6c16e82ff0fb227ec083861f0a9a1a0c10b85bc80ab03040cf815f0f16014c18e831f062a0c4400e88bf0cce206c55d82dd19fa03f423a8935095e1f641e38849014e187c2bd89110ff6296402a81550cc219a4338870307dd015632a863b0dc2191c20188690c7a19d405180550219014e02987d905fe01d204cc39b03ca082203ac0530fb212140cf80a7117e057c03a88f701321d3c3a3874d0d8e18f448a870506b6304c0768429161e2bd452982670cf5026603a88f71036014c3ec8485033e029c3c5889702be007404c86bf0d821b1448a86690e0a29b407680f5161e13841fd85df0106302a04cc15f06b6099c1a7407580a61f64242819f014e1e2c45f815f0af601d43a787470e9a1b1c31e89150e0a0d6c0768429161e138457a801b16f20e6c20181850dba096c31d40758af6014c3ec8485033e029c3c58897117e057c04c86bf0d821b1448a86690e0a10a407680f5161e13840418b7900e902662bd80530fb212140cf80a70f1622fc0af801d06b6026438487010c7a2454076847714da30cc2ef84bb0472079c34840998fb20ba40af835b090a029c3c588bf01ea254c30d8b0f09c22bd425988df06a60fe41e78b7911561b8c37587150c7a19d4073810d0186026408183610cda19bc47886cb0ca20e2411c850686a7057c24284e115ea2c3c07a881b0af61e2c44b88bf041229641a7c9110ff501d61cd820880a7067c03a861f117e225c3c588f7069e014c40d41f9939e1fea029c2610216057c1ad8bef02be1b1438283fb01ea1afc48a868d0d7a1d0c1308b0f09c210044e181e50b3e170408b85cf08461b6c29980ab0c9218bc02981f9043d0d3e2e88919126901d600e89cf00ea1fea197cb0f15ee0a9c2ef4075833e057c03a86ff0e121d0c363835b04be096c132881b1a0226b40cf815f0f1615ec08585c900060cbc1d8834f0976194403386b30e460c3c2e285df0a2215b21a7c37b12ad0cbe40d854f112e26b408585c9054e30cc4dc85d50a4224d2153c5c50b82170c18786b70db501d60cf815f00ea1af435f86c10e861c2c334851d054e11ec240832f162a107c58f432f912e15ec15584b30baa33f4431881b17a60c36173866685572ddc26f85e10806170468386de854f067c03a86c102be137425b88df0966138458786bd0e8619a428e88ab112e03d45bb878b0af60a6c104803d018614441b088f085370f241e6870c8413100c36f86dd0d9218ec2e08b9280eb067c0af800306b6097c03a80c188f60e5a03ac15f06b6099412d825f01ea2ddc3c5857b0216172458784dd09c2194431d86b30dba0c3c2e280c108060ebc1d883c9079a144403a85df0e1a1d22060c15f0f160d6c132825b0c5a196425b804101821d3c31e86a901da03ac055809f01aa225c57940c18b8a177c2af83f704be095c40d854f0b250076104800301821f84419819f008e089441b801d06220c6c18a8821025a0b2c16e8ac5086609ee28c8676803b000c419819f01821f841048225106e057c413876104f61efc053848505321bfc38487010e861b1c48a835b085209a458e8b4d00390a66242815f0c36294c33b427b800620cc0cf80c10fc20824112883702be20ac413876104f6120423e829b0dfe1c243a186c706b6304c134829913850a6e0018833033e03043f08209044a09ec23e810b106e057c14d8829054e08443a786c706b60c8441884b710cd0a9e419883702be20ac41387610b920b4c15386bd0dda1d0c2868321106212dc2098437038a137c2f180cb0b82159403a42a782be0d6c134822b0976219a14dc0031066067c06087e1041208942cc427b821620dc0af882b0ec2172413d86ff0e121d0c363835b04d20a0c1ca821105a608ac14cc4bb178d0a0e28c882884f7057c121c4dd14a608ee25b86768457057c1ad8c1304c21ac2112c6070dca1efc05386bb10622c1c414899f07ee27e468a421986b609a45b74211905204b414185c5062a11545b18ccf0bc10306104819f000620cc10887bf0182029c30386bb14b220c458388288423000c3788209800620e20f1ca830a361eca0cfc04703c6))))) (q (q (q (ReplayFast.packedGroup 6 0x26c0768661122a14d427d842880130c0418d8311001202643ef88030db2265a04cc91116a102460d787168013302425b815f06360c44004881310060b2c16480c303720c84405804106ae07a2004c2ad035e0fc428d82ad035e057c5bb831f063a1bdc0484007890616fc37f87090e021d0c31e89150e722dac5c781170b960abc04d8b4d156e292c21480d507a614e41a440018bae0d5420d81850606120c2df85d706aa106c001800502fe057c1808c3305d60fac25d8667055e0ab404d819f02aa031c0818001021e1c245fb863d04b6099c59e80c08003120c0af84e1060216fc157819f013630cc25a84bb07d6040c04c8bf704b6099c0488001000e00243ae81af1561067e40481af07e1066656c88f8831324fc50d40758d7a1b0403a8669009b02ac02640758e86246c29f80750b420a8414f85df0c4e070a04cc6c10cd21afc48a86bd0e86057c0818098830b00140c2808681a30c0c3ca830115da0abc0688798830b011c3db83030f2a1edc18082eb0f3204b4138872e82ff33e40bec83b0602200409fc30308d503fe66187da81a309c45eb40c1890616fc326866b01221bfc38089150e72045c2e580ff0a8a14e423889648123195437084830b7e03d4270809112ca100c29c837918aa172a048c54505362a22043c00515a101ee18088fc803b2c3c32e4005808e0074002810b004702f41574005800a007462e8022803704b400d82da8047001401187d30332146c3fa40558c520d6a029c81512c62c02011c8e9000b014c0cf801d000a008c01dc31106360c5409682db00363282011c2ff004500ce043810e8047008c173812c80470abc04d817d00660614048810302be008c596825f06b61af436086c5021e246c3a186690e0a11ec24089ad01da039c51d85d10076030c303889511ba22a429f82ab08aa0342019c2af013605f459682b502be09841ad86bf0d821a3433480ed01ce00cc06180c1003e1004081803f00f611ec02a85d50a6628cc10f856303ee0b8409f835104a2091c0f987f30fd628bc3fb40c182be026c060417d855e05fc039817d030b26c44f589a082fb026c0af809104be0d6c360866901ce030c0be417f855e026c0af826106b61b0433480e7018605fc00f8401020611ec2ea85331466158c0c289b1156a2a4c396418582fa1f8a0bfc15f01361b0433480e701861b1438283fb01ea2dec35e8743135a043c23d85d50a6605fc4d883f118ae2df462282cc82ff11ec2ea8533018626b40af817d10861f8c28a83850a3e21440658845145e21320becb370559043e362870502be09ac10b40d193da16845f988ee81831b0433480e701921b1438283fb01ea1af43a189ad0d7e2454011821708f617542998b71070901d64d6853f00ea16845c140918ff21eec303890e80e7214c22387c0800b014c00e800506220c6c18a812d05b6034400dc2ad18d20632002c053033e00740018047003601cc0028091055e026c08180c1136211ec62685d08207057c58a8265012f19a464340918b8a057c134835b0d7a1b043a1866916260c8c2f084b3124e03b40738b15007e030c08187eb0fee06243f9400588f604b42e88607000a11ec2ea8533090a057c134840106b628cc35e86c10d8a158c334870509be12cc25b892703ce03b40738b15007e030c08187f70fc61fcc3f58455036901ce0238003033e0074029801b08fa120423d8185046a08f412e81550b8a0b4c2e48047012e05f408782b30d7a1d0c193809102fe01cc149828d0c0e268a159c0c10b8a0b4c0af835b04ae22e405183270e9e18f435480ed03c20aca193c5e109660c9c2ea8479170d0c9e2ef855f103220143038b0701250976157801c847b171411e86bd0d7e1b043a189150cd226b419485df064e15845c6423d82be0d6c133815516b508d623d812d0ba2181c11a80058fca001211ac47b025a1754299848502be079c11a835b0d7a1b043a1866916f6039c10480c3135a11f4240848502be147c11c8b2d019214541c28893112228bc4464239900633343e04235825a1214133820982aa031a0f3c1550a361eec5e287de830b249c00e40c78b3a1eea00dc15f0036249c043847706e22bd2043c6c10d8a19a438283d101d9007e134840114ae0d6a00dc01b0eba27fc37b401b803e04b40af808706b6171461984b7097612d41f58927018e1bfc384870112361d0c31e89150bbe03b407384290472006c1b7862d0c8619640c282010d222bcc0f3420186de006c1338c0b06ee010a0c2c2b5022e0352063c155018d040e4d886f3160a1c9c22a8440818f057c00f8927025a021c1ad85c5186612ec1f585c91172061406387e30d2208e411a85df128a0aca063c15f010e171461984bb07d6057c1ad825b0ca219bc17484b504120a745b080c70202040c01d80ed0cbe246c355874316e50616174815f06b6171461984b507d6099c1fd87e30fd20cbc5b0874f0e8e031c31e8915030a03b400d842882070304100815f06b6082417484bb096a0fac12d86510c9a19bc0808102840320244b1889482070a7425d83eb02061a8c35286ad0e92144411e418589c20d6c2e28c33097612d41f5825d04ce0fec2c185850caa2b343f4832f0db61d1c100864e810f171461984bb0d8a1c1449382168103171461984b507f62e3c0f2401f82be0614493826b06a6) (q (ReplayFast.packedGroup 6 0x21e0f18087055d00ce0198098841f2ee42d241618422306c1088161041e042441c8149042e2b5a108c20f02c20804084821082c304243da401f82c2007a117c90b0a8508ae024896680670074019413587c204d2014c029164d089630a8ca6843f01243ab421d86aa33e210cc3df0701075612581d4842f052457442118b921f640a4883913b2280a107c10905f60bfc573881a8407055c05380e68403079408488fc83ef0bac3cf41f592162a5a0f4c6310fb5079e0a1886a83cb042404e41d78602206418187d705d61da4436410980022f7c08441cf82ae029c02a41858a5213e2084c1850212073c65188f8839f04241aa8cf90212000407a851916b222b20cfc9b1134104260848c6b021f0c040aa41098002043c30481a9021e0004084812d0c12067a084c60913aa17442e78849092614242ac852b0211067e17483e515ae070c2e8819f0b9d070e25085530ba506d62a98af881e30c4407882dd05b617442e7884908ea14ac57c41a98b9e1744424854709260f120d0c60905f60be44dd419f8a96124c3e6419b830e0bfc4ea87be830f20042e785530a9617442498b30821f043c0c2c01d000105fe2358a0e8287073c3ea410f821e049e47c851b0ff9047e5ac8aea821f043c247851b023d046e4a087be821f046c087811f86060c0417580c70259043e087851506061f5418082eb102e064c096411b8ffa23e428a88f2821f0c0c3eb830110321da43924101855a2ad40d78301102d03d650782fd027d03b622487c881ab334c3e8409199862992041c9831031017e0c5871a80a7001c3fe404381a21eda01fc60d0ba2173c2498862806716e45868942803b184c2da4005800a06c462c400581221f7a000c5d706aa106c001800110660014007cc5d0fe9001600088e9000a0684000800f00a623aa007c0010e6600040eb881504e21c92002c0010bae0d5420d800511d61c941aa85d70002106c00288eb0602175c1aa841b000200144758d0b03ad002668489bc8003175c1aa841b0006002441c83550bae011c20d800300121e6c0af882b104e1d84041883b000205fc08787e1044a20dc007811b0d7a1b0436287430cd21c1407a83fb048611ec3d4801d01da0064019803f04760fca019c1e5070a170425d862317ca18fc021401d86aa175c023841b000600243cd80ab013e057c0418001107605fc08787e1044a20dc007811b0d8a1c1412186c30d1e098441588270ec200cc20085890ac20072019c3550bae011c20d800300121e6c055809f02be020c000883b02fe043c3f08225106e003c08d86bd0d8a1c1412183fb01ea1d0c41588270ec207942e0801d959e066c317400f8012175c1aa841b0006011c041883b0f36043c3f0800102fe089441b815f1056209c3b0800f003a04b42e2803308fa120402f86bd0d821d0c334821116ba079202fc5c502be20ac413876106b6304c13481e50e9e1d3431e870501ce03b400c805f0976032c5f286768067057c13580d4803b003c00485d706aa106c00188010002011c3cd8083107605fc08787e1044a20dc0c287bf1056209c3b082d3191e007423d847d09021754299854b1662041c01986bd0d7e1d0c48a885f010313fc212403382be0d6c609830f054e09a435981e50d1218ac3a385610c9e061c101401d82be09ac019801f0455003e00485d706aa106c00188010002011c3cd8083107605fc08787e1044a20dc0c2815f1056209c3b0809b013e02ac08f812d0b8a007423e8481083a003c5cd86bf0e021d1c10c401d82be007c00e86bd0d7e1b143a189150e0a020200ec5c502be30cc25a84bb003e027c609864d0cd630b408082a3030e0b5435786ad0e0a1d1c00e411f8012175c1aa841b00060004023879b010620ec0bf810f0fc2089441b81850f7e323c08f847b0baa152c4838b30823f020c2eb83550836000c004883b0002011c3cd817f021e1f841128837030a1efc647815f032e007c08f86c50e0a090a08fc2d30f7e1e6c0af882b0ec220ec1aa835b0456095c09381431662126c08f418582be20ac4138761014e121414c826b0e0207d406a410f8012175c1aa841b0006020c41d80470f3600040bf810f0de21efa087c1db0216029c24283fd0206043a0bfc17f063620841888c630fc105fe0d08311062a208c40089e9133100ce0af80328237057c10e835a81ab057c00f810f182618ec31f835b186612d406a86ff0e121c043a1863d122a177c0768201085103560af801f021e304c52983fb04321d3c31e81a901d9030608d849b04fa1194107822e817b25d45f240998c3a16d2043c41b0179020e1aa85d70836000c00480758b920d1200ac301060608e2004cafd0003175c1aa841b000a000400487fd000631ac0bf40098bae0d5420d80050002021c001817f00121d7c09640098bae0d5420d8005000605fc00080470f6e020c0af88c311321e3c04c848508fa12043ed8009055e026c3988103002a207412f8bf700aa01d406182cd10ad02662eb83550836000c002817f0002011c3db808302be026438486c706b6097c5ab40998bae0d5420d8005010e000402387b702be137425b88e106422c8a041c3110636310442b400996aa0ab2003c3010606082457640018bae0d5420d81850bae0d5420d808700020c7c18d8483000600140bf815f000e13840048083055e) (ReplayFast.packedGroup 6 0x28e4c9808701e204243f888cb0146233207dc5d7196e042445040f1810e0424468401d803a021c08482e90e3901ce07d807301e2181c08086070b9e17442a382fb0df5040642485cf0ba2151c24b8b3081e303ec03980f112ba04040c38828820314643c1883681e303ec039804f01e22bac3f540f18bae146446e883711ce00cc0bf82f910a612ac0b888190baa134438740a3896e057c1cc407381f6040407d8bcf01c603c403980a30fd6228c45488a504ce12dc1fa40a381f62f3c2eb80e301e201cc4c880a30fea327c46c8041019a025c52e8b02814714643fc88dd0082033408c40738fc62114426884f02be12dc1cc807305fe028a07dc5d706aa03ec059c059021202ca07dc0e30bae03c44c881090fe2232c42588a1019a010407d846d119a264c0af84b70732234207dc7f10c120f940d487cf11a2055c133809681e30ab4634803b92d62cba005c00900860c54333803b0016308c02ec5d706aa01740248bd500050176417801501f5002e18d831101c6002c63288448017175c005803b00b2042418d831101c603c40ea82fb0336146402e419b8f7a258c3e082530da103c641089eb14b6088a059c0f1105d002e005803b016620a40248109114211344b8860701f2061a059c00b00760c44059844d12e2181c07c8c9305f607843dd40f998fe12ac56980130baa03e4215417f8c0e1e0a07cc4f701f102ce2eb835501660124078c1a1000502ce4178015106e181c37285d1033602ca005c31b0622038c2eb80f100b204240bf88291142211417d800b0f9105fe07185d700b204240ea835503ae068400181e502fe01720f2c2fb0f7a1eec4b181e18a3e1f5a0eac2f905fe2084417800b0f7d03c61c7831b0622175c00d80f105b6181c0ea82750a1614c45c5417f8016147c3f1400b801605fa0c3c2fb0f9105fe25582dd0baa0b6c5628c9b177e0b42027c60908b6013a0bec81b061230ea004c00915a1017e634805e828701240014123802a04242d5885281ab20bc02c8108806701240914009801200cc17282fb03d2199a019c2fd001300cc611800910760354076cc6b0ff9035600488ad008623842eb8551107600cc02080d510ae0c6c06680ed11d604660c386a7071503b645688e1019a0c6c020845b01da23e413380970296055c3ed80bb093e049410c842c812f025c07540d5801220ec02180e3055a2d54597405f94c2004a004c2eb0cce0024181800702fd00261758667060600cc021805f0012113463f81e5089a04642b54009860605fc2eb899106060c042df814301aa05f400484b70402211418d80cd030e1a9c1fa81e1057508062df8041030e15720bec7c10f921f4c020818681ab0354409414386060c0422d817d0a2e050c60c8a2480bf00cc61180430066038c02f851d1051017e18182ad14ba017c59741e58bca283a0becc190f91046605d843081db116c5de403386aa00cc0248109025d00ce021811901da00cc417883b105220cc08483790906057c2cd85a70b56108441a88210dd60734119403381da046402180e30bae0d540be85a70b5616e42368201119e212c0f28032840316ac2d38015021e23cc42b88f903cb287c2b7858a82fb05f4076c0ed03c720a40ebc51d0fc103b6280800703ae147418180ed15d9075e28e8a74830f0c6c0668c348233007408c817d010e114c2dc417d821220bc08788d48233007408c81d711f1046600a80b78a361fc2043c5d71976005453f40758f1a143451188f08087010c0438839183601d402180871072172417c82fb148a206a03ac087140e010e0be80870232010c03a83550092175c023811b05f606843ed80b712bd05f6043811900860bf403ac5d706aa05f40238075179e20ea0bec5d71846016207ac0f51791010e08c8043009204241aa85d7008e0bf40d088d482c3204408fccff0f9d010e0438043105d046e22c846700b2011a08cc08719b61e6a080c60701a3174425384970a6e0f12043c0d1010e0a940218cf481a3021c4aa82a50086021c45c85d706aa212c2d5804701a227cc46a40d1854a0c0418181490235021e45c82a500861eac3da82050b7203443db89eb0f661e7418d845b089a11743d787ad0f4a12dc1cc815b14ba1e52021c5d70086021a07dc9eb106d021e08481e511fa0424000801500a700fc47b401580a6005460d4053810e20e408485a904f5005604385d7002a01242d385ab00b220e4410883513a6005402480870a361f8200ac015010e042441c82130fb1005600a808705f620e408485a70b5620841298834802b021c00a845f021201243f0805305fe20cc3048186813314c40ca84f8810f03ec0438099167503ee04389e70133146c08485ab0231021e043851b03f1021e28d857b0bae04242d385a9010e02641908b65039a16e421e8942813331c43fb4087954e1fca00dc311062a006a029c0870b36099c0538b1d17621bac2ec8638802b005410e8015040201240be401580a608042d5885715da08042d58053002a215a029c2010b4e2acc2bd85d706aa026407d803300a502662eb857b06aa047c04c40fb8402169c2eb81011471021e2eb81610092010e2d58043010e208407d8058810f010c0b085ab0bae22e44c88a4910a9010e0b085ab0bae1e7467087b503c60584024879b0f6a021c0b0804900861e6a0f1c2530f2d))) (q (q (ReplayFast.packedGroup 6 0x3e404e8a6b0201040e05586bd03760b0a080caeb000d00261a1800881ff0b5c1e240fb97fa2ada07ccc2115a103c601e88f511c6115450940df814e2af2065c40b0b2d02f62948682816712cc5d3403d819a297c1db82bb007a18d202ec455160e0e3422280c3129a0aec16e81b90bce142a029cc69068e0b6c0c682ac807f0d1c164403b80760ab2014c5fd14c50036001800d062200a4188803f0f260c4442c8313129e21ca01fc2b5055a0b240c580b2805320f417c82e5103e05b4439401d85ce0ba465c400d803a0c44014800c803b2c6400e400d801a007418883550ae50076029801d062200a401f805c80fb1f6447482ff0bee24ea01fc01d062200a403a88f700fa199c173803e80fb0c4400e8029019501d62fa85d10b9e126c43140538622007441c80298be6037a00ec01d001a23f200ec0f1082610cc006883b06b20c44071801d11d62e7c43882db05ba014c07e8ac50fb60b2c17f80a7090a215c298881d11922edc18b8319017a2444105865f0cc219a425988f90ffa1bb433887030be2198c484810d09c215d403e85050051014e16d82dd193a2f0408284cd00a500760018433001a0c4407184d30bfa01d400e885681e3003447e88e11076038c0788311188217ec47c831110ae0c4c4388c6b05ba1ff44a685110a3e192a078c00d107631ac3fe8c210331037e2f685d1159221242e780d58a4e0f12065c2db032a16f200ec2cb11d61c8400e4075801a0c4c4388311178201d205ec00d062621c40668791062217ec2f784b30e6a1bd431e82030fb6332403a4087882a108a021c12b0261003600685c901e9010645a8086803b17bc26380de801b0bac333801d06220c0c006401d8622010405e8311008227a400e830106060d6402182ae809f147438340438412120c04d8711002600ac021826d0e4d010e379809b0836010c3838b351655010e22a83d480830c4416d8301032a265a00ec3010622000c0e48311003a0c0407180bd05ba01042198ac50195010602782da801b0c0400687bc803b0c4402189e90e660c441ac801d00860c04181831113d20334104871f0bfa2b7c25987350dea18f40758041002629ac3ba40438602000c021401d86020c0c001801c8197200c0c88996817b27a4059ca990e59013e40a88131006130c2f8804f059102460c8801280a7014c2f8408791221dfc4b24043902a180403a401d8392010c4f4871f0e4e27a400e873280eb17b416d8053832a2a3a027c52f177d010e40a88130c0224b200ec5fd125900565b585bf1185002650780ff0439000e0018059002a106c2e480090d0a007440d82fb15cd007600a800300b2002420d85c905fe1a12004c00300b2175c1aa804f19fa206c00e800300120054029885500860c6c2d5804f11d2006c46f844b06aa175c02c8cfd10361a5c50a405d8fb20bfc572881a80a7016400a841b0b92000c2eb835500a61a1402783970006007400180530fb2013c02c85c9002a106c34280090bae0d5418680bb12ba05c42ea861f10c630344a5844b09a1013e02c8003009d014e029800300b200543c685d706aa0bfc40d8cfd01aa04a2029c00300b2014c001845f00060bfc01fc81b1222146c3fd40158006234c00a88f700b200fc345800080b3000c47e809d0007000c19080088037033400d400380120e9c2eb805913220424021884b11960c6c066800301f202f400dc4b700b9000e2eb805913220424425831b1196010c00d80750b7e03ec00189b117762f6415740598036094c004801b074e175c52a810900b201d44fa8a09000501662eb8a550212002400d83a70086038c5308b59000601641574073831e2ad200dc009074e006a02ac607160d006e00483210086024405980fb0bae02f4001801b13220424465884b096e0c6c1fa826704be01cc078401b82be02cc07182ad00360abc04d8b2f0206062c4f5808701e2042413388cb0ef6223c5ec8bf700aa12dc3e786bd0d8a032c3a18705090e263207dc09101f327d400440d589ee004a048c00906420d5406a80f910762d2c17280910ccd03e607a80d580120e9c03a80d50bae2644084830110220bac181811f0ccd035602180e3055a2cbc0c587290bae32cc084405997b2054a001c5d706aa016400185d701a902f62eb8100816702f43f840758bae23542a88108803b0be441c40098012007441c8c1b0012091400ec01d0012273a02ec6a714be062458b404f807e01d447b4033998224ba00ec009001722ac28e87fa8013017461180b3003a002c0048043009e27ac07c825301f6146446e88e7106e00cc42940fb81f6211207cc0f904ea03ec28c88dd11ce00cc41b40fb9052228c01988a481f3038c02f404f80ba013c00440b3803a017448889b114ba20fa02ec00901f2017407c800906aa175c05940f9803a00244f5891113620abc07c881117b20bfc3e740f9802a042409185a704a623ba051c52b05c1007600e80090bae0d540518bd501f61f840248003089a264c00e800901462f542eb835501f61f840248003089a0bec07c87ba81f7028c51640bd802a27ac3fc40a395d627ac004407392c6204200ec00b0012010c0398667003a028c1728828803b007405182e914ba1f22051c9eb01462bac3f987f90fea12dc599815f0179028e027801d81c603ec00e846d0145040649581091199) (ReplayFast.packedGroup 6 0xf12076c11d00e620d43c285c9194a0c2417883070faa21ac40b806b022203b208ec00911e2174430585f3025103fe2f9897281d301cc17288348127012450c89b5008d022e0398c9680fb056c03e406d88ae2a7a035c36d06ce09fc12640378c1617cc023401f86620b6a000c073106a0004441801f0c1e040200fc073106a007c435803705de1f5201bc037133a23ca01bc073106a0cd400fc0370fee007c54e405580aa05cc366824d026501561b3806b06d9007e00088830f0a0154036824d003e09dc045401f8002220c3c28055003e01b63c2806d051605cc205873b0af1007e126801e80d70a2c12640558faa015403988350002220c140886e80ab1f540398835006e1fdc0d1800111061e1460f83650246214418887b1052a029418482a911e61a5434e891b14622fec51e88db114e015447840378f0a134c0008883006e03a403588f08117327416d811d049e03fa035c2870b7608941b2806b02722784126807704a209544f78595073e024a035c06d00d6022c5f689ee81d30004441860f0013002447940378002220c1438073106a1e14074860f11e60c2418387d5102e0bc44358331006e311a074c001110603a43ea800111060a1c039883505de307c43540e98f0a26da004c07301d220d2000c4d306aa01cc41a8049194a0bec17c87d5102e153c4a388cf000200220abc5c512d1054e51f88da8287070c2e885cf09261422004c00911e904fe5f588a6818f134c46d8b3f1272031a099c27706c904c61b6836706762a8207ac6e701e901ce03982ac825323d40018882820323cc074c30706120bc40f3407f835a24ba033c519008703bc4434019819a02b414a80490dc61bac48d86ed0d3e18f45fd82c115360aa407480e7008608fc3e1801900fe24cc03383870cfe0402091c36d06ca05dc12641199456046208fc4590889046646883a713ba23e423088bd08621f5c05c8309106d024e16b80930b2a0dac563840c822b23f44628838821f1dbc3b182fd0f2104260dc821e8207182c4ae410183be2c6a07dc5a90dda1d0c3f740ef81de16d2078c6090be603c207cc0a5119103d6381894881e3050c44540ef81de221461f8607172a25bc4128cc714c903be4b780ee8157120c2d585bf096e104c00d8bb70e6a0cb4195815d0dde193448a8a6f0156083a077c8850c0e2d2c41240ed8d9a082c08a40c7814e2322057c00311ae001c3dc409f87760f0c2ac409d8bba178c11b8b38812f000c40d860b100d01d663480130176063c158404d8b1e24ba01dc35902c50036003800d0076013403a87f10be626142e785d10a96125c5b44075801a00ec02680750be6281203ac0070be606f43e78911089d013602687fd15da01343fe800d19962802026c04d06aa29e4026835514ca003457f804d801a01d40268aec80fb1224529404d801a244409f403b801a00ec41c8c1b0e2218da01dc34f001900762a98b40801b00345fc801c806714dc61e400d801a2dd4099401d801a285440d400d800e003400e85f3006625744084033800e003400e85f300660be44ae882e806717442558a090fe1007600387fb11a6206c17c8033107100365078007003a00343ef401d860203b2006c2ad14ba1632003c00700060034077883c801b000c003807d10e60bac480801d05d21f743c980e311fe321404b8c4f0ffe147c457803b0006001c03e887305d6240417487dd190a1ffc00e872102be003404b8c4f04ce013203ec07d0836038c011407d8006001c3c980e311fe01f464283e50ffe025c47d851f115e027401dc32100750276001800711da057c3ff88fb04ce0034026c35b0d8219a402686bd0dda246c28f88af1136231c07188590a2a03c204bc607012315342e882d90b9d01f6003800312020c040574075922220ea02ec4a3092a1bf200fc93100ed001e0038bf9003d014e5c38a1d0a8e206200fc053000e00343fd805d0fb2055c17480a705fe199c40d800900fa23dc2428267003e073c1ad80c30d7a1afc360891b122a19a40268075068e1e3404840758ff622fc42a8c030845017600380530ff601d45884053800e2fe401ecb1913a100a6066822a801317d44d24007800e002407a8007800e2e7c0298666800f001c47e80f911f2003442b803d0cce0a7463587fd04ce00a44708a5f12361af428f88ad14d62fdc475402991f21ff41338857001a106c01488eb02be147c48e88ad11e611544f6838d01862c2c04b403d90ae23e444c88c3001a038c04e88eb02be31ac3fe82670a3e2fdc45686bd0d82246c3768669009a145401e88f300ba238204ec5fd0b69001e175866700a60bac3338301060603e4084809d000e08e4181800d018e1f4c3eb87c70f96027c3e840c7818e003413880fb02be120c080826717ee1af435f86c10d8a246c37689150cd21c145c7804d16ee00f439341018ed2031a07dcd09018f0c0400689bd10262064404880d013f057c24180cd04ce007c5db80fb17ee12e404f8102813b042407c82eb0cce027408783010606031c11c81010606003407181190fa61f5c1338bf70d7a246c02e85150fa90466080811908aa00341388d0902be120c3b48267003e2fdc35e86bf0d821b1448d89150cd21c14026898f16ee300c1fb842106ea1bcc1d041198602003407189bd1032099c5fb86bd1236017428a88168213)) (q (ReplayFast.packedGroup 6 0x726022834c837706ec0e1c00f106506ee06e83071029003e00785110bd105b624683bf01bd037647480dd1102000c4758bf911d905a60ed800c81bb23a437488ea818f14a42e7409582da05a401b408f831e0372044c1c70db2031c19c805d135e03fc044808f012906c628681a8835734343e941a780620b720b6c06f06ca0ce407f415b86ba0b3c06c414d83120b320a1c19f106d04ce4d082f1026621b208fc06b023a05a4034408390da047c47c8083106e04fe4d0813386120c1c3eb82711031020e15680830436155a08fc8850a52047c098cad511ed048e1f084751709046647b81190f65047e253849717090046008813080130044004406b802201aa02ac01100a9047600881228223004466440cf8022033a087c01103610406008848a81ff004454a40ed80222fa206dc01101b503660088aa081ab004463740c780221daa03ec01118ed01de00889b680e700440a6407180221b32037c01115b901b60088b4480d300444e4405d80222aa202dc011138d013e0088248806f0044510403180220932017c01100ed00b618388f88057210402d87c0804312ec5b684dc8027004c008c02f005a06ac00880210a261c1a010c021006e013c034802d01fe10443c68031005611a41d4402180220084063870680430044016878d00ba1ba4398872f02da1c6407f804f0e6601b4038806f00d21dc43bb802102b60e9c39380ab1315017601680ff028500be01680ff00e200c401781710a5a15dc0b68142805b013c3c68069006200ac008802d01aa1c1c22e805d000626245ff861506fd0176016878d002203543838bff00221e3406a8707009e1c642ff85fb02022622016c0110f1a01c40378069131604cc02e870700e6262400187190be617ec4d0802d0e4e104c03e82af021d01f60088731009e1ccc2418989000e1cbc04d84230dce1c0c03e810f016a1c6a016c0111312001c016872e80e700443c683550a3230c202ec06900e201bc4c58011009e1ccc3c6806d0ee21ddc010805d131217fc30586150e321cc4039845508d21c9c055872e80e700dc0278069082200c401589f080bb01a4038806f1316013c3c68037006200ac0088003000e1c6439785fb08d201ca016c78d006200b408f404f8f1a004402784670e5e01a4038806f08b6262c003813f1311013e3c68011009e076c07689890222000c08e872f0e3217f448f404f80221c5c027878d00ba185c016802b13b600dc0188bff034d017600887170f1a00c4015898900061c642fe805d0e0e2ffc1ea405d802226240dd8395006e01a420780030e321e342fe851702a61bf426084e700ba036468941bb80222624001871913fa1e320d5c0ff0f1102662828098830b14140c24001835600020d8ca23000106b60e880008353296c00040db81b600020d1c361000106862c580008337287c000419990c200020cac2530001064e4f680008323074c000418f871a00020c6c4f5000106260e68000830f14142ba417f8a0a07620b8c50b0001054e2798000829f14141c941298a0a0e42076c14f025100de01b83d907ba00c401580c7074a1dd2063c5190f1203fc06a403781da031c3ad803702871e34008898900061c640388069005e00ac0f981f117f20a440d8810e82230044001800d0e3104063c68069006200ac008837f08ba044201bc01102861ccc076878d00da01a4018802b0ee21ddc01081530f0200dc3ba837f08ba11a4394872f02da1e4c055810082db2e843c640378f1a03b41de80370bfe04ca01bc78900e200c401785770a2600da0a9c14301da056c0a9877482b71e340348031005611541bf415381da14643c44143818e1e340088143029e262400187190bfa247c006872e829f053c3c641438f1a0044394812908ce1cbc003876f027f185c099c5b50f1904a63c6811d164a1dba08ec0110e521e3400180070e3230743a940c781da031a080cbf10f2103b63c6806d006200ac3b88777004200442bd80ff0eb614743ba840501da115423483a508ba118c3c0872f07b61ca43998007020230c43c980ab0ba21e4207fc01101fe04044c480030f2504463948469000e1cba080cc210f1903fe017802b130103b6018802b075103a6188836481b3124c25086fc81ab14743ad40c78a361e22045c15d03b901ce1c18411074501b66348766806f142c3c2400180e620d4080800111ca01b444186110ba20004472806d110601cc41a84a50faa0c1401b406d818e022c40b807300da20d2063c0e910d500de40b800111ca184401b406d8326081a01bc00102862392004c04b01b201b44df8a94800301cc41a810100121ec4478811d09a601cc41a8049006e173c424800101da220c1e282fb09361f52000c073106a0124269803702a610cc2e78849018e23d403988350092134c01b8153096e0004477811d08f6247c2db88cf08d2104c67888a6818f047400084d30832035407f4009818e047408880090c1623c2088c073106a220c0888ca481db01cc41a8883194a0be42a58816818f03b4479811d00e620d406388830223001c17d88cf09561f52063c073106a04443ea830505de205c43588f101da23cc08e800111de2fc4424854b078a11d424b8a29119e21440638b07027d044607688f3000223bc03988350f0a044440b82ed10d62fa428d87f682230474256849b1232) (ReplayFast.packedGroup 6 0x2d2c40e813d86121ef46308667027a03620adc0191851025e2e4809700ed053e0ec85b281ff206c07f814783b216d207fc08901c6206c40380410006204440f81d5039a16ca06cc51b0fbd035e0a38234815f2b545f883e1044502260448798812f206c40e80971891011e023881a8113206c04489a91015022640d85191032308440f80031456201a03bc5b51035011e2fd8615103e000c403400d8ff632043fd800d156607e441c82c9011201841988667008e01dc17787d8811320e4198866700670bc447e4011808e00ca006c887002200343da4045831206a401fc33b00ba0364545400d8006003447f401180221fec40d8009110e0c340048887000623fc640803e80231fec2de8009110e000c47f81c9038e227c1a640098022002402280890e0d0026087804b00120e9c234814f07a90046008810f008a22ac2de818b015e018628688f6808b0114030817703e9018603080d701b203fc16281f281ff035c06c836280c3284407f861500c103fe4e0844281e725ec49188aa8023056c00880ff01e5056e4eb815b03d6011602281f580ba07d2133c1e711ed08d6239823484cb07a42e841b9838617420afc08502be137207fc27301fd021604284dc82e306e415b8c0502e101fe03f801284c326c40094085810a136a12fc18918f909760ec81ae814301ac13c8a7b014200c212dc03106d1095e02b81a6842b120c05682150b4224dc53640b9809229da04ac095185e02e2048c0910c0e23fa129c21703e222ca128c16b040a003a127c05d06c9093611283d7001d060e0c18a090b1e0ab2125c0930b7500e61b2836700720362124c36506ce05ac06c42238ab20f0c11b41f7831e2aba0e8c211044504e6198806b06ca04e403441cb842e17420dec16b02f600ba0dac2ed10c904be43e800311ae04bc2f9887d025e0be417d8811037a1f3a0d7c06b06ca05ec01840c182a203020d6c54b036902d60ea85b28157189c05a4015802a02aa00cc015003100ee00a803a813b005404e419d802a06720b1c0151671057e00a816281e300544b240c1802a2e3205cc0150c9902d600a862c812b00544824075802a24ca038ca8d11a501960bd805c80c7182c0784061812a01ba02cc0590c2a146c4ad405980b21d144e58059816a010400380030e5e1ee40d780590f6e03044e687b480b3001c05a872f04e207da020c799000e201a00ac8bf00e220ac12488c3002a22c42da805909062e4438089150082166c60b40418b6a00544588249118607440e587a6802b092c44e88bf0082018403185b502be22d43d383eb07d222fc12480150876033402f884680c7092c45f8071105602e4230843080c3308c45f4041917e0ed41d983ad00ca018c0308075035a010422685b9117d06b645f8959086616c442381ad0df101d645f80711056092446183b507660eb4032806300c216bc2d685a7108e0104463844d00ea301c5cb830310f1092e1d388be80b3092445f81d9039a21e402c88c68427084c1e2423b83e208ea11ec5370479092645f80dd13d622ea122c1c30255090e0f085b6847f081c2cb423d8ba2212411dc217078904ae0f285d0807704ac01d401b8b62006a09cc1391641055e2d58156808f183c023423989a611ba11bc4d3095d08d626984cc801f13bc007423389d2003a115c4ed001d0896275800e8447139c007421f89e2003a0bdc17b001d05ae0b5800e843b12fc0074219892a003a10bc493001d084e248800e82f305e4007421188a2003a107c4e5001d0826204800e840f101c0074205898a003a101c4c7001d0806271800e83e3128400741e9894a003a0f3c619001d079624e800e83c3119c00741df8c1a003a0eec5f7001d076630b800e83af181400741d588b6003a0bac175001d074e304800e839b17f400741c38c22003a023c5f50c1a011a0afc51d0fd9024e231800e80e3057c04988bb1842231c00188790c2a01c2049c0930a361fb2038c30905e20c1c3e5866700e22032049c09302bf230c0a6cbf90dd216d430480468127024c02481cd0f4e16d42e4814d03a222c20a6c3eb07d2308c45a80150876030c066814d108d00560e1800f0dda24f437f874916ee00540af88c70bfe21e20e8c1c3001e1724003848310f22e442ff86ff118e1d0c00a41cd8092072e0e885b88127024c28688ba812722fc0e6809300922d9c0e5804703a227f20e5c615132a072a0e8c3eb07d20f9c230845908ce22c445a800f0906104c21a41cf8bfe26520e6c093039e024c3d381cd001e22fc287889d03a20e9c45841d187d60fb41f483e70092120c0568be3116a11542dd85ff118e16fc4bb41cd8f4e070c0e681c3012622fc1f583e90092114c22d8463116a22c444e8007015a145c43c8be30fda12343e582f101da199a0e1c8bf0bfa185c0e188c6839f0bf443c41cd8b6622fa0e1c00310f1024e45f88c3038622c40e580930f4e001c3748878812711a44f980928397143c44e41c3917e230c0e18bcf001d070e45f88c309a616d430585f3008d02be1438a80808f06ec00188ff008e0bf417c82e505f6337462440478376000c0248047015e0bec3ee895d13ed06ee44381ab81de0376009850d031901c6035816700e201a41998364801f06ec06e81ab001e073206ec0dd038503ce07f81cb01e626fa06ec30901b9073641982f101b9)))) (q (q (q (ReplayFast.packedGroup 6 0x634121807f00062b0212bc24300fe0c1c12b425d829e222212bc18d000606d44444243848626a44f2414599aa005209bc227028a04da070c0e105c105860b0818d0006256461b85b4847706cc1b6416192b208ec33382570612058212bc07f0487033c0a4830b002908f6575805e831b063441e823d11fe06340a6883c809b0be4026422392ba0052026c305009a00520bac175002905160f8814482d3040c00a40eb80ea03aa00ac0150fb104b617a812c818b07641254015810a1f5c06280850fae00543e280030fba05a41118794845b07341214195836608b200ac0850fae00540ec824b1979005600a87c9010a2d4a00ac25704ba06541d387c10f9e0c845d089a90fba00543ca425d810a14343eb42578dd21f6a12ac08506121f6211ac0850e25088e28c89a90f9107161848856802b1f443aa87c7002903be11d866681230c2411a40858af6021451580ee810b021418080cf05fa01fa042cc210006240404887dd044601fc17f80ce8077120c2df84b7038a13740428241061600ea11eccb5120108ee17882f5046b033c03f422385f2088a0f9c7b7000e2352039c07303e508ce18387fc84632c1c3f5405f80be1fe207ac0f5156d063638c8c850ffe14440c6422f844e174410b81f116d1086e29e816c838f071c0094005940a001206ac0d50009027e10d809e815f086c057404d843601320d6c1ad000905160a28004845b097400241af835e001209cc1390009047e08f800480030004002422792320012035c06b0009007600e80048447258c002422194f60012106cbad0009082e117800480d301a400241f597a200120dbc21b036d015e02b800483d7089c00241e3844200120efc26f000907562a580048397086c2ad41c9843615620e3c20d000906ce13c80048353086c0d9419f84360a3a0c3c22d0009050e2a98004827f08c400241198a9e0012080c27f000903b6156895b00be086c2c740a191ee234405081cd1742221400382430f65028647b810100be1fe40ec824b15d500e608e8039050a00c202fc05f11ed020e12a818680bf017c442808305fa050a041c05f110a000c62785b480bf0d5402f80830f6607543eb81c70285020e0a180e300be020c0e580ed023223e405081a882330c2404140ed80be038c04181cb049622a41bc81c9015a02845288ad481071f5c041866706aa03b447c8c3f0b9e3264176805281db1264041c35501da04cc61f405f86aa017c333819f106e020c09f8c3e8107017c33380ed0fae04440cf883706aa020c5f881c880bf0444611811910a6002402f411986aa04645f385b48233077c3eb8111064a046417b8c2311ba0d5461f819f106e2fec35080f90169077e0888355033e20dc17888f9187e25720eac7b306aa077c61f81d483bf067c41b82f10cce0c1c3f241d5833e20dc1aa80ed097a199c176899a839723dc3d98007187e072c41b830b02a9072e3d988f7000e072a0e3c88511ee071c0e5c309187d071e0e388f70836042c1778667023e02bc0e4c30911f1071e47b81b583b2090a091c2f70ccd0286375869f000e221420d80a511ee018c18282ef0ba2001433385cf1232048c514885314d2277c3fc8197014106a652380b11152064e58388dc8317082c0024161860e05820bfc17f0f6d060e0c1882e82ff05fc2da87b482ff182c3da415b934a0012063c15b0ba2056c063823a82b707740e187b900061e8209ec1df047904de0e583c4822328ac468410382220012080c8fb000603ba07fc72b11bd036610b81f10d0503560ba8219020e095c09040cf819e0012040c0ad08260a5400c8a4d01020aa204cc8a1090622b2039c9af02fd015602a8a2b0f6501561aa80550f5a0c8404c4055882615f4373805514de249c3cd405588360c243ca87ab0f4201cc3dc85bf090601543d9853d0b961cdc39f87430e0a0c1c0028279077203543d640558c2a015453e40d594560c8450b40998a321e92036c06d000901fe04c807f0b6902de24185ca8133026441e8003016e25f42da40b78b7220a422a883108ba20bc05b879b0126026441e8003104a16fc5d2853d145620da05bc9a91051026604c879b184220dc2dc8469050502665d08825000e05a441785b908ba078a04bc281000901fe2cc86150bf62094001883c80fb076405a40738bfe01cc06a406785de199a030c10103b601843ee807d001901860808c85107a0184177887280c3007c04c825e809b025c0268067156600440304067812e019c08183a710ed013604b84ab00ce013405b8103181e2092026c097107201fc02640b788ba040c43b409790fa025c468860f1181025e0028097016d019e0338005012e1fc443e88d31456147c468409791a621f42e48c37030603b40da882e80cf019c08180670a3223dc2558bdc8113003442a40778386173a02cc94d0325011e2598232807f079c1b3803f06c9010609b802e807f05ac01b4023831200fa002c077008e2064002899713620362002c80100ee001440580471691001604b881d10360014401808901fe1d74011881102b60c844094023874e206a002c077008e206404b881d0112038c0c588110082001409e8800800b01dc40d818b10220ab4157802300b20012011c08901c6008c0c5c097103a06a41568a5d132e1ef40c5830305ee32c440341a980ee011c40c80971002) (ReplayFast.packedGroup 6 0x2c40e540bf832201cc0138243017e0c1c0f040bf82de02fc13b836682570a4405fc281055501ce0ed8073012b143402f4073804e012c004828704f601cc4d7827d030a164200bc01700e501d603a8094804f02fc13081bb004e071a017c27905120a0c13780cb005d049e0a181cc824b173c09a85d081af0a440c68a3f01ad014e2e785d104aa014a089c8fd010a0502083c95911f9040e42a808510a502fe0b0824302061d12037c0bf00dd02be3c588df0486215400c88d2800f044c057800703ae041c148813d0ba207c42e785270391048e5e6811d8b9e21240e44113800e044c05740b38166237a083c007015e041c140866705e6044e0eb8136820f075c08f40af800e02bc08381d70491041e00382b3015e075c10640c782ea0da2057c0af018e23f418580af018e23f4003812303ae0a0409781bd0225031e00381d70b6902d60c9823c815f05840578243023602140938243060e02be003817503ae047203dc06d10ad001e03d812b000d01ee0e38007037602d403d403d819e090a003c107034606ec0928007018e02bc01e41a38376068c09281c7000e0c040f141a3838e07ac05788fc820f068c14d87e705fe041a0d1c29b03461ff40ee822e83470a6c0d187e6839b07545b441a38606041e0d181bb020e080c0f988fd016b073405a4203838e07ae18081ba83c7031c3db41c7838e06ea095c1dd0255068e0d181e282bf097428d88f902be23da0f1c0af020e23f20e3c0cf041d05960978165005d068e0d18243019e02bc18088868347068c57741ab84ba09020d1c1030355059e0b98167025e00ba0cfc27302de04761b68367051a01a2082c10503c5044e1498369040601a2083c1e903ba174200fc1c7003d005608381a3002a00c40f582de81ef0a04148408d85660a4a009c08502de04741b38247033e023407b81131556004a109c1e90ba500de13d816f06ce0db41468036834f069c082802e80db01b40b3817300d2093a0efc36506ce077c0de420d82f6283204fc60b019e02142e885cf1092027c08541d384ea173a0b2c28f02c905162e785d1109207540a24165820a0b720a9c8f70a3222aa06ac98706c502f614b829510e2097c42b4019882600640b2400b87c2021405e8085041a074c0a9800b01aa090a107c1030485083609e808511fa08642398253031a0ae4184824282a704f404288fd02a6090c106830904310836042813d11fa054c12183070459054e04282b902a60ac40e5c5110ff5054e00581e705720f8409e82070b2a054c04b400b8396021400541cb8426079c15c83e1027a0a1c15b85950962083c1e181cb0419084e29483e104250ae61f08527027a072c06742b782ea0db2159c28d051600ba158c20703ce25e20a9c15303950aae33382ed04850a9e56d83a4854b183c06842a3850e021446983790c1e046418282a3054201c2151c119034a14cc25489de854305bc1b6429f95aa06aa0d1c0570029030e25980c30345078e00a81e305bd0a6e288810e82e30c2c05dc0bb055d02e63a186ed0092033425b80b9086e157c48640b98dda246c06684b7003605c405c40fb81f6197a031c0630b650a6627f8416846f14340474083831a020c149412184fa0a42085c10b046d0056090801483d307a400a4219843200520b3c1670029015e02b80148227044c00a417382e600520b7c16f0029041e0838014820b041400a418d8bd60632149c5ef03190a462f6818c8407080c0c641d783ae06320e6c1cd03190a3e1a5818c851b0d040c6428b867e0632144c4c903190a0e265818c85030cdc0c6427f867a063213ec571031909ee301818c84f317d40c642778bf2063213ac5f3031909ce2ff818c807716a401d4171857205c210dc5bf043501962e380648023021400840cb8512032a138c217037108b60428548815f08b4057426f810a218a088c111024b049443e426d91560214454426b8f1602143c342698f6a02143d9421d912e021444a410385f20bec00a82e5020507760ee818c83ff0c1c121402785f2090a012c025004e02e43b2412f825e0632092c12505f2060a097c18b05c504961aa88d3019e04bc03f406f824a0052032c53b03fd003e108821d001d00fe0f3806f00ca00fa132c0150207040c333425d95d6095e0428af084ab126c00a4201840210fa11ac30706120bc411a801484a702142bd81e703a60d7a06ac085027a23f41788667060e0bf412a80d5110d074610e81d08497232c066884a83230c14121404185920b2c0c8804083cb0794129424380fe20e2120cb6500bd078628887fc83a7000c44341cf8ff606a6042805e817702ec00a416192da0ab40d480ce8163073c058415f83a6092a08dc30711f902be0c680af016201fc0018085110a046c47c8085026505260018085110a046c47c83070201046e042805f0c1616dc2348aea8163021407680af82c2106c0c68003016202bc031860b149d02be0c681610162052420d8003023602bc03f411b82361ba4058411b854a046c2d9414983c2074c2db411f84ca0052057c085019e25bc0a480ae8163063408f82570a7a05842df80b70e7e1c1439e86e70e6e1d0c37685190906090c03f8a490b72012400180e301e6340c01084b7016209040af40018096000400942578a1a148a08fc18d0006078412e825704d2076408f80ee84d3)) (q (ReplayFast.packedGroup 6 0x43da8089001a01c400285bf052a005c20b892909fa24da00bc4ff09f60852006c007001a033c1218017029a148a00bc009001b2acc47e8095000a000c0dd860f000e056a004c50d03510006000810f000e033c121850d046a017a000c10f0a1e001400181bb000e00242bd80cf0486038c286800d0366000401a88aa801b26ac0d540098352017c0e780d104da003404b860f021e012c00b8364800f00e400280030376051c024804302e2001c28c8007000a01242df85c90086058401c80030376008c2a088a1013202dc39b873d0e7e1bb43a186e70e0a008442280090f4a06c407283110672228c0df81a1033500860038541000a01242df80b70e7e1c1439e86e70e6e1d0c011888d0ee6010c01c85ab0b72008401d87a51746045c15682af032e026c3868181010e0df46058aa50ca607ec0fe80aa8077038c01d80f28093010c0b080231366001401c8003037601242da860b0a4501262898006808707fc00380230072090c01ac519029a22b2011c023074e00e2011c023061600e401a8093000a000c0a781ba806b008c01a8305030500d601c8005000606ec4d48023090a00d4121809f02fe0c840ac80a701ea238201ac3050047001400181bb004603140218006805f08440474023804600bc1838034805f00e400380050046000c0dd854103fe02c40b089b1064200bc50485bf016e1cdc39e873f0dda1b9c38280e518b60ab2021c51b004607e40ff40399566143400340358176090a011c005000606ec01180c5006900de0ec811e806b001400181bb0046009600988fc8047009405d8022804b008c1d382430046106c02688fc8047001400181bb000e0094011402f83da0aba012c51b02c226c40fc8c390b69008e01a8243005e008c0a688d4804700140018243006a001c286802f0a3606940dd80ad004a00dc01c814d1a22008a01cc14d0ff9008e024814d017a215c47082a90312008c34a8c25058d00de22a806310ae036c3fe4025848600d405680050006001c286802f01c606942a082b513be1a5434e869b149a246c3a18a3112421c143478025030207bc15582d3006e12cc01c814d11c100e60c78455087d00be003850d0a3600140718243034a0e540018541112e1e2c4698071011201e404086950d3a1a6c34c88df12361d0c51889210e0a245c347818f030200bc281837506fa00dc01c80430b120fdc26c82a6806f012401b805d0afe10042ee85e30b820cac196819c80bb2d342c484df0aca15840ae80c08087157c2ed8109033100e625d825904c616044dc807502c607f4292403784c6161c2c084df02a2027201ac007006a146c4d54035848600d43da814d0f6d00d602582ab000a000c0dd816f006a03240db402f8e86246c0ab80c31415001e00380ed005e0214571402f800e02140fc401383d206e2003c243060a090c1838006802323dc15288d2800f001c0088103000a000c0218243010a30fc009823d160e317c1554013800a05bc1b3836d02920172003c0050006010c00380d08023034412180050006010c008801303d204f40984011800a000c068801111ee30fc1114013802600b608888d280270ad400280030086034401681db048600bc0428c3f05562fc414f811d0a56004c1348be10169004e51f80e1002500be00280030086001e00388f6805b090c01680050006010c013c05f000f183c01c4005806e033c12180050612001401b802705e2199c38f816704e6001a014c23511ed001e140836902020592002c005006e033a002c02f000a20ec0138007006e044c47e89590f6e034c03287fd02b202940d9897111c200a442b827f06c900a60748028800b00dc0138277000900be0178061004d01ce3db878f10ae006407b406191fa034c2da402f81e200dc01380d7000e0a6c0878277010601cc030802e80e7234c04281d3028607542e88073021500be13b802f01071fec04281d303aa049c03985d0805f1214286802e80e711cc041402f836609dc0d4805f04d204640fa80af005e02fc11c8129032e2abc09f83e3021500be0398277019600bc04640f1821e144401b802701e204bc3fd40f184ee08ec11081770565035e01b8027000e090c06980d701e223f446a807b033e1edc28e8be1161103de58388e081e300dc0a240d7804e034c01b80d700cb034c03287fc81af0494032c1b300c9034e139827711f9034647e808511f1032614281a6806f00dc087406586ca0db40b982b2806f00dc027c26102c100de2888243006e08cc01b87fb004e09cc0428123025500de01380370486019413988b7050203dc149836706ca04ec02740658236090a01bc007004e00dc0328277048606940308095017f090c2bd808501a209b408182a300f201c446985cd17390196032809480f3090c044807113bd019612180850112004414a857b04d209ac10e808504ee0694024807111a6277c34a869d149a246c49088df03022d34039802f031a0a4c2af831105020acc15e82bf0cce01e40e080c900ca03c2039c2770516048201cc5cf0ba2095413740378a2202fc0b0802700e6035c01b805f0a3222ac4568273007204b201bc08501a600da06bc511017e07e401382770ba2001c042812301ad00b608d8085005902fe28880be825f1ba401340bf8a1a090c01381cf00be0a1c13d8305054101ce0398027017e) (ReplayFast.packedGroup 5 0xdc103822b001e02ca01ec005000606ec0038097047e00de12e80368077006c050851b006f1fec0028003037600840ba8007047500960038005000606ec0108025006e076408f807a806f022447e813d02bd00960f18007000a000c0dd803d015a00840ba82b5004a076411d803b0a3a29a434a86ed006e22b40398093160e11ec112867311c100ee09287fc804b001400181bb004a0086003804901220084024804510aa001400181bb06621ed42df85c9000e04e401f8039195605b446f850d00750086024800701220082023c019032500863da80a7004201240228005000606ec003804b009a011c0f3800b045a014410381d111be037c06686e30dd61bb431e873501ce12cc0a5822a80a3013402280490042012c12b80478f6a00142d5848d0b7e172400d80030376028410d85cb11be1cdc3a185191156084402a80a305ba155419983e1037a011a026c045009200843da804b014e00142d5848d0b7e000c0dd8051007205b42e588df0e6e1d043a186750a2a146402688ab0422063c02a82dd0402011a02ac515056a0162023c31100622a1c104804680a3011402480210f6a012c00280030376001c0288097047e09740104051814e00142d5848d0b7e172400d80030376001c050821b0b96237c39b87410e8619d428a851911560844026805103ee12c41eb824d04a212cc0348925150d01461088225043e0814104806904b5013600280030376001c0a5816b037a01a4199818b05ba061c07e80510219012e00285c9000606ec00385330a7a32ac01c80970a3a08fc45540218092001c04880070ff60c240104049800e001400181bb008a0124025808502bd012e47e81c3035e077c02d806a8093001400181bb000e012402581950ffa049c10b829e8097001c0028003037623f4138801c8093001400181bb000e01240ca8bf10ff901260028003037601dc47e4045800e019c01e404391fa070c11380d90ba1010602b806e8077082c0bd80408037001400b8007003600f201cc1d904cd006e00d82f10cce00e4003816880730c2400d4023946e30040d6401b848a01f447e4017800606ea004c1c3047500060028001001a16fc00481cf02c21fc43cb853d0046090a004c00d0002001400181bb000e005c06781a9048600e4004884b0a3200e4450850d0089002600b81a90a320ad400b81a9000a001c0678001000606ec006824300721eac0d988a100120c8412588cb0076006c25b80b901520c44196832b0cbe1bfc1b1808b029603aa01dc2b5000a092c465801b01720c4432f80d4807314f400285bf00aa008e05682990429005e003801700430554121401791a6))) (q (q (ReplayFast.packedGroup 4 0x4001c007000a006c00181bb0012234c0ec800b11aa174411381e48017002400d800711a6033c03f8005000606ec2e4800b0fe2065435a400b80360024469851b0221002600280030376002c0da8007000a000c0dd800b02f2003c009801511fa033c12180290a36002200ac1c303d2084c00a801c8027001c06782430612001c0028003008606ea004c0070016033c1218005000606ec00781790ff600240be88fc801f001c0678667048600cc002800303760114009400b800a006c00181bb000e00840ba800b019e0764036823b004a003c23d8019005e146c015402f800a006c001800b03760764003802100da05d411d80cf004a003c23d801900fe021428d826b04d2011c11e4019800e033c03f87e303521e5c3ac80190fe61464118400f82ea003c0208030801f05d400780c6804b002c0778024801f0414034400b801621540448005000606ec01f8b108017001400181bb001600e428d8007000a006c00181bb001e002c06782430f6a02b401c82b5005e1a54371807909fe269c46f8211046d00be00280030376002c01c850d001e001c00280cf04860a5401285ab056a16fc01780fe801f001400181bb0016079c0a9400b800a000c0dd802102ea001c03587b5000a000c0dd802102ea001c3338325053a00ec01e800b045a) (ReplayFast.packedGroup 3 0x2c18481128007001400b80070006003e3058c01044e0f140028017000e050c2538a368007002c00480030612003a001c1a900160c240018c2311c100460878005002e004c004850d0021000e0028003001612dc07c80cd01f5004e0278114801700140058016801b215430580228017002c009851b0019004e00380090022182c029400d80160374013400b800e002c06788fd00fe034400488d5074e00d2005c00d00150006001802d0a360002006c2f10019003e46a81070f6d003600382648013002414d800c8013003c0048007019e01fc042851b0265003e00782350015003e58880088017013c12140098836)) (q (ReplayFast.packedGroup 1 0x5c00f8007019e090c033800a80030024000800b009e090c00181c510aa001400b80070c1608a40064003821e013c1218005002e001c0088003001e) (ReplayFast.packedGroup 0 0x8007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3999,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1041,Z2031,Z3298⟩,⟨⟨(R u7 Z340 7),Z4072,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1223,Z2340,Z3506⟩,⟨⟨(R Z621 u5 5),Z4167,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1515 30),(R u50 Z2560 50),Z3759⟩,⟨Z810,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u52 Z2866 52),Z3924⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z1105,(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨⟨Z450,Z4105,Z450,Z450⟩,(R u57 Z1251 57),Z2369,Z3572⟩,⟨(R Z702 u94 94),Z1564,Z2700,Z3823⟩,⟨(R u50 Z877 50),(R Z1865 u116 116),(R u57 Z2925 57),Z3945⟩⟩,⟨⟨⟨Z161,Z4035,Z161,Z161⟩,(R u7 Z1149 7),(R Z2218 u105 105),Z3352⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4127 u60 60),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R Z1365 u28 28),Z2411,Z3616⟩,⟨(R u71 Z746 71),Z1589,(R u50 Z2766 50),Z3879⟩,⟨Z935,(R u101 Z1896 101),(R u57 Z3116 57),Z3963⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4054,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1197,Z2265,Z3433⟩,⟨⟨(R Z545 u73 73),Z4145,(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2461 u44 44) u64 64),Z3696⟩,⟨Z778,Z1652,Z2808,Z3903⟩,⟨Z976,(R u101 Z1939 101),(R Z3234 u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4003,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1050,Z2055,Z3302⟩,⟨⟨(R u71 Z361 71),Z4077,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1227,Z2345,Z3522⟩,⟨(R (R Z647 u69 69) u73 73),(R u30 Z1519 30),(R u113 Z2633 113),Z3764⟩,⟨(R Z833 u49 49),Z1787,(R Z2883 u64 64),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1123 u94 94),(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨⟨Z454,Z4110,Z454,Z454⟩,(R (R Z1312 u28 28) u58 58),Z2373,Z3579⟩,⟨(R u7 Z710 7),Z1569,(R u113 (R u101 Z2732 101) 113),Z3830⟩,⟨Z885,(R Z1869 u116 116),(R u57 Z3011 57),Z3950⟩⟩,⟨⟨⟨Z186,Z4040,Z186,Z186⟩,(R u71 Z1165 71),(R (R Z2222 u105 105) u123 123),Z3380⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2420,Z3620⟩,⟨Z754,Z1594,Z2783,Z3883⟩,⟨Z947,(R u37 Z1906 37),Z3158,Z3968⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4058,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1202,Z2269,Z3439⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4150 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u30 Z1503 30),Z2483,Z3713⟩,⟨Z790,(R Z1656 u94 94),Z2821,Z3907⟩,⟨(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),Z3247,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2061,Z3306⟩,⟨⟨(R u71 Z368 71),Z4087,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1232,Z2356,Z3545⟩,⟨Z682,Z1553,(R u52 (R u50 Z2651 50) 52),Z3782⟩,⟨(R u65 Z849 65),(R Z1814 u97 97),(R Z2907 u116 116),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4026,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1128 u94 94),(R (R Z2167 u105 105) u122 122),Z3328⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2380,Z3599⟩,⟨(R u7 Z722 7),Z1580,(R u113 (R u101 Z2745 101) 113),Z3861⟩,⟨Z901,(R u37 Z1876 37),(R u57 Z3015 57),Z3955⟩⟩,⟨⟨⟨Z247,Z4045,Z247,Z247⟩,(R u71 Z1172 71),Z2254,Z3386⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R (R Z1393 u89 89) u123 123),Z2433,Z3656⟩,⟨Z765,Z1604,Z2795,Z3895⟩,⟨Z958,(R u37 Z1910 37),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3972⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4063,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1212,Z2299,Z3452⟩,⟨⟨Z576,(R Z4159 u60 60),Z576,Z576⟩,(R u30 Z1507 30),Z2487,Z3719⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),Z2841,Z3913⟩,⟨(R (R Z1020 u92 92) u116 116),(R u101 (R u71 Z1997 71) 101),(R (R Z3263 u123 123) u125 125),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1072 u69 69),(R u57 Z2076 57),Z3310⟩,⟨⟨(R u1 Z398 1),Z4099,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2362,Z3566⟩,⟨Z693,Z1559,(R u52 (R u50 Z2659 50) 52),Z3803⟩,⟨Z866,(R u52 Z1824 52),(R u57 Z2919 57),Z3941⟩⟩,⟨⟨⟨Z154,(R Z4031 u60 60),Z154,Z154⟩,(R u7 Z1139 7),(R Z2194 u44 44),Z3337⟩,⟨⟨Z482,Z4123,Z482,Z482⟩,Z1359,Z2389,Z3610⟩,⟨(R u71 Z739 71),Z1584,(R u50 Z2758 50),Z3874⟩,⟨Z917,(R u101 Z1889 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨Z293,Z4049,Z293,Z293⟩,Z1186,Z2259,Z3425⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,(R (R Z1494 u89 89) u94 94),Z2444,Z3666⟩,⟨Z771,(R u30 Z1609 30),(R Z2802 u114 114),Z3899⟩,⟨Z969,(R u101 Z1934 101),Z3230,(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z334,Z4068,Z334,Z334⟩,Z1219,(R (R Z2325 u105 105) u125 125),Z3486⟩,⟨⟨(R Z596 u92 92),Z4163,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u30 Z1511 30),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3735⟩,⟨Z803,(R u50 Z1726 50),Z2858,Z3920⟩,⟨Z1024,Z2022,Z3294,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1044 u5 5),Z2034,Z3299⟩,⟨⟨(R u7 Z341 7),Z4074,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1224,Z2341,Z3512⟩,⟨(R Z625 u5 5),(R u30 Z1516 30),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3760⟩,⟨Z811,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2869,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1106,(R (R Z2140 u44 44) u58 58),Z3318⟩,⟨⟨Z451,Z4106,Z451,Z451⟩,(R u57 Z1253 57),Z2370,Z3574⟩,⟨(R Z703 u94 94),Z1565,(R u37 Z2716 37),Z3824⟩,⟨(R u50 Z879 50),Z1866,(R u57 Z2928 57),Z3946⟩⟩,⟨⟨⟨Z164,Z4036,Z164,Z164⟩,Z1151,(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,(R Z1366 u28 28),Z2414,Z3617⟩,⟨(R u71 Z748 71),Z1590,Z2767,Z3880⟩,⟨Z940,(R u101 Z1901 101),(R u57 Z3117 57),Z3964⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1198,Z2266,Z3434⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,(R (R Z1499 u89 89) u125 125),Z2464,Z3707⟩,⟨Z779,(R (R Z1653 u92 92) u94 94),Z2811,Z3904⟩,⟨(R u52 Z977 52),(R u101 Z1940 101),(R Z3235 u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4005,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1051,Z2056,Z3303⟩,⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,Z2346,Z3524⟩,⟨Z652,(R u30 Z1520 30),(R (R Z2645 u116 116) u123 123),Z3776⟩,⟨(R u65 Z840 65),Z1788,Z2894,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1124 u94 94),(R (R Z2164 u105 105) u122 122),Z3324⟩,⟨⟨Z455,(R Z4111 u60 60),Z455,Z455⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2374,Z3589⟩,⟨(R u7 Z713 7),Z1571,(R u101 Z2736 101),Z3833⟩,⟨Z891,(R Z1870 u116 116),(R u57 Z3012 57),Z3951⟩⟩,⟨⟨⟨Z187,Z4041,Z187,Z187⟩,(R u71 Z1167 71),Z2251,Z3382⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2427,Z3645⟩,⟨Z758,Z1595,Z2788,Z3884⟩,⟨Z948,(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4060,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1205,Z2270,Z3443⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4151,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u30 Z1504 30),Z2484,Z3715⟩,⟨Z794,(R Z1657 u92 92),Z2824,Z3908⟩,⟨(R Z1017 u92 92),(R u37 (R u7 Z1973 7) 37),(R (R Z3258 u123 123) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4009,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1060,(R u57 Z2067 57),Z3307⟩,⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1233,Z2358,Z3550⟩,⟨Z685,Z1554,(R u52 Z2653 52),Z3783⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z1817 u97 97),(R Z2908 u116 116),Z3938⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,Z1129,Z2170,Z3331⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2382,Z3602⟩,⟨(R u7 Z723 7),Z1581,Z2753,Z3866⟩,⟨(R (R Z913 u66 66) u114 114),(R u37 Z1879 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4046,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),Z2255,Z3388⟩,⟨⟨Z514,(R Z4137 u60 60),Z514,Z514⟩,Z1447,Z2435,Z3661⟩,⟨Z768,Z1605,Z2799,Z3896⟩,⟨Z961,(R u37 Z1911 37),(R (R Z3208 u94 94) u125 125),Z3973⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1213,(R u101 Z2304 101),Z3454⟩,⟨⟨Z577,Z4160,Z577,Z577⟩,(R u30 Z1508 30),(R u121 (R u113 Z2525 113) 121),Z3722⟩,⟨Z798,(R u37 (R u1 Z1677 1) 37),Z2843,Z3915⟩,⟨(R (R Z1021 u92 92) u116 116),(R u101 (R u71 Z1999 71) 101),Z3291,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4014 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z2117,Z3313⟩,⟨⟨Z440,Z4101,Z440,Z440⟩,(R u57 Z1245 57),Z2365,Z3568⟩,⟨Z696,Z1560,(R u52 (R u50 Z2660 50) 52),Z3805⟩,⟨(R u50 Z871 50),Z1831,(R u57 Z2921 57),Z3942⟩⟩,⟨⟨⟨Z155,Z4032,Z155,Z155⟩,(R u7 Z1143 7),(R Z2195 u44 44),Z3338⟩,⟨⟨Z485,Z4124,Z485,Z485⟩,(R Z1362 u28 28),Z2392,Z3613⟩,⟨(R u71 Z740 71),Z1585,(R u50 Z2760 50),Z3875⟩,⟨Z919,(R u101 Z1891 101),(R (R (R Z3103 u92 92) u116 116) u123 123),Z3960⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4050,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1187,Z2261,Z3427⟩,⟨⟨Z538,Z4142,Z538,Z538⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨Z774,(R (R Z1631 u28 28) u64 64),(R Z2804 u114 114),Z3900⟩,⟨Z970,(R u101 Z1936 101),Z3231,Z3978⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4069,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1220,Z2329,Z3495⟩,⟨⟨(R Z597 u92 92),Z4164,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 Z1512 30),(R u52 (R u50 Z2553 50) 52),Z3746⟩,⟨Z804,(R u50 Z1729 50),Z2859,Z3921⟩,⟨Z1027,Z2025,Z3295,(R Z3996 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1046 u5 5),Z2049,Z3300⟩,⟨⟨(R u7 Z343 7),Z4075,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1225,Z2342,Z3519⟩,⟨Z628,(R u30 Z1517 30),Z2594,Z3762⟩,⟨(R u1 Z814 1),Z1765,Z2875,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨⟨Z452,Z4107,Z452,Z452⟩,Z1288,Z2371,Z3575⟩,⟨(R Z704 u94 94),Z1566,(R Z2722 u49 49),Z3825⟩,⟨(R u50 Z882 50),(R Z1867 u116 116),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3948⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,(R u71 Z1161 71),(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨⟨Z494,Z4129,Z494,Z494⟩,Z1384,Z2415,Z3618⟩,⟨(R u71 Z749 71),Z1591,(R u50 Z2770 50),Z3881⟩,⟨Z944,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3118 57),Z3965⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4056,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2267,Z3436⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,(R u30 Z1501 30),Z2476,Z3708⟩,⟨Z785,(R (R Z1654 u92 92) u94 94),Z2815,Z3905⟩,⟨(R u52 Z986 52),(R u101 Z1941 101),(R Z3236 u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4006,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1054,Z2059,Z3304⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1229,Z2348,Z3528⟩,⟨Z674,(R u30 Z1524 30),(R u52 (R u50 Z2648 50) 52),Z3778⟩,⟨(R u65 Z843 65),Z1799,Z2900,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1126 u94 94),(R Z2165 u105 105),Z3325⟩,⟨⟨Z456,Z4112,Z456,Z456⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2375,Z3591⟩,⟨(R u7 Z714 7),Z1572,(R u113 (R u101 Z2738 101) 113),Z3835⟩,⟨Z892,(R u37 Z1873 37),(R u57 Z3013 57),Z3952⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4042,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1169 71),Z2252,Z3384⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2430,Z3651⟩,⟨Z759,Z1597,Z2793,Z3885⟩,⟨Z952,(R u37 Z1908 37),(R (R Z3205 u122 122) u125 125),Z3970⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4061,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1209,Z2271,Z3445⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4152,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u30 Z1505 30),Z2485,Z3716⟩,⟨Z795,(R (R Z1658 u92 92) u94 94),Z2829,Z3909⟩,⟨(R (R Z1018 u92 92) u116 116),(R u37 (R u7 Z1974 7) 37),(R (R Z3259 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1064,(R u57 Z2070 57),Z3308⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,(R u57 Z1239 57),Z2359,Z3563⟩,⟨Z689,Z1557,(R u52 Z2654 52),Z3784⟩,⟨(R u113 (R u65 Z856 65) 113),Z1818,(R Z2910 u116 116),Z3939⟩⟩,⟨⟨⟨Z152,Z4029,Z152,Z152⟩,(R u7 Z1135 7),(R Z2191 u44 44),Z3333⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1341,Z2385,Z3603⟩,⟨(R u71 Z733 71),Z1582,(R u50 Z2754 50),Z3868⟩,⟨(R (R Z914 u66 66) u114 114),(R u37 Z1880 37),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4047 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1175 71),Z2257,Z3390⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,Z1473,Z2437,Z3663⟩,⟨Z769,Z1606,(R Z2800 u114 114),Z3897⟩,⟨Z964,(R u101 Z1932 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3975⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4065,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1215,(R u101 Z2311 101),Z3458⟩,⟨⟨Z581,Z4161,Z581,Z581⟩,(R u30 Z1509 30),(R u121 (R u113 Z2529 113) 121),Z3724⟩,⟨Z800,Z1712,Z2855,Z3916⟩,⟨(R (R Z1022 u92 92) u116 116),(R u101 (R u71 Z2000 71) 101),Z3292,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1087 30),Z2124,Z3314⟩,⟨⟨Z443,Z4103,Z443,Z443⟩,(R u57 Z1248 57),Z2367,Z3569⟩,⟨(R Z699 u94 94),Z1562,(R u52 (R u50 Z2663 50) 52),Z3820⟩,⟨(R u50 Z873 50),(R Z1840 u44 44),(R u57 Z2922 57),Z3943⟩⟩,⟨⟨⟨Z158,Z4033,Z158,Z158⟩,(R u7 Z1145 7),Z2205,Z3339⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4125,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1363 u28 28),Z2401,Z3614⟩,⟨(R u71 Z742 71),Z1586,(R u50 Z2764 50),Z3876⟩,⟨Z922,(R u101 Z1892 101),(R (R (R Z3104 u92 92) u116 116) u122 122),Z3961⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4051,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1191,Z2263,Z3430⟩,⟨⟨(R Z540 u73 73),Z4143,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2458 u44 44) u64 64),Z3689⟩,⟨Z776,Z1641,(R Z2805 u114 114),Z3901⟩,⟨Z971,(R u101 Z1937 101),(R Z3232 u64 64),Z3979⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4070,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1221,Z2330,Z3500⟩,⟨⟨Z599,(R Z4165 u60 60),Z599,Z599⟩,(R u30 Z1513 30),(R u52 (R u50 Z2554 50) 52),Z3756⟩,⟨Z807,(R u50 Z1732 50),Z2862,Z3922⟩,⟨Z1030,Z2026,Z3296,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1047 u5 5),Z2054,Z3301⟩,⟨⟨(R u7 Z344 7),(R Z4076 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1226,Z2344,Z3521⟩,⟨Z635,(R u30 Z1518 30),(R Z2620 u49 49),Z3763⟩,⟨(R u1 Z817 1),Z1773,(R u52 Z2878 52),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1112,(R Z2142 u58 58),Z3321⟩,⟨⟨Z453,Z4109,Z453,Z453⟩,(R u30 Z1293 30),Z2372,Z3578⟩,⟨Z705,Z1568,(R u101 Z2729 101),Z3829⟩,⟨(R u50 Z884 50),(R Z1868 u116 116),(R u57 Z3010 57),Z3949⟩⟩,⟨⟨⟨Z185,Z4039,Z185,Z185⟩,(R u71 Z1163 71),(R Z2221 u123 123),Z3372⟩,⟨⟨Z496,Z4130,Z496,Z496⟩,(R (R Z1388 u89 89) u92 92),Z2418,Z3619⟩,⟨(R u71 Z751 71),Z1592,Z2781,Z3882⟩,⟨Z945,Z1905,(R u57 Z3123 57),Z3966⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4057,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1200,Z2268,Z3437⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4149,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u30 Z1502 30),Z2482,Z3710⟩,⟨Z787,(R (R Z1655 u92 92) u94 94),Z2817,Z3906⟩,⟨(R u52 Z989 52),(R u37 (R u7 Z1962 7) 37),Z3246,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,Z2060,Z3305⟩,⟨⟨(R u71 Z367 71),Z4085,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1231,Z2354,Z3540⟩,⟨Z679,(R u30 Z1525 30),(R u52 (R u50 Z2650 50) 52),Z3780⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1813 u97 97),(R Z2906 u116 116),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4025,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1127 u94 94),(R (R Z2166 u105 105) u122 122),Z3327⟩,⟨⟨Z458,Z4113,Z458,Z458⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2377,Z3595⟩,⟨(R u7 Z716 7),Z1574,(R u101 Z2742 101),Z3854⟩,⟨Z895,(R u37 Z1874 37),(R u57 Z3014 57),Z3953⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4043,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1171 71),Z2253,Z3385⟩,⟨⟨Z509,Z4135,Z509,Z509⟩,(R (R Z1392 u92 92) u123 123),Z2432,Z3654⟩,⟨Z764,Z1598,Z2794,Z3886⟩,⟨Z954,(R u37 Z1909 37),(R (R (R Z3206 u94 94) u122 122) u125 125),Z3971⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4062 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1210,Z2275,Z3446⟩,⟨⟨Z574,Z4158,Z574,Z574⟩,(R u30 Z1506 30),Z2486,Z3718⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),Z2839,Z3910⟩,⟨(R Z1019 u116 116),(R u101 (R u71 Z1988 71) 101),(R (R Z3260 u123 123) u125 125),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1067,(R u57 Z2074 57),Z3309⟩,⟨⟨(R u1 Z392 1),(R Z4097 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1242 57),Z2361,Z3564⟩,⟨Z691,Z1558,(R u52 Z2657 52),Z3801⟩,⟨Z864,Z1819,(R Z2911 u116 116),Z3940⟩⟩,⟨⟨⟨Z153,Z4030,Z153,Z153⟩,(R u7 Z1137 7),(R Z2193 u44 44),Z3335⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,Z1358,Z2388,Z3604⟩,⟨(R u71 Z736 71),Z1583,Z2755,Z3873⟩,⟨(R (R Z915 u66 66) u114 114),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3958⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,Z1182,Z2258,Z3424⟩,⟨⟨Z525,Z4139,Z525,Z525⟩,Z1487,Z2439,Z3665⟩,⟨Z770,(R u30 Z1608 30),(R Z2801 u114 114),Z3898⟩,⟨Z966,(R u101 Z1933 101),Z3211,Z3976⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4067,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1217,(R u101 Z2317 101),Z3469⟩,⟨⟨(R Z593 u92 92),(R Z4162 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u30 Z1510 30),(R u121 (R u113 Z2532 113) 121),Z3733⟩,⟨Z801,Z1723,Z2856,Z3919⟩,⟨Z1023,Z2011,Z3293,Z3994⟩⟩⟩,⟨⟨⟨⟨Z61,Z4016,Z61,Z61⟩,Z1099,Z2135,Z3315⟩,⟨⟨Z444,Z4104,Z444,Z444⟩,(R u57 Z1250 57),Z2368,Z3570⟩,⟨(R Z701 u94 94),Z1563,(R u52 Z2666 52),Z3821⟩,⟨Z875,Z1862,(R u57 Z2924 57),Z3944⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,(R u7 Z1146 7),(R (R Z2217 u105 105) u123 123),Z3351⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4126 u60 60),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1364 u28 28),Z2409,Z3615⟩,⟨(R u71 Z745 71),Z1588,(R u50 Z2765 50),Z3878⟩,⟨Z926,(R u101 Z1895 101),(R u57 Z3106 57),Z3962⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4053,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1193,Z2264,Z3432⟩,⟨⟨(R Z541 u73 73),(R Z4144 u60 60),(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2460 u44 44) u64 64),Z3690⟩,⟨Z777,Z1642,Z2806,Z3902⟩,⟨Z973,(R u101 Z1938 101),(R Z3233 u64 64),Z3980⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,Z2333,Z3505⟩,⟨⟨(R Z620 u5 5),(R Z4166 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1514 30),(R u52 (R u50 Z2557 50) 52),Z3758⟩,⟨Z809,Z1749,(R u52 Z2865 52),Z3923⟩,⟨Z1032,Z2028,Z3297,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
