import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 13893058618) (lf 11476967587) (lf 11476967587)) (lf 4362592289) (lf 135805726941351)) (node (node (lf 42334217805837) (lf 3293521) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766631) (lf 16913186940) (lf 7046766631) (lf 7046766631)) (lf 5436448837) (lf 132507057873069)) (node (node (lf 86321931657349) (lf 10201653272) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622125) (lf 120960574849172) (lf 811059)) (node (node (lf 10477894764999764770828) (lf 131951865233436) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1107986125593821334) (lf 122610245099679) (lf 1720442135784439870))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969221) (lf 125357211287616) (lf 55528088969221) (lf 55528088969221)) (lf 1630403) (lf 15638257893)) (node (node (lf 3288473613) (lf 3342687) (lf 3288473613) (lf 3288473613)) (lf 1044931881915941000) (lf 647239) (lf 1957999)) (node (node (lf 30238247673875) (lf 14227767303) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 6376087579) (lf 974903)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 34638576050203) (lf 123709890896033) (lf 1157563658807279808))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (lf 125908377247941) (lf 16175145129)) (node (node (lf 5570207763) (lf 3359083) (lf 5570207763) (lf 5570207763)) (lf 26941055131685) (lf 123709085556881) (lf 1076488969238724782)) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 51133398294557) (lf 2056315)) (node (node (lf 53330676293663) (lf 16644407340) (lf 53330676293663) (lf 53330676293663)) (lf 12953493661) (lf 15772459235) (lf 3482023))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127004935774371) (lf 2031695) (lf 127004935774371) (lf 127004935774371)) (lf 127557309087880) (lf 68727060930667)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 1744981) (lf 132507057660081)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 12148056213) (lf 123709890928797) (lf 208915598884972)) (node (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (lf 4228341815) (lf 130307766132901) (lf 3408145)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359011) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (lf 17248559295) (lf 9076870068535266394278)) (node (node (lf 253969) (lf 3277139) (lf 253969) (lf 253969)) (node (lf 89464347790445215167578120) (lf 16644833376) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5167947789) (lf 132507057823949)) (node (node (lf 117108257235077) (lf 11543085063) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605737) (lf 1108007568553951430) (lf 2023651)) (node (node (lf 10478164982626875768844) (lf 98967321215016) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 3691421737) (lf 1843297) (lf 141304224751857))) (node (node (node (lf 4630618117) (lf 3522861) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552483) (lf 138551351017536) (lf 95119098552483) (lf 95119098552483)) (lf 55531042086981) (lf 132506789404841)) (node (node (lf 5435957257) (lf 3490145) (lf 5435957257) (lf 5435957257)) (lf 58826892337187) (lf 1695943) (lf 62129856897071)) (node (node (lf 100615582834835) (lf 15033171975) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 14832853203) (lf 16712130743)) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (lf 12819325099) (lf 1013431976714698912) (lf 3219847))) (node (node (node (lf 319495) (lf 3277113) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 16913031292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1468216364241534982) (lf 7449960491)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 11068532857727317475340) (lf 132506252353681) (lf 13577312605488510992464)) (node (node (lf 88520954929301) (lf 100065759117336) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 53332555767837) (lf 1007723)) (node (node (lf 35736342732817) (lf 105565196386356) (lf 35736342732817) (lf 35736342732817)) (lf 16980123805) (lf 15772442787) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059360931) (lf 14363033684) (lf 100617059360931) (lf 100617059360931)) (lf 12175328519692063703106) (lf 68727060930661)) (node (node (lf 29138736029701) (lf 3441021) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 12544200349672429731860) (lf 8892402629997261095088)) (node (node (lf 10404369013426501148690) (lf 94568469331996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228309031) (lf 8265136760400524181660) (lf 141304224768237)) (node (node (lf 123705863905425) (lf 12214460470) (lf 123705863905425) (lf 123705863905425)) (lf 4228309023) (lf 1044961022799544484) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 24741763391523) (lf 138550948364346) (lf 24741763391523) (lf 24741763391523)) (lf 17248559265) (lf 9076870067985174806694)) (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 16644866148) (lf 97318121824393) (lf 97318121824393)) (lf 14832738501) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 12214255623) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 1108007568553853078) (lf 2056403)) (node (node (lf 121506572181645) (lf 11274838056) (lf 121506572181645) (lf 121506572181645)) (lf 3691323417) (lf 53332689952801) (lf 141304224686273))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 1753155) (lf 125905692565667) (lf 125905692565667)) (lf 11953868503918561476612) (lf 136905372803301)) (node (node (lf 10805715081) (lf 3424613) (lf 10805715081) (lf 10805715081)) (lf 102815948431523) (lf 62128917192781) (lf 7449927727)) (node (node (lf 118209782161559) (lf 15435874311) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 16846151899) (lf 1117028512710705334)) (node (node (lf 14966579355) (lf 13087637548) (lf 14966579355) (lf 14966579355)) (lf 12953542813) (lf 1153045214430625952) (lf 3285391))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 15033172047) (lf 56627600613411) (lf 56627600613411)) (lf 14027382921) (lf 16846266603)) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (lf 15906218155) (lf 5704933395) (lf 13577312604388730732592)) (node (node (lf 87971199107220) (lf 13087473688) (lf 87971199107220) (lf 87971199107220)) (lf 12148170899) (lf 51132995575837) (lf 16980599019)) (node (node (lf 87046201075363972919787536) (lf 116560312827956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1135012671697289372) (lf 13134568226422340206628) (lf 3178765))) (node (node (node (lf 10268844169) (lf 3195211) (lf 10268844169) (lf 10268844169)) (node (lf 6715398561535624495238) (lf 131955623329876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1925325) (lf 68727060930605)) (node (node (lf 46731190509573) (lf 3359103) (lf 46731190509573) (lf 46731190509573)) (lf 12819226795) (lf 121510330785989) (lf 1007735)) (node (node (lf 981871590655615122) (lf 105563585773596) (lf 981871590655615122) (lf 981871590655615122)) (lf 93696104730988573316399126) (lf 9298167940976408625308) (lf 17249050845)) (node (node (lf 8265006124671624773776) (lf 123157516910646) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405471) (lf 61029942616135) (lf 3424537)))) (node (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 13893107776) (lf 29140078370853) (lf 29140078370853)) (lf 581699) (lf 62129454243881)) (node (node (lf 1433759) (lf 3227993) (lf 1433759) (lf 1433759)) (node (lf 1044931881915957412) (lf 138553901154406) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14832738445) (lf 9298240007368016167084)) (node (node (lf 7822230220957885309074) (lf 12885426183) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 62126769446929) (lf 1794139) (lf 1728691)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 4362412057) (lf 12986944727638820388896) (lf 141303956119745))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 15302418532) (lf 125905692598437) (lf 125905692598437)) (lf 13758931077) (lf 136904835899561)) (node (node (lf 14027071633) (lf 3408231) (lf 14027071633) (lf 14027071633)) (lf 837765199746654370) (lf 12396716465226540220432) (lf 132507192058031)) (node (node (lf 118209782210711) (lf 2031623) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497320592) (lf 9224371956933029675162) (lf 17181909238)) (node (node (lf 8191210140627843104918) (lf 123156845821996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980074677) (lf 6778806307) (lf 3416479))) (node (node (node (lf 22541129293829) (lf 3408193) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628540203047) (lf 15435874383) (lf 56628540203047) (lf 56628540203047)) (lf 127557309087940) (lf 16040943787)) (node (node (lf 15944596496403) (lf 3473779) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 14295916691) (lf 132507192107185)) (node (node (lf 1269787) (lf 14362542104) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 139103322218715) (lf 16846119099)) (node (node (lf 123705863954585) (lf 126455917625396) (lf 123705863954585) (lf 123705863954585)) (lf 4362592315) (lf 13134568226422339960868) (lf 3244303))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 15302574180) (lf 26940786663461) (lf 26940786663461)) (lf 1925315) (lf 59930162339885)) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 120960574963908) (lf 1007715)) (node (node (lf 18143888236557) (lf 14362574876) (lf 18143888236557) (lf 18143888236557)) (lf 135801968320663) (lf 12913153249393756454942) (lf 7986864191)) (node (node (lf 3422871587) (lf 16644489270) (lf 3422871587) (lf 3422871587)) (lf 105015911309471) (lf 108203214782563847118569510) (lf 3375389))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (lf 1441187619047604256) (lf 131407143297191)) (node (node (lf 9887797112474236461060) (lf 3342673) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288670245) (lf 125359358771296) (lf 3288670245) (lf 3288670245)) (lf 6241787981) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 10470088732) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688749) (lf 118211661586583) (lf 679987)) (node (node (lf 85837127537679366701088780) (lf 16644276252) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1107989974220062870) (lf 1008928926708908190) (lf 1720442135247568958))) (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 126456722931776) (lf 55528894341157) (lf 55528894341157)) (lf 1728707) (lf 128108608659625)) (node (node (lf 5435957261) (lf 3375457) (lf 5435957261) (lf 5435957261)) (lf 1400875) (lf 778319) (lf 62129856929895)) (node (node (lf 84022336846697872777953286) (lf 14228185172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783081) (lf 6107586587) (lf 7986798647)) (node (node (lf 86441664369572614550798358) (lf 131952670539816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11585104751532957909034) (lf 141302345474209) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3473719) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 2031683) (lf 125906229502117) (lf 125906229502117)) (lf 125908377182341) (lf 16712016041)) (node (node (lf 1812127763) (lf 3457387) (lf 1812127763) (lf 1812127763)) (lf 59926403915789) (lf 16175079633) (lf 1974385)) (node (node (lf 48930482233353) (lf 92369177608216) (lf 48930482233353) (lf 48930482233353)) (lf 3557187603) (lf 68725718605853) (lf 1024123)) (node (node (lf 18143888220177) (lf 138550008840236) (lf 18143888220177) (lf 18143888220177)) (lf 16980123829) (lf 15369789603) (lf 3490053))) (node (node (node (lf 84122371432581) (lf 3178821) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059377319) (lf 2031823) (lf 100617059377319) (lf 100617059377319)) (lf 127557309071496) (lf 68726792478821)) (node (node (lf 15944596496389) (lf 3375485) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 48933972369477) (lf 141303419117745)) (node (node (lf 50029859659795) (lf 16644243480) (lf 50029859659795) (lf 50029859659795)) (lf 99517749035156) (lf 139103322218701) (lf 208915598884956)) (node (node (lf 106113677893777) (lf 105565330604086) (lf 106113677893777) (lf 106113677893777)) (lf 4228341807) (lf 128108474179749) (lf 3490065)))) (node (node (node (node (lf 1204357) (lf 3457315) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (lf 141300197744801) (lf 8781695141208057757862)) (node (node (lf 385041) (lf 3342675) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 138553498501216) (lf 97318121824421) (lf 97318121824421)) (lf 14027432133) (lf 132507057823917)) (node (node (lf 117110136316053) (lf 11543830572) (lf 117110136316053) (lf 117110136316053)) (lf 26941055115281) (lf 999917328870719638) (lf 2023635)) (node (node (lf 10537361557) (lf 100066832859176) (lf 10537361557) (lf 10537361557)) (lf 3691421721) (lf 53332690051153) (lf 141304224751841))) (node (node (node (lf 4630814725) (lf 3522863) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063587) (lf 1695939) (lf 99517145063587) (lf 99517145063587)) (lf 46734412128261) (lf 16712016103)) (node (node (lf 5436088337) (lf 3514795) (lf 5436088337) (lf 5436088337)) (lf 58827831877675) (lf 1827023) (lf 7584210991)) (node (node (lf 118207768879251) (lf 15033491552) (lf 118207768879251) (lf 118207768879251)) (lf 97318390276241) (lf 16846135515) (lf 16577781975)) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (lf 9224227823600260169882) (lf 1153045214564941984) (lf 3227907))) (node (node (node (lf 581639) (lf 3326265) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 14228774996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15503909063) (lf 109412288176133265261609002)) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (lf 11068532859376786243596) (lf 8855446076609906966672) (lf 13577312605488510992432)) (node (node (lf 84122774184073) (lf 102264782405656) (lf 84122774184073) (lf 84122774184073)) (lf 12282405043) (lf 53332555702301) (lf 1007707)) (node (node (lf 53330676293661) (lf 13087703092) (lf 53330676293661) (lf 53330676293661)) (lf 12148121757) (lf 1876069) (lf 3178761))) (node (node (node (lf 10268778629) (lf 3227975) (lf 10268778629) (lf 10268778629)) (node (lf 127005338427555) (lf 123159530176596) (lf 127005338427555) (lf 127005338427555)) (lf 1695949) (lf 62129722662989)) (node (node (lf 46730922074117) (lf 3473789) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 12544182333624451366932) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 98966515908636) (lf 102815008776339) (lf 102815008776339)) (lf 4228309015) (lf 9298167940976811344028) (lf 139105067180253)) (node (node (lf 123708011454617) (lf 13893025846) (lf 123708011454617) (lf 123708011454617)) (lf 96111964126363120197550110) (lf 1062975421309026468) (lf 3277079)))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 12885450816) (lf 55528088969251) (lf 55528088969251)) (lf 141300197630113) (lf 1908841)) (node (node (lf 1433745) (lf 3473749) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 138553766936676) (lf 128104984289447) (lf 128104984289447)) (lf 15906480325) (lf 139104127590573)) (node (node (lf 117110136283269) (lf 12214919222) (lf 117110136283269) (lf 117110136283269)) (lf 62125695672337) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 14832345237) (lf 13087604776) (lf 14832345237) (lf 14832345237)) (lf 4362510377) (lf 12986944728738600517664) (lf 141304224555201))) (node (node (node (lf 11074084997) (lf 3375413) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 1753283) (lf 125906229436579) (lf 125906229436579)) (lf 11953940561512599404548) (lf 16175145189)) (node (node (lf 11879456905) (lf 3457381) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 53331750395921) (lf 110620845065368920025317422)) (node (node (lf 100615985488019) (lf 15436144742) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607913) (lf 14967070875) (lf 141303956300009)) (node (node (lf 12819095703) (lf 13892943916) (lf 12819095703) (lf 12819095703)) (lf 16980123835) (lf 1859683) (lf 3293443))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 15034081376) (lf 56628003282983) (lf 56628003282983)) (lf 15637995657) (lf 15906726059)) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 12470404363979179180050) (lf 132507192107241)) (node (node (lf 84122707067016) (lf 10201194520) (lf 84122707067016) (lf 84122707067016)) (lf 12550856883) (lf 68725718556701) (lf 16980599003)) (node (node (lf 88521357631641) (lf 14362771508) (lf 88521357631641) (lf 88521357631641)) (lf 1135009372759752860) (lf 107598382910851810972958756) (lf 3293453))) (node (node (node (lf 11342585993) (lf 3244363) (lf 11342585993) (lf 11342585993)) (node (lf 8486285992611741450374) (lf 16644735060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794255) (lf 62129722466349)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 121510330785941) (lf 974947)) (node (node (lf 981886983952629915) (lf 13087506460) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642841255) (lf 1826911) (lf 16980484317)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3522841)))) (node (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391493) (lf 116561118134336) (lf 24741763391493) (lf 24741763391493)) (lf 680003) (lf 62129454227497)) (node (node (lf 1695919) (lf 3342681) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 16644964464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15906480269) (lf 9298240007368015970476)) (node (node (lf 7822230220957683957892) (lf 12886007872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91880723694654925561987088) (lf 6376104027) (lf 1126035161941164210)) (node (node (lf 6375612447) (lf 14362673192) (lf 6375612447) (lf 6375612447)) (lf 1405152774043533336) (lf 141302345490641) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 15435874371) (lf 99517145063557) (lf 99517145063557)) (lf 15369674949) (lf 15638241449)) (node (node (lf 14027202705) (lf 3424615) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 15101206733) (lf 1080995317913796814)) (node (node (lf 6715326495144419672198) (lf 2031751) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466419) (lf 1810525) (lf 16712122600)) (node (node (lf 1318945) (lf 125355869110316) (lf 1318945) (lf 1318945)) (lf 12550774941) (lf 7181492323) (lf 3424517))) (node (node (node (lf 22541666164741) (lf 3440961) (lf 22541666164741) (lf 22541666164741)) (node (lf 88858040197222780681601030) (lf 15436734566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 114362498449544) (lf 9224444023324234498218)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 14698602707) (lf 132507057856689)) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (lf 12550824083) (lf 139103053766869) (lf 1135045110511911098)) (node (node (lf 123708011454623) (lf 131953475846196) (lf 123708011454623) (lf 123708011454623)) (lf 4362592311) (lf 130307766132963) (lf 3260687))) (node (node (node (lf 24740957921293) (lf 3178833) (lf 24740957921293) (lf 24740957921293)) (node (lf 2751782949) (lf 15436791910) (lf 2751782949) (lf 2751782949)) (lf 1925339) (lf 68726792233005)) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 120960574963860) (lf 1007699)) (node (node (lf 51129505521691) (lf 123155772080156) (lf 51129505521691) (lf 51129505521691)) (lf 855784546461073558) (lf 123710025195735) (lf 7449862207)) (node (node (lf 3422904355) (lf 138550679928886) (lf 3422904355) (lf 3422904355)) (lf 864796144299262110) (lf 108203214782563297027211302) (lf 3391773))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 14362820666) (lf 15235063971) (lf 15235063971)) (lf 12953575601) (lf 135805189808295)) (node (node (lf 86321394720901) (lf 3195219) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046766629) (lf 126458870415456) (lf 7046766629) (lf 7046766629)) (lf 7315529805) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 11274616839) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 122609976533143) (lf 13651140118577370775602)) (node (node (lf 10478164982626875818004) (lf 138548935098396) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9076653868811560468630) (lf 1008928926440472734) (lf 1720439936224313406))) (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404677) (lf 131954281152576) (lf 55528357404677) (lf 55528357404677)) (lf 1859779) (lf 136905372803303)) (node (node (lf 2214731785) (lf 3408225) (lf 2214731785) (lf 2214731785)) (lf 32438747504683) (lf 909391) (lf 7584211051)) (node (node (lf 10256524826167014998022) (lf 1753095) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132503030849705) (lf 104576584825608357357961242) (lf 16712130791)) (node (node (lf 10805829787) (lf 16644374568) (lf 10805829787) (lf 10805829787)) (lf 11585104751532957909018) (lf 141302345375905) (lf 3187075))) (node (node (node (lf 73735) (lf 3178809) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 2031811) (lf 125905692565637) (lf 125905692565637)) (lf 8412670172895966150788) (lf 1925227)) (node (node (lf 3422773267) (lf 3211631) (lf 3422773267) (lf 3422773267)) (lf 11068262641749675245580) (lf 15101206673) (lf 62129856716849)) (node (node (lf 5972959257) (lf 94568200896536) (lf 5972959257) (lf 5972959257)) (lf 3959873587) (lf 53332555767885) (lf 8389615723)) (node (node (lf 35736342732825) (lf 100067638165556) (lf 35736342732825) (lf 35736342732825)) (lf 12953428125) (lf 15772475619) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338443943) (lf 16912449615) (lf 127005338443943) (lf 127005338443943)) (lf 745549) (lf 59930565189677)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 46734814781461) (lf 9445818464107210014928)) (node (node (lf 10404224882845128286226) (lf 138548666662936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 139103053717709) (lf 1711436586065690716)) (node (node (lf 123708011454621) (lf 12214362166) (lf 123708011454621) (lf 123708011454621)) (lf 4228341791) (lf 1062977070778040516) (lf 3358995)))) (node (node (node (node (lf 1335429) (lf 3522851) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953460897) (lf 9076843046387410583718)) (node (node (lf 647185) (lf 3375445) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 126459138850916) (lf 92919941079177) (lf 92919941079177)) (lf 14832771277) (lf 139104396091597)) (node (node (lf 99516339626117) (lf 12080021511) (lf 99516339626117) (lf 99516339626117)) (lf 62125695672361) (lf 1108007568553951382) (lf 2023603)) (node (node (lf 14832345243) (lf 102265856147496) (lf 14832345243) (lf 14832345243)) (lf 4362526761) (lf 53332690018385) (lf 141304224751809))) (node (node (node (lf 78582687194285503361908741) (lf 3178801) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125905424130211) (lf 14227767363) (lf 125905424130211) (lf 125905424130211)) (lf 55530505150469) (lf 136904835915945)) (node (node (lf 5436219409) (lf 3375461) (lf 5436219409) (lf 5436219409)) (lf 10994736874783114616866) (lf 1958095) (lf 7449960551)) (node (node (lf 100615985504407) (lf 15301640199) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 14832853147) (lf 16577781943)) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (lf 12953542837) (lf 9445746397716005126304) (lf 3252619))) (node (node (node (lf 1122439) (lf 3359035) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1753167) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8486466157489704943750) (lf 16040960235)) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (lf 11879686315) (lf 1728595) (lf 13577312605488510795824)) (node (node (lf 720660063086346376) (lf 105563317338136) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550840499) (lf 68725987057693) (lf 1007675)) (node (node (lf 53328528744465) (lf 12080242740) (lf 53328528744465) (lf 53328528744465)) (lf 16980025517) (lf 59930430971973) (lf 3211529))) (node (node (node (lf 11342520453) (lf 3342663) (lf 11342520453) (lf 11342520453)) (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (lf 1679555) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (node (lf 120407194820755) (lf 100066027552796) (lf 120407194820755) (lf 120407194820755)) (lf 3691307031) (lf 9298167940976811278492) (lf 16980599021)) (node (node (lf 123708011454609) (lf 116560447045686) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405495) (lf 1062977070777794724) (lf 3326231)))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 13087801408) (lf 55528357404707) (lf 55528357404707)) (lf 1153027620231053472) (lf 62129454243941)) (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (node (lf 128104447402121) (lf 131956831289446) (lf 128104447402121) (lf 128104447402121)) (lf 13758931085) (lf 130307497500845)) (node (node (lf 6641530511650192507012) (lf 12482723847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446953) (lf 53332287332377) (lf 1859795)) (node (node (lf 1302559) (lf 11274936360) (lf 1302559) (lf 1302559)) (lf 4362510361) (lf 12986944728738600452128) (lf 141303956250849))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 15033983072) (lf 99517413531813) (lf 99517413531813)) (lf 14295867589) (lf 132506789388457)) (node (node (lf 14026940553) (lf 3539301) (lf 14026940553) (lf 14026940553)) (lf 102816082649251) (lf 62128917192721) (lf 132507192090855)) (node (node (lf 118208171532435) (lf 16107044871) (lf 118208171532435) (lf 118208171532435)) (lf 132503030800529) (lf 14698569883) (lf 140754200477928)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (lf 12550840493) (lf 6913040483) (lf 3326211))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 15301640271) (lf 56628540153895) (lf 56628540153895)) (lf 15637979273) (lf 16040943843)) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 14430150867) (lf 141303419363565)) (node (node (lf 87971199107208) (lf 13892780056) (lf 87971199107208) (lf 87971199107208)) (lf 12282388643) (lf 68725718491165) (lf 16980598971)) (node (node (lf 106113677910173) (lf 123157382692916) (lf 106113677910173) (lf 106113677910173)) (lf 1135012671294636188) (lf 13134550210374361710628) (lf 3162383))) (node (node (node (lf 11342651529) (lf 3260747) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707295297670) (lf 138552693194836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1925327) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 117112149942421) (lf 974931)) (node (node (lf 1286173) (lf 13892812828) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 6510338139) (lf 1153060609606910172)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3195163)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 14362869824) (lf 55528357437477) (lf 55528357437477)) (lf 811075) (lf 132506789404901)) (node (node (lf 927837191354318982) (lf 3359067) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1044928033423917192) (lf 138554572243056) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8707854109071898083468) (lf 9298226494919463764140)) (node (node (lf 7822230220957885309060) (lf 1597575) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91882494649641645491191848) (lf 6241869907) (lf 2023543)) (node (node (lf 4228112411) (lf 123156577386536) (lf 4228112411) (lf 4228112411)) (lf 1405158271601672216) (lf 141302345490593) (lf 1157563659344281824))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 15436636262) (lf 125906229469349) (lf 125906229469349)) (lf 14295801989) (lf 16712081641)) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944578930204834) (lf 16174948557) (lf 1080995317913600174)) (node (node (lf 7895918115861830975622) (lf 16912449543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691421747) (lf 53332555817045) (lf 140754200477928)) (node (node (lf 18144022470681) (lf 126455380754476) (lf 18144022470681) (lf 18144022470681)) (lf 16980074669) (lf 6913024035) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 3506497) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218610196643) (lf 16107044943) (lf 96218610196643) (lf 96218610196643)) (lf 1044949476048404616) (lf 1941613)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 14430134419) (lf 141303419347153)) (node (node (lf 32437539397651) (lf 125354526933016) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 123709890928845) (lf 2072701)) (node (node (lf 88521223381137) (lf 16644472884) (lf 88521223381137) (lf 88521223381137)) (lf 4362592303) (lf 130307497681061) (lf 3293455))) (node (node (node (lf 24740957888517) (lf 3211601) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288670247) (lf 16107880560) (lf 3288670247) (lf 3288670247)) (lf 1053962173398220994) (lf 132507057873125)) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 117112082825364) (lf 1007667)) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (lf 1107989974220161190) (lf 123710025195679) (lf 1720442135784570974)) (node (node (lf 87650737709102135901454371) (lf 105565599039546) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1581121) (lf 128108608413863) (lf 3440925))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (lf 12953575585) (lf 9076870068535266394310)) (node (node (lf 918828892453707908) (lf 3227987) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7046832169) (lf 131956428636256) (lf 7046832169) (lf 7046832169)) (lf 7315497029) (lf 139104396091621)) (node (node (lf 99516071190661) (lf 11275395112) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446959) (lf 135804116066455) (lf 2056439)) (node (node (lf 10478164980977407000588) (lf 94569274638376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4362526773) (lf 1004422578034032798) (lf 14093861976347205419070))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 16644571200) (lf 55528894275589) (lf 55528894275589)) (lf 1613893) (lf 16175145191)) (node (node (lf 3288473609) (lf 3473761) (lf 3288473609) (lf 3288473609)) (lf 32438613270563) (lf 1712335) (lf 7584211047)) (node (node (lf 87421443301523) (lf 1753223) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 14967087323) (lf 16712130775)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 11585104749883086422042) (lf 1153045214564942032) (lf 3195139))) (node (node (node (lf 188423) (lf 3227961) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 16912449603) (lf 125906229436549) (lf 125906229436549)) (lf 1630279) (lf 7449976939)) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786292772) (lf 16174948497) (lf 62129722499121)) (node (node (lf 84628054144109948558278664) (lf 98966247473176) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691405331) (lf 68725987057749) (lf 8389615675)) (node (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (lf 16980123821) (lf 15504007331) (lf 3547567))) (node (node (node (lf 9731907717) (lf 3342661) (lf 9731907717) (lf 9731907717)) (node (lf 127005875314855) (lf 16913129596) (lf 127005875314855) (lf 127005875314855)) (lf 876635) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 12544200349672429731908) (lf 9445818464107210014896)) (node (node (lf 10404368998033204142098) (lf 92369446043676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405335) (lf 139103053717661) (lf 208915598770268)) (node (node (lf 106113677861009) (lf 13087719478) (lf 106113677861009) (lf 106113677861009)) (lf 4228309039) (lf 1062977070778040484) (lf 3162391)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 16644522042) (lf 1351717) (lf 1351717)) (lf 17248559281) (lf 9076870068535266164902)) (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 131956697071716) (lf 128104447402149) (lf 128104447402149)) (lf 15906513101) (lf 132507057627309)) (node (node (lf 117108525670533) (lf 12080701492) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605713) (lf 1108003719927611542) (lf 2056419)) (node (node (lf 14832378013) (lf 105564391079976) (lf 14832378013) (lf 14832378013)) (lf 4362526745) (lf 53332690018337) (lf 141304224686305))) (node (node (node (lf 9463472261) (lf 3211569) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 14228676692) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021381) (lf 15638257833)) (node (node (lf 82209907429036952849055752) (lf 3391845) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10994736881380318601250) (lf 1712209) (lf 7449960495)) (node (node (lf 118208171548823) (lf 15301927012) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 14967070931) (lf 16577650871)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (lf 12953542829) (lf 1153045214564843680) (lf 3260675))) (node (node (node (lf 1237127) (lf 3440955) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 1753295) (lf 1368103) (lf 1368103)) (lf 13356277897) (lf 15906726115)) (node (node (lf 14161191059) (lf 3441009) (lf 14161191059) (lf 14161191059)) (lf 11611234469) (lf 6107603027) (lf 13577312605488242360368)) (node (node (lf 720660063086346376) (lf 10201096216) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 68725718556749) (lf 8255135803)) (node (node (lf 53330676293657) (lf 13893009460) (lf 53330676293657) (lf 53330676293657)) (lf 16980025501) (lf 13134568226422340206660) (lf 3227913))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (lf 1794253) (lf 68727060930637)) (node (node (lf 29139004465157) (lf 3539325) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 12544200349672429617172) (lf 9445818463007429755056)) (node (node (lf 120409073901723) (lf 102265050841116) (lf 120409073901723) (lf 120409073901723)) (lf 7986405399) (lf 9298154428528259072156) (lf 16980599005)) (node (node (lf 8264866511433774596240) (lf 14362787894) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405487) (lf 1892455) (lf 3408153)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 12885549120) (lf 55528894275619) (lf 55528894275619)) (lf 565315) (lf 57731273498665)) (node (node (lf 1433735) (lf 3178841) (lf 1433735) (lf 1433735)) (node (lf 792726454291169416) (lf 16644882534) (lf 792726454291169416) (lf 792726454291169416)) (lf 15906611405) (lf 9298240007368016167116)) (node (node (lf 7822122132367603810436) (lf 12483354682) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695639569) (lf 189122443157528) (lf 1859763)) (node (node (lf 2214846491) (lf 13892911144) (lf 2214846491) (lf 2214846491)) (lf 3557105689) (lf 12986944728738332016672) (lf 141303956250817))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 15301640259) (lf 95119098552453) (lf 95119098552453)) (lf 15369609413) (lf 16712016101)) (node (node (lf 11879587985) (lf 3359079) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 12396644407632502292496) (lf 132507192090799)) (node (node (lf 118209782145171) (lf 16107233392) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607889) (lf 16846119067) (lf 140754200477928)) (node (node (lf 14966841503) (lf 14362705964) (lf 14966841503) (lf 14966841503)) (lf 12550840477) (lf 7181475939) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239724199971) (lf 15302516836) (lf 30239724199971) (lf 30239724199971)) (lf 15638077577) (lf 16846282987)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 14698586323) (lf 132507192107217)) (node (node (lf 87971199090824) (lf 116558433779736) (lf 87971199090824) (lf 87971199090824)) (lf 12282388627) (lf 123709890978005) (lf 16846250171)) (node (node (lf 106113677910169) (lf 125356405981236) (lf 106113677910169) (lf 106113677910169)) (lf 1564735) (lf 13134568224772871192612) (lf 3211535))) (node (node (node (lf 6198790635083801870468) (lf 3293515) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 15034138720) (lf 1384489) (lf 1384489)) (lf 1794243) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 121510330671253) (lf 974899)) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (lf 135802505322663) (lf 6510338079) (lf 8255299679)) (node (node (lf 2886000675) (lf 131953610063926) (lf 2886000675) (lf 2886000675)) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3244315)))) (node (node (node (node (lf 872488965) (lf 3244331) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (lf 1614019) (lf 136904835916005)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 1044931881915957384) (lf 16913465468) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 663631) (lf 9298240007367613317292)) (node (node (lf 1237015) (lf 1695879) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 6241869851) (lf 974951)) (node (node (lf 6375596059) (lf 125355600674856) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 141302345474257) (lf 1157563659344150720))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 16107044931) (lf 125905424130181) (lf 125905424130181)) (lf 15369543813) (lf 136905372803241)) (node (node (lf 1204243) (lf 3539303) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 132506252353741) (lf 1080995317645164718)) (node (node (lf 7896026205551422750854) (lf 16912539772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959857203) (lf 68725718605909) (lf 17181909224)) (node (node (lf 35736342749213) (lf 131952938975276) (lf 35736342749213) (lf 35736342749213)) (lf 12953493677) (lf 15504023779) (lf 3457285))) (node (node (node (lf 9740061023700435124228) (lf 3522881) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100616656707747) (lf 16107823216) (lf 100616656707747) (lf 100616656707747)) (lf 127556637982856) (lf 62129722712165)) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (lf 7449468971) (lf 14698569875) (lf 141303419347121)) (node (node (lf 50029725442067) (lf 126454038577176) (lf 50029725442067) (lf 50029725442067)) (lf 1387137825643986964) (lf 139103322218709) (lf 1711436586065690716)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 4362592287) (lf 125909316706469) (lf 3326223))) (node (node (node (lf 42333143932933) (lf 3244369) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727649128487) (lf 2031830) (lf 57727649128487) (lf 57727649128487)) (lf 1679437) (lf 139104396091627)) (node (node (lf 117110136283283) (lf 10200743943) (lf 117110136283283) (lf 117110136283283)) (lf 26941189365801) (lf 990909030104334484) (lf 811091)) (node (node (lf 51129237069837) (lf 126454307012636) (lf 51129237069837) (lf 51129237069837)) (lf 1107989974220161174) (lf 123710025162911) (lf 1720442135784570942)) (node (node (lf 11208532131) (lf 12482895930) (lf 11208532131) (lf 11208532131)) (lf 4362592305) (lf 131407143526567) (lf 3473693))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc61f8809c97732ca459c8ba51712154c545439d80b2015c044800300020e7442287a50fce0492449c8b311a6224a5a2c6130c8218bc31d8643152e27745488a9b0b6a17541e188af153e1ee43348b44975b098c5accbad07e60e0e3868382969f097c1aa837a9657056408f80a7014a027c0118021004a007c02a801d16562d3c00f80250046029c5ac8bb90c8218bc31d8a251446174c5104bb9803a015400f80250042008c04f80a5014e047c0ac8b2b16b22ebc5134bb785d62ece0d4809c800b1fd405380a50112008c0108025003e000c5c4851f0aa200125d7c9c9123628640aa8baf14422e2c5d981d9013a0bb41748325053a289412682050ba6288c5dac7250c112ece48d8a19142a05d40f8809906722ec639f873b0dc62cd6392872716692ebe48d8a151726286c39f8ba51712287c2a9878b14512d6600f80250046029c5ac86410c5e18ec3218b98975b0fcc1bd4b9996ae2a425acc055023e007400f80250042008c04f80a5014e05645958b590b962e2c5cc8bab86462e3a5d4c41f084211b451584cb08b92e660098051049a0a725c7c15503ae2e9c04e4b5980aa047c00e801f004a0084011809f014a029c0ac8b2b16b12e061918263053d00160028169058a0cfc413835f0f8220e25accb8f16b22e7c5c04b5980a22d625c0cb2917222e645d28b81171a2e9e25384a908c12e962a48b8897332a245298b8c971306243fe87bd106e22441af870309d92e060aa81d714c629cc04e8b490646006c11682a096572cac5cc89ae96ff1f1c4014b2b96562dfc5c48b2b17022dfa5d1c8eb1743234c4134b8197022e7e20f842108bd2d3e5a789af1366242c4d88b8d13812e7621d8b330bd12e365948b6b17192e6e191809c97332df44e04b97919a2e5647388ae972710ec0a98b330bd203e4116801a9723273c4ee8b2916d52e3e4978a5714422e360aa81d7013a0c8c5c5c2a1053e07fc1264b898c8218bc3218b56970b2a642e98a9c97032e145c04b878cee154c5b4cb6905952e16028891b16b32d6449d4b8182ea2d6c575829d05420d8c17480f70036081c1308b8114320ce4513809d0e7e1cec0aa87890e0e06a41d583d097032df41998b579536174c54b4b2b963a014411e863b16ae2dc42f3865d17020b2c41387c10ffe06242a9854d16552d5e31d823d054200645ab8a1497032c7431d823d05420ba45c0833916fa2e0e1e18a9e97030ccc3438a2896ff28845488b7d8c861cfc5bdc41102a92de602c805701160224409c36d10252dde26b84fa96eb241c4cb8993134a1cec58f87250e4e11345b9c46108be122c2224b718e2a1c5c2e1801b16df03dc06a4b6d8a9a0622599c7150b862ccc27e4b6b8c6e1cfc39d87970e4a1c9c226846108be122c2654b698312209c46987fe96cf26c44858b5b13512d962a9876496c7112c3064b618b6a2a5a5afc7e911c21fd25aec0ff165d2d665ac829e96b72ab407b815296af0c8c5ac893b148a298c5ab801a96b31cfc209815496af03dc04e81d702992d56321896296a72d4c194832d14492d4e4d78333137d2d463d487e902492d3e32189c0969b18dc39d4b4b80362d2607c8152903b238440e4b478afa14e25a2c8cd0da12c664ee8b1f14e5119e2da85d6800b022c002881d08ce2c625a1c9dd163a2a425a0c7890e7d2cfe58f822b01ee28be517801a967b130c2304b3b8f161cfa552c9d714722a9259cc78d0e7d2cde26185b0966b11342304b3381f2006a597c4d901a9174e2da866d0c2a0b2c59785d296630b2c2eb8b2f904a2cb646e88b096472c8c0aa4b2b963e29ac50d8b2983d60552593ca9114f22c96393873a9647263c0f5899c964327244ef878d13b92c7e0858152963b18ec11e829c96370ccc376446788ce05841574b1990e21fd40468089000e000c0b482ab08d1204e00280030002048c12d87eb118e204a58bc7290e712b8e5718402962b2bc44514b138e4e1ce2588c8f311952c3e1f08780961b1aa43518b0b811e11a43eb88e110e12c261be8381036604f2583c70d06c52c162b084fa9607157c27d48a9915622a22f1c5e309f92c062c988e591ca239c4524aff89aa143a57ec61315d12bee56488cc95f31b2c3be8af795e2232a571cae311e122ee46e88ba95eb18e42f34af38c261cea578c8f311e12bbe1a5837e95db1d5438d4aeb86a20d3c00d4ae98d4e1b2a573c233048e006a572c3570035210646e884095c723cc42b483d8f8e20f2570c4d50a112356382876311aa2b7e47988e295bb2b3441d4adb81f2136427d4ad98aa61d8a56bc1e901391f2e46a870480bf023c02f87d511be1f2a3efc86d0f6f023c3db87de95ab15342c941b982b206e2569c20704e92b4634582430bcd2b3e55888e8959b1f1444a4acb90b22b2647388e4958f1c8c2da821d04aa17442fa8ac5915a2b0e47988b6907f23cc41f4ac1801600541254abf8c7e1cda55ec189030a01f40ae815b0f5b002404787a711c21f5a3d5c0090f5a1eaa55dc8391573234c459485f8f8e217a447c8e7111d2ade00484690f56236c4394ab58abe1dd2559c47b0add2ac63de8836955f1d1c3b0482d8faa237c4164aad845608ec00d4aab8c52099c14f447988f2006a554c2590d5217d22a5c4b10a961662553c43b09f12a9607b81070456006a551c38713b92a861c3838f128d) (ReplayFast.packedGroup 6 0xa7415085e705d21ffc1698338840b015c002839d0e761ca41c38948800b081405280570112008c0108025003e000c00080050c2618bc31d8643152e2a442da85d5116222cc3de87c10ffa20e40c4835f0a3e0cf40b4c33f02d22d7c0914005873a0ff40ba811f013e01540028053012a24ec230815503e2169439f400580aa08141ce8b9f003a00145ad8ba706ba0ff40ba811f013e05545d4829b03e202640d4859d17160ce45a787ff000d16765d38b9f04520a74150825f065a2a945a180068537007402a811f000a2ea4102839d02aa2e7c5ad8ba706ba027c0ec809d053609745c5829d05d6080c1bd800716862cc439f4007870e27e2002c055003e00940108023014a08145d38b9f06ba05d408f809f003a05540a98005000e046c11c8015019e0a7415082e9065a02740ec81ab011a2ec4302873b177629ca046cba708be118421b84ca800f001408f8055003e00940108023014a08140a9835d003a05d408d80cf002a05545cf8b7900ae027c0448003000228ac5b98447177216240ec809d06420a7c5c98265089a04943f387e90f4a1ea444b87f510e2145c0038b4b167e14342ce873c800f0294046808900460084012801f000e000c5c4851f0aa205a4234833f06be20cc41c883b0f921f043e288b71166225427586f50dfe2f0c2eb865f0c8e17ec54a4bc3951e2a3435185fa97732e7c5b98a2b02a60d740ba811b002a2ee45a18b4a97732e945a18a88800b08141ce80a500ae02240118021004a007c001800117722e245e18553000a270459d89c297730d7400e8175023e01540a9811b002a2ee25e1c0a500460084012801f174a2a2439d83870e5227c25dccb4b0e761ca45dac38713d92ec6226827514d71cbc2864005870e00145358122973b2cbc1b14b9396e6130c231844508e2124c37482f70c061b025c2c44b0e56143a5b3c7430cee1d825adc43b173a08b400d8b5781f22b1626c84fc8dbf076404e4205814e029404f80230042009400f8055003a081436f86431275209e3a387628dbf184c08f86410c5e18ec3218a971522298c4ee8b190b6a2d5c2ea89c111621ef43fe8155104e0c8436f4827846a0a5c5228a6302aa054c07b801b04ba1b7e04e81d9151215240c44205873a2de40ac811f013e008c0128055003a174c10286df148a277411a829d05420cb454d882715222c7c522815316e603dc223801b04be09844fc8a970e4616d430a85f7158a1752413cb7105a6179a36fc3fd02ea1b7c2e58827045208d45d489cb139e2d0c5b94b518df61d8a413c155053a0a84174832d104e272c4e7809d03b22a945a1c73b167f1c94393844c954b2f0c5b9482782aa2c7c5158bb88dbf054c36f823915491b7e0a98155053a0a8417486df1396275c5c9873b178e046a36fc2a10e761c2416985e714ae2ee22e9c91d00a2014c4878b1d163e2dca102c01d00aa007c0128021013e029408f839d17920ff40ba80a700461b7c5b38b43040a29145ad89dc840b172c1458175104e055419c809905da07c459f824d13b608142e98bb513b12cfe0a98b3f0e762cec5c3872517092d0e1458b4302aa054c5528b1d1396273c3ff873f0e760ce43928727013211340f88b318b4a118236fc01d00aa007c0128021013e029408f8159073a2f241fe80a700ae02340448023000e000c000829d05d20ce436f8827138229144ee8b19170e2bac54f836301ee0ee400d8a0f04c2058454b85b5166219e4332846916a221c2413c5cb104e273c3ff4827963e28ac3ffc73f0e761b8c392872708c6118420f844c8dbf1b7c4e08a91148a277458c8b710bce197434382cb153e209c2a987c10ffe062236fcbb10e7e1cec36f8bcd8e12179a5d8ca5714722ec25e4c3fd02ea2f245c58aad853e0144150815301ee2e7c5564bc985420a7c0ff8051047a272c4e789dd02aa1cfc39d87250e4e1ca4226827508c20264595c5a503e10e7602b839d16aa015c1ce894d003a015400f80250042008c04f80a5023e05645e4896312aa24044a88b2b12ae2f1639f873b0f321e5c3928bc496572e242a98b2a97932f244b14ba385962e8c3b04bcb91a623aa597caad06c22cba5b4c2a1066625841e189650aa619c45b44bc9920225444a38aeb129a190c39f873b081e1c2c1508aad06c203525e3c0150e4a1ca413a4b2b967225921cec11f014a027c0118021004a007c02a801d16560e745de4bc1887617a214dc2290642097414d4bbf84be0d541c04bbd9236286450a8a270c8605545dc89c9177a02740ec8a1f177e0a74150832d1782286c5d4873b04c22f16393844d1787118422f843509952f065d289c8977f246c1148ba9174a286a5deca191236289c3218155177227240ba8099064207c415082291752286c5c48553167628a25dcc235053a0a8439f82e9065a0f3404e81d90f412ea65a48b8f973e006a5c0cabb0ba928ae2358a2b094e12a4222845c873b015408f8b2916560ca4052809f00460084012801f003a0e741b3864314c624ec5448b811696055411481d7052e097404e4b81814a008c0108025003e2e92535c8e10fd10d9e08f8b2906520a8414f822900a22ee45c78b8116962ce45d489ed14d60d9c4008bbd06bd2d2e5228b4b14e52ef63e2883a97532ca45a4873f00361e5c5d44a6b94d62db453a4bb996522ee45ddcba51511)) (q (ReplayFast.packedGroup 6 0x84012801f00aa0074000820502ea2df2102c11f06d62dc41ae820512762c6451383bf168a0f0c4e08a9f170e2a4411e8bab054108163218003040a05542098aac86d70ff408f8b71040a24ec522815301ee006c08f81810ff61ee442c840307ae0dac3ff4205963e0d743218b9f174e174c14d4001803a015404f80a7015200040ba820506dd09760c583aa840b007402a809f023e000410289dd00aa047c04f801d070e27e4522893b14c605540a981d301ea027400d825d06aa0e0428fc72f14fd08161fe86430006148c0a98b9f174e041428f8add040a1e8228fcb9f00a2014c14f8b7308c21b8c046436783520fdc04e416584c60fdc1bd40038c861cfa000c0050152029c052809f00460084012801f00aa0074000836f023e0d9c00184e102aa0594531893b144e2d2c0eb809d0646097458882970c8218bc31d8229173227020b2c1550c861cfc0b280511236104c14f41658c862e9c5cf8b4902c9000e08f800314e6289c5948bba8007047c3218153173e2e9c08d801100062e345d789ae86cf272c4e7890f13ba27243218b9116521cfc5e289d713aa2c843cb89d10a92276c0c186690e86200c3af87c711dd048e55887fc8007047c1b38bbc800300044b58983070e2db44b64001800a047c05380a500b2015c04f808900460084012801f00aa0074001800103021fec3dc885908060f5c1b581230fce1e94422839b02aa054c28f811b00220054066889714c62d2c4fc8ba506f62a2413186de912f190c5b689ed174a2e244f88553167627ea28fc4e10a3e24ec5a587ff969e27e228fcb490c862e7c5d3873b0e52244c0b2c01b112e1ffc5884005823e016402b8055000a147c4b3894302ca2dd44c44b938c7a1cd20b2c05900ae147c4a1800512ce047c02a815302aa04140ef899902ca263a28fc00502b2047c02b809f00aa007428f8b931282258c575c90112a22bac4aa8643173a0f0414d4b9d82222e725c9c51f000a047c04f8055003a2df65b88b758206054a5b8c973120625d44c18643163e2df414d451f800a02a40538057013e015400e851f06de251c02b8055013e25444808955129a258c3218bc512ae047c5bc80a9014a008c0108025106b1cfc59c879912ca256c2a3883506bd2dae3c08b3595e2238a1b7c11f06de2dd2588c29f03fe0a823d4c5470b310dbe08f864316e22e7c5d381550e7e1ea41028b6d166a2ca40ef81d70826240c4c0898512da027414f8b6b06da0dbc1328b7312fa25fc22386690c2a16d436885f7116f2c4445b4b358c86081459a4b7986760cf419f894912961ca444ac3ed06fd20d641a883b0f721f1445288950b2a13b42b984cd12b21c9c2864b759306289c0ef815496e3190c39f8ba7173e1e5c48d8add12e12db63218b42965f098c04e451f80ae147c4b189778c862a845a189488a3f001408f80550a3e190c4c18b6d020a054a28fc005023e027c02a801d0a3e25dc5cf8ba702a62cbc0828387130625b45a1c7290e7525de28f8005023e027c02a801d173e2e9c4bb8165165f243c56e896a92ef248c4bb8add82a6055407a81d30036027412e87f5864a0a7a28fc005023e027c02a801d0a3e1ea65d38b9f02a6041448188971305148e0f081548a3f0ff4002811f013e015400e8b6d040a2d0a0b2c00500ae02240118021004a000c000838702461fa43d487f502ce0594291851f067e13b456e835e840b08145974b6d800a015c044802300420094001800113ba2a8c09187e90f521fd40b381650a46147c19f835f107622ac539889509d92d6e1ad835900352d0e0aa8b35974e2e7c39d873f0f4207842d2890316692cbe5d38b9f02d22dca591c22d053908165d38b9f167602340b4c053168500160b4820500b2001405480a70046009430989a50c7a18ac31b89a31342267c2da85d5115e1ee446686d10cda19a45974169840a016402b800512862de408f80a500460084012801f00aa26240b489a50f93263c309863d0c5618dc59189a31342267c2da85d5115a22c43e487bd116e1ff45b689a70f1a1ce438e86a70be905a602c8005134a08143098059000a029402b808900460084012801f0006000431586371342267c2da85d5116222cc3de87c10ffa20e40c4835f0a3e0e1c0b4420580b2015c0028943023e029404f80230042009400f8055003a08145984b558b7e1792598c98f120e265c4c989a516522ce45918b6b134e15345ba89891712266444b87970e7d081602c8057000a250c0ac811f014a027c0118021004a007c02a801d04092cbe4d383cd130d28ae47387fa840b08144d28a2b13121cec3948ae7870e262a515c9a502a6241c4cb899316ea03dc39f873b16e22b9c59f85e70dba1182102c9a5120e265c4c982051332225e0aa8b430e7e117c230843b0b4a2a92102c9a5120e265c4c98155040a26245ba873f0e762cfc23085a5011908165c48ba50aa6267459d89a6800b015c0028b5500ae001410289628e7b197437446478d0e179a302c2350b3b0cb4150448b892612443ba439d84ce0a72102c057000a25544808951073a0ff40ac811f013e015400e8205128e2bac2ce8b430e7e1cec597845f08c21c1c384870b0e4a1ca414e82a106c6122c17487ff09ee0ce435f8ad309960b4c32d859b0a7211f22cec955120225441fe829b8e761c2459f8b73047a) (ReplayFast.packedGroup 6 0x2e400f4b1d80ea2c7212dc04904b5134e20d84d28973127c25c4433882e10ca359c4a50d6515e625185788863105c218405d808a0172030c04500c111260258448896f127c25b4125808e04925f2c4ad17c92cfe3ca8ba495a71ca457748b1895622c2265c421167d01de0268076894f129c265413d809e04f209fc04f027d04ee027813a8d830bbc569427380a209ca138c05104e109d602882748b0712ac2c146bb895a1aea35ec4ad0d791afe25686be8b0f12ac2c3458589561612226c42108990bce25686c085770bcc15d40a9895602a2613c6a7184b16d42fa4c23973a1d8a5d5c72b0896181a429c44b17551f6e3ed808e87d71dfc36583050efa1b2c0d0831710a60faa3d3c7a700112ede032829690a32184428484d91e6213205bc0b7176d30862e1820c97e31c042e84871826e0dfa3e5c8f30f95126623486b310e22384462403780de2fc40ab8499006e021a60fc5730a113076397813906fd306e006811a983308dc14b4c1780461d8a60ac1310a15245e48b809d06a6013c028837a922f280448b4c1380ea055a608c68b0bd91446097857f0a17142c3858510981f1d0c3b14c038e56112c288485390a6023a3edc8c70fb52fd65fa8c02888b107c2224c0d82ea15ba605c44b0a113026095850c980f04c42864b2f86fe0df40968b2e97ef111c5fb4c0584c60df2601c6ed0dde125c326847c980300f408d4bff8a52149c284448d8922123422c4bfd8e3214325fdc10102ad2fe61fa83f301392fde213845897eb107c210845897370cc45cd4bf3826205525f8c06f01792ace2388ab297df12b425386ec97db19dc3388a8e97d716fc30345718c6617922b5c57108de15aa5f4c11f0a19245e48b809c97cf15cc2864be58b7e170436046598e5e1c6a15dc65905752f8e19a8be180e60a7a5efc33f06bd2f76474875e97b71d0c3c047a391be1e8c004486591b621925ecc075053d1f3e46d87ce97af1d0c3af4bd58e0e2f4e346877497a3143c28884db0b052d0631f8b40979f1d1c2a6876290f321e42344bcb8e762f2639c8bc78c7a1e825e2c70b09f12f0e2ad853897670e041bf82f517652ef61b18bbb8e3213f25dcc6fd0e021d945d8c8b30ba12ebe3218bab80ea117a5d4c6a3156d2e9e2a384e8974b18f439f4b9d8df613a25ccc7650047008c2744b918f321ce25c6c76115f61b425c4c25f16110c6e18d882d905a023a5c3c1c70b312df63af88b3979622ca3f9c6690ec11fc646e87f08f8f1f1c3f947d78fae023a5bcc5b50be52aee55d835e96eb0f5c20a4b7184ce0df25b5c70716d31e3439b481791ba205a5adc61d0bcd2afe3c48abe969704dc1c0487390e611a25a2c7110e0e2cc6098850e965716d433685d089d7175437f84ea965318dc39a4b1f82620dfa311c6230bcd2c6621b85e495d70ccc3774ae58c821bba43ac25f06f91ec623487b110e920de12785f68f8310fc2f447bd906e20e43de87c111d222cc3b286f90ba12b7e1a5838095af076456b4add82620e02556c5bf0e56112c310860c954b1d1c1f0872116d61d824bbc5d10df21d820b8c71b0756135c0d681708f4b023c3ea87a510f612da429c7db118e214a478c639047e0a72458c1ab016e0272457c44109f1225e2df843b0c4217a2448c23f088617a2437c67f0dc921162bd84db0a1120d6096809c90272b7c426480389ae13e23e4c8f111e620ca3dcc32501391e1633e87838b821792371c10909f9104e035843d08bd0fc619b832701390dae3d2886f08d10d9e098844b0a1d074e2da85d0830718bc22641818e861d82091c33f06be2b3c3b040a9836214cc2c140a7849e099c54b85b50e3e17d2052c7850de21e0a046c74d0745022e37b86fd0f0102264ee821f15210096383873a804723a4010c8dd1121007e0d38b2a800b0ca41f8400180b2015c0008943000a047c05480a7014a027c0118021004a007c02a801d134a02344d380891312054c58f81031332259c2a981830ffa1ef444888b109da1bfc4cd87270e76184c31b85d5133d022602c8001003a015400f80210046027c052811f000a015c4a189a502460164000801d00aa007c01280210046027c052811f00ae250c4d2808b0112263c0aa81df12ce2cc440987c88247241c4cb899302a60554091896701ea074c00d809d070e262c394841304d20e02091c907132e264c091898d16b60e1c4c5872906ce0dfa046c9a5132e264c04686130c7a18ac31b89a31342267c2da85d5115e1ee4466836a811b1cfc0b48b3b0f1202345524001823e02a405380a500ae027c0118021004a007c02a800103021b8c4b1480185ea0a7a3ffc43b0bc91fee35386c88fcf1cbc1bf47c58896144a371c94d12aa24044a88643178a255c37189470fce25941e083bf128225145b48b870f891f9e3218b388f8b08f44ae46e392a224044aa8643178a255c5bc88348303015c0008005023e029c052809f0042007c02a801d0302258a36fc5c30bcd0a6e33b8ba2831b21c423441818c8625dc14d89570e761ca44a483db031a100c4a0885d0302174e3e28800831b190c39d870b15d604440c684fa853724044a8864307fa2554270829a8a4708f41b1441386aa2b921f8c229052d0fbe2b3836f89aa13ea1b5c6a70d9d048e19f835f02460602102c3ef07e10006002811f0152029c052809f0046))) (q (q (ReplayFast.packedGroup 6 0x26343a6898f0e520d944c88995168e2d344d0899f0c2a31fc353871f0b6a23d447c8b95101617cc2fa8449049e21b4415837d070220540d983fb05aa096c0fc81f51012174463284cf0cd621ca640cc811285320e0078019002e21da640cb5f072a263a63fc3d9185d31ce3a687ca96bf1e3458b49cb93962d7c4fd8a9f0e5231cc54e8c758c7a1cea639c9fb142231d46394c7d8c562a6263acc75162d31ee31b8a9298eb31d4186831513860efc5144c7592ca31d463cc399145131d662e861b18ee1e64545874d0e522994523893d0e7618ac54c86a70e3e16d463c824f0bea22e4561880b172a232c47c8c650ba21b3c63a877d0cd612d41f18a3898f31ca41a5840906f931de10e83bf138531d66178b47153131ce4b2839713bd317661c8a9296bf2d7c62e8c6a98e30e5c4b14c6f8e3e2a5a636c6a70e3e1df2635c96318d30e5c4ee4c67886e17aa632c65f0b6e1742631c4cf0a7a13a2630c6a50cbe1b2a62fc3e50f0115c621b857098bb258c1e18399144d316e21b86210bc92be630c86a715f131661cc896298af05642b9853898ab1a9c6178af795ee1b2a5f7c4db14fd234600788d096bf272c5f7839716bd314e1eb8c2e93cf28644f3492b801e24aa61dcc3b0a1d31461ee83df0f75313e2da86170ba1313625c8c3586d621ea5afcb5f139630d458b89c50786278a625c6910d0628564e78a14989308742e84c4786fa0e040d98c45819204f2621c1cf038a25ea5afc9cb17de1e343c48b5f07322892620c88f09dd2d7e3c689cb186a278c5908b5f0f1a288c3538619187228842da83cd135e0c3461fc21d0cda174461ecb970d9530ee09c85830a1130e63948b4c986f1454073854909d130d61cc8bee98670bd41394c318b7e187c2f34c2f8e9a2caa616c43f0bc930ae303860d0d7b0bdc35e4c29889616fc556860705ee1af4138864d03fe179a5f7c94917de2c5c3c6839312992fbe4a4894717de2c5a5facb95119a2ba25f7c94912961e344a6874d07b21e343c48bef129a258418a87290d4e186459588f9101a1b2c39d863712ba19b41e6894497df1ca45a3895e97871a940c64b5f8e522d1e315873a96571c7c353877e9397272c1c8896494931c8c12a86170b6a17da522c727172529060d781b70a71247e007891e947b0e444b14a398aea15dc58549cb92020e444e54121854e16f43ee40c789a204840634a35861601ec1654a33802e2202517c4d109d1285600c8017001e222a4f3c019002e003c44c49cb929a0f0c1c48946821b00e444f40fb821a03ec44f49b189622c2a4c9c4470a15002600488210559030e061816716be04924b9c44b0c0e1c54284495195e21dfa495c019002e2212491c8e70e71234600c88d0923f006400b889e923b2c4c54047ad854a1eb2487c7271501242e18686d0920708745954901871a0e3c4a148f38c9a1af2473c7250e4e29ea470c2a70119237e0d680d1027d0ac638884fa82cb0cac1908916829b0d4c158822904be0834384838106fa04b41fb809d00de0cac14b412781f204a4093814d02ca01bc04e48dd80e2131c05e434186820d0c3d548db80ca02f20b7c4d70eb205bc2ab8b4686b716e43e5416b933e19a44d1412786b61364093816b01a9236638884fc91af1c6427f48d392ce087c4be460b8c161c2430748d1802e231a091c747024505a62548168803724dc00d48c19256230245ec93f117922ae48088aa913f24ec44f489d9226227244cc91b1131222e487888a918f248c5174889924e2222443c933110d22164818884910324bc4404877920e21da42ac90b10a9230e3a98bc2830712a40c1447d923e11f2210c0530841132e25484ca8d830144360444d89521132224c4a10832112223ec91d08f9006600c847c801f003c23e4017802e11f200dca410035230651a801a917b292400d48ab92a2006a44fca45003522764f3801a9133285400d488b9396006a444ca330035221e51e801a910b25cc00d48819472006a43bc993003521564d8801a88ef11dc00d44218842006a211c423003511b6236801a883f107c00d4425884a006a3dac8550f69212e42a884a90472154411481590aa20523f6c8550fd911a644f8468811f227c0474009913e0022435c89f11011f4e44f87d28f5f231c3d744d391b6134a430c8db1131211e46d88469023236c408482b91b621aa3f0c8e10fc10636470818c8f4f23843d347c391be1f0a40dc8df10350b9643082e483fb21840fe481990c22062414c861105100b646e802c9013239c40441a39156068a3eac8ab0fa91ece45587b2900b234c40247d991a61f623dfc8d30f7d203646988d09017234c45e464b91e6192a292c8f30a491f7647987dc818f23cc063470591b21c12404c8d70e09192e460864a900b230c3254525913a1492269c88709a51f9644584d28fc7222426947e1910a134a234c87708d10b9641582e483fb20340fe47dd901207f23ecc80b03f9068e40281a2818f1f9406340af8fc202ba3eac7e3015d023e3ee808e8f871f5404747bb8fb2023a016c7bb00591efe3df802c8f671f0c01640098f6600223d7c7af00111ed63da8008973f2fbc5fa4499894a1262599c42516652dce5cf8b72958f185c563405f808a017a0b4c42102d12aa63918aa897c719045f14bc389ae2f0a0c1c421030505961a98164803f) (ReplayFast.packedGroup 6 0x32b2582c7990e7d04ee0da813a95ef1e645894a0d89b22c12504c5150a8e164a502c781162a164a4e3c1111609263657b877e92df2cac3538af687d70fac4f08c3f142228144c6896f13fa1d0c1ed8c790c2618f431b862b141a2824505831516561a9c3348af692df28144c683eb13c230fc508872118f2184c31e86370c5628345048a0b0cd2095435385b5196217d445c8b950ba2087c4b789c698f331e439d4a05940a34d63938ba89a672cd45954d318c5a3342697c6390e7534b638584fc9a571c9430f873a8c631e54318873e83a719a410f81d29a5318e439b4d27965a23a40c0434386861e9a692c6190d521b3a3a2c6610e8a1d82691c43b0bd934863558d1f8d4a2c2a580cb010ec53476018803d0539344601a8041053934360e38ad493ff0be41fd43eb87d6283448ac72918e90fae5028d110e521cec3098c3f14221d0c4fe872906ca24544ff8cbf175218ac504898d141619a42da86a70e3e34344568b2d15e2233c1f54cef99de2292688cd111685239647287669a3714341c082f5036e0fea312c6250e752de630a871f0d4e2de2613c615184d3466085824318ed34463948c3f14222d1c31b8643141628244c686691a21345e2c487a09a2b18ac668c7250e75280e459876692df14ec61f8a1119a2281c2a3854d140a280c4b784d5022213ea668c79919a1344e2a68c0e9a230c543098d0f8d4e3352686cc3f142233242e889ad043e0efc4e34d0b8a1e14240da80c902753426248844499db1b144d887490efd30fe63c8c3e99c7142c2878bd10e3206dc60e4c3f8e76184c6718789141a2d1c50586a719da27f43218637131a282418a83930b6a271c1e68c3f1359341e1338ade9a0b1f0c3e880829a07055c064813e9a03135427c4cff8d4e2cac0528749147133f608484fd006a054a67dc55b09f533e63a5877c99ef10f427c46e3887a1b8a4d8c4b5136133d637f85d685db1bbc37282ed05e533c637786e505da2f92627c21f189d33a667486ce99c733c44c6864319c533ce33686ca99e333b44fe8b17071a2782677c88f09d133b66738a0499d71fec674c8b70be5047659688cf0ff5046608c800b0239339e3938ce58f1a1ce2671cc790e6d338631b85e49927170c1198bc097130d3c5c44c7d8c861dc439f4c7b8e521dc439c4c7786c62ef41a8834f18ed31e63938a048c8f18d43234c778886107a631c15502a6077408d4ba98c861cea565c1bb02ad008e07385530046327a49ec3110ce2100c5658760914f0f2c4d748958dea13442fb87a710d2112240aca15072620523dcc3350f7107f667081fd123a1e6463c42dd86960df216ac3531129084e58b89fa83fb338c4fd872903fa2a7431f89a7073228a43cb873883fb31f463d8a8b0a92071c28a80e70c262994523893d0b6a190c4d383970732277c5148c770d4e1c7c16a84b1096a084c2c985750aee228c45f88b91176223c5ca8c9311ee30dc63287030df6134443c8a3916561ed412982dd03f9228e2fa85f304a61f7a109c5490a2a039c45188a51586223c5ca84ef186e318c268821285ab184c2cc88a3114e2b0c40685f504fa1b3a109c5b5085e10a45d4844910d21e9c10982d4975317dc2f9825117511f7e3ef844899c70e44670c643134d337e261846299bb158408284fa84130824138483597f20df41bf826f1069328e3328ca2856f0adc1064cdb86aa0d5c20f4cd9887617a466bc71509f932c63a186130c6e18ac5048a0b0cd216d43af88e311d223ac5618b2d101a32c42e84cd58302334e57d86ca99a32c4c5024ccf999219dc666cab911d61d82665c76115f61b22652c0e70aa6329464f4cc98cee3122663c2f704e1331639387349987170c5684cc18ce20c345c64cbf8e4e2d325c8cb91150932f65c889b8997704dc26e8b84997314542a38ca50ebd32de1a58362996b0e441cc89e299670d441a7889e839b145425a81cd0f5106f60ad81bd03092c3636886cb096a12c45864cb18d4e1c7c36582790be932be31589d8995b14545d34cab89be0d4438d4ca995921d8a653c16103353296474802109dd328e2db8c48994315cc5ed48c5918a1aca64fc74715b1327643985b90f55326e439882b0891326640e87d6992f189c64ac72d0b8e09b43044c93972a223c217822109d506761f0877e82cf0e9c1d1819d02cd1abe357877e99231a943bf454f8a9e19bc3af4c8f8836105c2734c8d90f612da643c5b9190d322e2df86210bcd1f1639587c48d471a8c2f94a4b8b8617aa16acc6505aa19ac0c648d194962342644c6870ee928ce51986870d22297c00c800f002e006a519ca8f14ae1a3400c800f14650fa626185ac87cf0fa41f387d6990f084c2e84b938da22e4c25a87d68a7b14f42c94c85893e12943674483890612042774c838846109438d435b90f20dac3da886306920d6c2194597893e128c2cb4541899e05842a0851b0a4930a639586211851146e267851b09d1066e267853d0aea14920ccc19903361e02640c4a509461df262fc41b083a1f2a5e1c74d0aee317a5c9c6d10d9612c45e149cb8e9a0f8c355877e85ab31942ec8429031907e64e589a7134a07e45c982d480f306242778079084e010a5c9c901131520564cb8c8285ab07e44c5898f0786250c1c5898883f31ca40fc89a30f122e4a0fccc811312266458b834b0f1a)) (q (ReplayFast.packedGroup 6 0x37c46f58b5f13120e64394873b0e72184c31b8caf1642275c38f86a70cd209ec6bb88b915862e544658d9905061b2a13dc66904fa09ec3658b971b312d7e1cb8b5f1be734544d04b5f872e2d7c4cf8cbf13352d7e353871f072e05046ac8df315862bc46bb8b79049e111c6fc8b5f134d37e6353871f0e521d0c6ef8b2b0ae6266c1eb8df786fa37d638c85089be7172c1cb81411ab21b0c4718b5f134e05ac0c04df1828207326f7c2230cda36526f6c33100ca0a826f5c1411bcf379c0e68de993ba0e2c4fc4de79bce27141c889889bcf0e2c1cb898a9bcb267c4eb838913e5378e59a8c2e8c971ab4155864a835f06bc1fd451389ba04dc2894de186a62dc26b6c38103660df2550cd6d154225326efc7430ef937764f8838f143d376e01a8296957719b41118abb1b293766111835e9baf25e41e289b69bab13646e9871906c5374e115823b08453746564853b0ecd280e27e84fb084e14ec50185ce9b9f013c028838091cb071c2a688e50b3133363348ccd1b31373614c8033053d372e19580651b9308dc150487586aa21d26e3c0c906fd22de45b86ca9ad734d44e941cd9b2207345b68d6a9b8b01b421f845c9b87099c1c04da59b4a305a6a8c515067e35426d8c671030136765368d7b997e29a26a8c0ed0a8e35426b9cd9d06fa0a7c68fc07317f133be65f8a7698fb1c7c35386690c2a103c36583d711960df4561824f1aed198e3bd859483ef16d438f8ac30e862c2c3dd86630d5a192c40885fb03ee096a61fc71f07ba1ac43bf4b2780da2c1611f82a092eb123c25341cd9a6a07344ac454b83961524677440f8e8619a461f41cd96da34d44f78d7b18fa36c469a89750c8607342a58b0514d22ea439f87091782103c14c824f164d2c165d48d35047a083c4738d2714f1152e3218a1b0e761c243928a230a96083c11e8d271441152e3538bc1144218546dd41cd9af631f469a8a1d0c8631f469a84e11ae636c45828a771462249452683c112f207341d683ea839b071c2a387210e860f8464f8023140a238c47684cf0aee2bc445489cb0efe07342a58d1e9b8334d450e4dbf9a6a2a026bdcd351502190c63e8d351af536f669a89ee9b7719a466a4d9b81ce154c6cd4db981ce154c60b4db19b62000a6dbcd3514f936d65458789150d36ce2008b009b6334d463e8d809b5f124c2224dad94360c444da497596da25d2693c6691a4e36626d5cb4d14d936a64bc8cbf12f9369e5a68a829b4b1c0c6a84da39b461e5c3c68a9c9b4728943c48a289af31e543cc8a249aeb2a543cb8a229aa335441af49759b2225d46b5c643164a35e265cc8f515921d7a4bac97518fb35ac5d449759aea32e411a823d047608ac001864305fa3674107897518fa368650d878d14e931f6321873b0e4e1c2c6cf8c7d150125d64ba87950f32226451089af0e76286c51284d90cee1c946cf8a230a761d9c4598d9892eb1cec385872714d227bc4738a79143a367c3cb853b07820eb453e8d7f12f20fac1b48975185d367e27d84f901fe107a6baccb9046a08f4001820f0c861cec3938d6b1b3e35d450e87970e4e239c53b8a79136e29f42a38d9917da280a6cfc73b0e4e2a043c68a1c9b3b0134028829e9b371d0c5cc4d998cd236526cbc72107ce1f5c2bb878089cb1d7c4748b2d0bae139446a4d958b6a18542e84cef99de164a6c9cb1104e92a865508948997332e46c8cd3512b135fe33487431afd363e38f8c269973190c65c873a9b1b287c3cb8a869b17286c3cb8a709b0b19c44d54d6f86ae35ba6bfc75f1ae31c7c6c24d6f97f235ba6b6cd6d1ae2278a6b6c3951ad935be6b7809c997335ac39386431972361c6bf873e9b1319341794d878e4e287265cc727143a190c17e8299049e32e26bcc9ef0716274a65cc7270e521c243218b0516722c9c2f485e71782109c32e89ef071629dc38689d3150229a41b1874301ae32e2593cb39164e1c9c6bc4d858d4e360e4718ac31aed360650e8d7f8f2e29f26bcc71d1af2238c5618c2711cd35f61a283e106e135ee59c8a1c9af32d445404d778b6a18542fa4d739ae635d65828a1c9ae72564534851514ed35c64e4838b129935be099837e9adb2a844e24d6b8e521c9c4f7838f12b135a63218d6780ea0a826b2c0730541358e4d886c50c9535861dc83c3141e0f645134d5f91d620344718af10c2a1a9c3fd858d0ef935761aa826d07010ad615a820c9ab70544018815492a31d0c38f86a70302335447183ff12a12fc65968bf106bd35666ac898f072a250a6acc393072e2532573cd5715ce263a6abc3931aab0e244f14d53806a11126a8c83b15622b344748c229a9f0d542104d4d8b0e16a2059c29901660a725a5c357169525d63a188f5159229e45b387630a9a26e2495c97512550e0e316873a86f70e0c1bd4d4b94c61a0c348891e9a93298c346867f123d183e395862f0896183a26fc4df019614e26a3c017001e045264ec5b719393516098872f15fd2ec606b835e90c72ec45b348358e5a20d23d1c7a310c610c26a1c12d02a935060ab81a702a534fe16c85990b2602b40d087ba9a7b20443dd4d3b842e1eaa0f1c21f0bb107560f181d49a731ad42e28baa9a6f0ccc14c4cb18d6a17143044cad87d6283a0eac1d5013931e62df8aad198e2eaa61fc61512dd2d463348180962b2b24447854716a2) (ReplayFast.packedGroup 6 0x24ac5298a0103962bf61ec8a5795c630ba2f1c10b0e7631dc2f189b38466091c26c8422895b12b452b8e57169912b634f8d1514b6186404d8a19062a38e204dc3bf013627ac1a58e590f1a299c3a1879914a6395c34f84a908e611d423584ad13660c3433883c1125615343b388eb101a2bf452b861b18fa333c52d85b30c56181a57ec69f17d62d0c57e8a5a81370d9413b809b1cb21e34533869f1cbe0efc4d94e5f8d4e18641868e5d8ce2335272ccb13149d2fae30f8bea8137296c315809a94bf1cbc58f469f94be298a04dc4a9013612b439286070d3e171c1384a5f9cb2297a72dc0330082117272cce5718e92fae25484ad0e4a2faa72bc727149d2bd62e18af49cab275c1c389f29ca7093c71e4c3d8cda37bc30a8c3c95eb08b457a4e519bde2cb446786150cda0c445744e4f9ada2d7c04e4bf597ea3652726c38913b528be546821f13b1088630d8221085e28ba725cd1513b925de41c8ab1157223a44bb4e498e5a391e136837c9c8b029c4a14e43872e25626abcd5713920e344e24e418712269a71fc7291831307e5618af116f231b42238c1e9c7b1ca456e4c8d81da258a1b5c36b191938ee4fc838d144d38e63538dba9c6f269471ac9dd1c670e244fc4e3195222a6c3348a9e9c5f09546bf4e2d88c6116c315844c9c57276c18a89889c531a1434a80189c4f29f43348a789c4b38947138a8d0c322a3a713c6170c362a52712c99f134618544d04e23871227ea517c6690bb1037606e8a2e9c430c5c18284a29c3f13342744e1d9a2a27d2708c5471c21386e2a384ee9c330cfc6ec4e178cee08745d14e158c66179a709cb1313dd384633b822318112f5e33b8bd69abf19f42f34c098e8e2f7c56787648eb71374604447987b627ca178cd6d06fa083417883fa88ef320c23c84770eb534fe3cc8b16917b08bc12088bc85670acc34086b50cb534863ab8653075533b638a85e499af335c2f24c9b8ab61dd244ac49f19d9106e20d8894824f1c7c6af40118022049a5c4c41919352d8e0098b88829b004c0a643678e5e0d9a063c0dd018d0e0e3968382856f172415b469f895212b430546998d3211c434f435b882e0d6a168c49f05a12c366428b0c912b1bfc44a45978b2e34fa57cc72d16c528e62528d209363127c4d8474f8e3e2be22a0c74f0a81128e2518a3892eb08fc4ba4c9b8946326a13ec71504f935be0088d6e83a718640e947a3882e1e8a5c4c01517112e464738b909c1f09dc0fc4c3b8e5e30ea5d9cdcf176534961828d2498f3188463c4ca78e9e329a090c3490241031e1a380c68fbf0cac3ef4dc58c763712593c63b164d35f63908d7c96631cbc5984b5b8b7e2d6a15bc359056d066e3a5819a98b716fc62d45718d1215c2706c7290a3d2d2e3978b4a8a271cbc2894d8d9af23632634cc69134934e63138d38923f298c48f418380a6060a265c05309951136029844c8d47133c26887b50d45382e10382728d4721b443c84490d45382629385869c0f03240aa48f180d223c415082e904e937ae5b98ddf820e08ec1b14d738e1218dc5e04d63816a01da12ec7070e1a097200fc07502ae118400f815299bb18fc3ca873e976f0244037813f02a9283e21d84fc8d8f1c2c66e42d18d8e358a13dca7309aa29fa053cdeb04f631a44d28d73072a289c0538a9105a2283c1f68353176e1cbc43a837f16be04dc44f823f1c092ede13d8a7e8f3b10541d9879c85a309ec1688a7e92eb18ec21f8dc512ea17b25d8c357113d0b465db874d04f635cc6f58c69134a029c5488395144e1cbc6ef8a9705a231b4131825f11fa20f44288bb11c0b1cbc531893b0c76380c6b78b97113e1c5c3e04e03866235925d8c72f067e083c11f889f06ae04dc26e837f07ae0e940ac8bb101a92ede6b9827b1bd631a44d280a715220e5451385730a3e29fc6ef82d104be2edc11f8dff9c02227a5dbc27b18d226946f58d73072a289c0538a910a3e29fc6ef82d104c615cc531893b176e2e5c38c83750a192ede13d8c69134a37ac6b98395144e029c548833100e61aee31d82a085a32a5c19f839f0d860b441aa8875045a170c1eb820d185e0a8c47e885101190b465a58a631276227c11f86bf17f20dec09c837d013a1c5c35d82d08d7f0cc45db42d1847e0c8c1f982fb052e00d42f5865305a20af235dc23f0d7e1aec191864d052e00d42f54ddf94c624ec6fc410f821e227a60cc3ed06a60df23efc237176d029e1ca8a270fbe37fc54b871f0d4e185470288ad1bde270453f8a970e3e1cbc60c80a7117623dc6ef8e029c0b2bc43be8ddf0e9a2a7c1d98a0e9bff298c49d8a7f1bf318bc39682671bf11f7e531893b14c224e42bb851f14fe37fc7028c1913821f7c54b862f1bf3112c5b1860d06620c8c6fc47df8d4e18546f7811d115a2cb425a8ac3119e2de46fd87de9c0b093c1338a970e3e1a9c30a8d7711722b0c5ca8ac9119637bc36489c10b161d9c701c3c7153d380609b84dd0a1937fe334866d1bfb2a7c68fc3c7138130661948a6312762d2c68f889f00da306268fc8751a3e00126b9c27b13b92d8e133862f1ae62d8a64dc575193535ce38b870904ce18bc6b94dfb8cda0c0c3654783887618ec3c14df98e2e2e5a08ec66d023a37ba584cdcf16112e5e5fc8c1d01392d7e1a9826307ee0df213ec4f909f600fc064842484f7)))) (q (q (q (ReplayFast.packedGroup 6 0x357475d407f9512289c03f8ecf1db6042468d8a7e9db7053c53f4ed9848e08cc0a88ed78252227a68dc72f026213544ba8d1b06fd3b3e03f8ecf02163b52769c75506a61cbc09884d51402373c641820b15d9205e2da86171991113e21d863308b101fe76980d700fe113c3cf8a73195a2a7c3a683d90a8e303c53f88e311de23a4397813119c62bc442f802117b61dfc59585730d422a6c2868719099a0dfc1c08ba705ea163c1fd840303520bf40aa845108a61bb2227ca7f00fe3b4c65683d9134a1cbc0988ce31daa0d2c75d83cf15be0dfc1e68983049e082c0ff81f11382072c0aa830900aa114c22784030bd2216c54888170c2e08741444ed5934a106e1c989dc83bb07cc156407f9da6035c76a8a73153e29fc2a387431276269449c8a4306a617bc397813114020dfc619824f04d20f5c1fc81f3013a013404f8155037607744c18d1311c623bc4748ac315e2217c5bf802117b6100c0c48ec7050e01fc244841b09d93b562f78a7f18c70d4c39781311b9e30cc500837f002a003413483f9013a01341dc8c629da729fc768c72f0262338c57f815300d6353a767c353166329fc57fc72f0262054c058c15101622eca0a7c1310e5e2bfc26a850d09f613f4293844f0b0606ac0a7453d8aea14f24bac7191a9e2cc2195c229052e0c84195809c83e306a40f883fa808710fc02189750f722c9a766cebb06c53b2e6b08a9e9d930f5c1ec87b51959043603a86410f722374588810d05413b1e3bf8c3f1d8b1ab425147778df21ddc2fa454b8a92072c50286fb0a953b0e12f889e9d2b0f440948c3386a62804619837e9c170bbc705404d809a3a5270ac6871c293b063498a4a9d7f04044454ebd837e07243dd4d5d8e5a35720e0c1c10b253aee07b8107113d3ae6115823b113d02a61ab84dd026e02a406a4eb784ce0d2c2e3822b05e12c8e2e38b2287df04441f74b09802a2c2275ac0ff0226320a759ca1d1d630e644cd4eaf908a274a756c069052d3aa60988d4519fa10822a5c0f30a953a8e34285ea98df3a9c1378b5896f7099c1bd484596f621146374e7f8ce6020416548458e3a39fc4228b7b12c61c844fc8a7f02623aa449d8ea29d5324ec0f38bf91d513aae19b86ee9c8f2ec4723889e9d473a8c754c93b06fe0dec5d8826f1ab63a9e0f381d701392dee5bd871d0e713a9639089fa96f739fc422871d1a2a184473d8b7b1d1d102e1bf840b1d472fe4038815496f71e640988ce30e76114c5bd42d582620b52347c9c10d1e1a0448f4ea18d1219f448f4e9f8256054a74ec23f045a227a74dc6950d0a247a449c6f50de6173c44984ec9d3324ec1c0837b1d0e2ec274bc43d09f92c8e136860c810b097c5914043847e021402141f1812607c2031c06302ad3a4e0388e929d2b01c404e4e9383ba055a748ccd30ec139fe73f8c3b0e4227e261dcc3b1d1f1c7c39089f49d1b1c844f14e8b8e4227ba73fc8450e3a39fc5b689630e3e2a5c744ca7f04ce04c41c0871906cd3a1e0348d5b02a602dc01e82969cff39fc513839313493a1626a836682f705ec1d24e839592303a2fece3d0bfa2cc2740c393134139f60988e7d164939fe68a871f13420e4c5114e7d89aa351467e85fd1a9e38f273dc71f14f5184638f895e83072ec4438889e821f18440c1860881fb03f40874e798d0617aa460c5651181353e1ab8d4e9183005c0078019118139de00782488883110c2208e7588fa39ce00b8019083d39c62e1871a9cdf110434a85ec9cdb15c448f4e6b866e131c5cf4b0984da2c22734c43d0a012ec61aa8bb09ccf1a3425e86e49ccb013c029850e9cc7013c028837a9cc307fc138413b8276142272cc43b19db33b45534e4f89aa2a9a04dc09b1c9d37e604d8df89737026c5cd4e29813638a26a3c09b1a8d35be04d8d6e972f026c5cb4ce38136338a0eac09b03a920d604d88348f73026c3dc400f8136003a00bc09b002d004604d801082cb026c0b2414d8136053200cc09b00312fe604d8bf8816f026c05b4b2f81362cba48bc09b122d2ece04d8bb297a3026c5e843f181360fc256bc09b15ad081604d8204813b026c04e4af98b7e1a2c3ff40a981521432422c7211cb227e438f8a97072e269453f871d15f212ee133862f1976112c422860d0b8a171c48f84bb113d2be604d87211cb227e438f8a97072e269453f8e6115360e54513833315f1398672c8a8906ba029a72ec55b0aca247a72cc71f18760e5c72bc9a11c7334d453d4c49816a02ec14f4c3b8c561c7439d4beb9a72189c2258ae1091a149c48f4b1f8a621c6a159c5c50eae0aca205c40b06fd299e3a88753123d296e3798a5a94c7186c2e84a5b8cda186c62444bb887212ec22c4a53887e107a4f5ca9714fe27e413d8a73170a112c4f5804f15c230ec29885270e3613e427d803f19b5293e0298b8e94332a5c53f8aad152128061a9838093d7171c38a844b170a2b8461d804f0a4e09f24e7ca970c7e2a524cbcb951bdd25563c587389257204462847b58e5e0d4c58f469f81b603a43da409b8136298a256c7271a5d026e5278d35013512ae30a8e388137026c4cb44a98622397204dc09b14c511d6338876088e70954613409b8136273c1cb838912aa27ac52784a909563052235c7cf00b9026e72c869f08e611d4235809b14320c5468a8a5b095a299c1e7878b0772) (ReplayFast.packedGroup 6 0x1dc41b745958b8e1652464cd2b13e91ace31b87fe8b2b0d64576449993621acc24c88c909661eda0d1c1a3184a1654404cdb3143916560d185950086278c1f089fd0772355c4c74777887e17b237cc6a70df116560d18a1d0b2a36cc6124595984a1d740d1898f0086278c5e589c91012165450e87270e760ee430989fd06da15cc12a86a70eee30bc6be88f9023e202c28584470bf120266d187359b0e1ce22cac04313c62874393873b077227f43a6878111f2202c3158cbf144611cc510436d9a2a288a0d1cc250086210c4c58e1f15ce262475483db0e6a268c0d1857313361c9c39d83b907d60d143a6862b197e26844cf8c2f0b6a23d447c8809101613345bc84470a11068e4cc8735134615240e583db120a26544cd87270e76345465f86131342267c35385b5014a23ec47c88a9101616545bc8d77089221b455484b506da1edc0d1815b1791387e4218c251c3e3aa66d9899a9c3f210c4b38bcb079e26225e5c04315cd1cd63c4863d0e6a1c9c4cd4843871a387c612804313de1c9c5e5872703962b9c4e287390f1227dc18a83b907d62784201885715e230bc70e48418f122e923bbc84111ee210c40582550c321ddc5954e1f871a387a743c10302a1387e612804312da27bc3938d57079e2f2a6d9c727179532a63a18db30e862f6c65488f49b6b26c43674c259b6a289a4c9c9930bed225612a8c24906302b4047889510620c7a6fac0f7020e21da6e9cb730082117a6dac9a5071a2f1a663caa3178d318e3868df49183156c4604bc987720faa5e3c04313f128061198a0096f7266c5a4c38d13dd2b8e71d89a494a70e344fc4a4f8c1a181c0ff8cc6940f091c11988769403091c44e49e187b60f644f048b1848e08cc44f407f8e5e04c457f850d01ae387a021c07f16da010a446c34b00ea177c1d4475582521bee5d98150808701fc03a80428753042c0a983631bbe013c1158dd3083e13f2021c51f008501462ef845f16e62c74042843f00a2107a021c07f0086177c1d48a7e8df32b0c57885f50df231b21d4c1311da23b7c5df8eda841b097c43a85c305e20ea410645df81ee04a40a9454b8f720cd40968bb31a85010e03f8b6d1512289c021879f00fe24ec2ef8a9f14fe2a5c3a1872f0262152c764898300ea072c689815511c623bc578885f17b62cac3bf84030ae62a6c35082fd0a1a1904376871915c5010e513807f00861cb404b85df94fe099c39681311dbe2d2c5bd8bbf1d0e10822a5ced101ea281a243c075087618ec22f41f192762a4431d845f010a294a021c51f008629fa05bc109113d010e4ee807f0bbe04c403a81551402098c12780430b962efc3aa81bb1dbe111c76880d7012e3b2454b8a73130616d42a480b703e20dfc0c18719007a14342b988b10356152c150809d013e121a05bc07502622efc3aa8a730a923b240aa81bb01ae0d4c3da8bb3016e027c4468487054200f41de824c890f24e452186130c8217dc54d88bf11722b0c45d86a710be223c46588f70efe029420186fb0e92163418384ed0946121c3fd488d8a92035c2a585730a1a133426e842309d200f444682a11586184c2fb4a01940207c41bd45df80fe01d45278a0714fd010e03f80970086177c2268a9100ea18ec042846108be10fc5c78cdb02520554571c0b91765177e76885df15211d5609884d516923aa22efc0750262055404b875503e202dc2ef8b2716923b4a3aac075026205541bf837b0e3225d4131850d11622c9a2efc63b00ea04c40aa83530eaa1ed45d980b701722c9c15084630236177c067871a808701fc04b80431521281e0988ed11dbe2efc0808420808701d4527863b010a2e3c5038101089a35040214097809e014404a80971cc628041fd4a4f825203d40a94a079da23b7c08080f5149d1c163ec8704829f3ba439c407f97922b8c50f899d00fe1ca43ae87390e7636d40a783cf12f60ee45038bc71dba29da5e3c3d90e9a0c54309892914a22a143538c7f12de23f447c885f1016203420186cf039206fc2428637096e2a0c43d8d7704a61f0a571c07f0e522d0c39c8bc700fe053c1e783b915c6318c50e4c7b879e1ca41a58dcf1686042c63d83b906c6140427d804109b2108c0ff837d03e211540ab4ae380fe1ca40a787390f120f3c5a183b907d618ac5718c63968604c47708ad317cf114c0f8815495c7266c1ec8a7b14fa25e463f831503962b8a0a7c14f17933b9403f414f97922f9c0a78a1c97cf01fc394873b1792272463189fd0e9a0cfc31587290e721d746d1873b144618dc5108a1d0b6a1ca40988ee1088e2de445c88bb101223dc2668be718d9318e5e4807f0e521cec3158c6314392f2603f8729162e2f2463a87a097932f240a7899b1792053c776c39313a53bae1fb809c829f04c426a814f19fa03e47698d1a9dd318943d04bc980fe1ca45e4873a9dc7131c2304bc980fe3b8c5e44ee7862a31f2772c7290e762f263948bc89837005460d4ee380fe1ca439d8ee50c56266c4d087290e721e244d1873b18c63b841f5844718fe18dc47c8ee3133d3b9603f87290e7618ac1c989d30e521ce43c489db13b21cec6318ee107d6111c63f863711f2275c771c80b16f13b863948edf8262338a03fc07f144d3b761a5872d02622bfc6718d5d01ee3b6e083842080ff01fc54b8ed514fe3b3e1a5813115fe)) (q (ReplayFast.packedGroup 6 0x290c49c8a9f13f232b44d287430a8e2c041a58c0f14fe1dec70688e311d230741be887516be2b0c0108917049e099c0c180dd013e2a5c00e8c510f5620ac2de84490bf512163cf887d19ea14540e7839914c224e454f89a50e86151c502893d181e15dc54d88e311de23b4578885f11521dfc20185990d420bf4180830f095e121433a86ec90fb33d428a81cf073229845218939153e1d0c2a38a050aea15dc60788e311de23b4578885f11521dfc76884028ceb18d454844858f6e220c2a387430b3212e433a848517b9216e396872f14f5134e7078ec909a6216c43e81c51cf237741cc8729133a2afc1e68383150e26e454283110806215c5788c2f179125ee3938a7690fb134c76483cf12f5216e54484d39d92000426981cd07721d740fc47f9839a261a269cec907720f341e78e0f039e1454000898301ce15241c7839913f229846b08cad138226941a5874d140a15cc2ba8e0d008e29fc54d81af06c2134c01881170192033c28644d3927624e45218a6109a6093c1338a9710b61fe4201485b8e9a215c42c8af1024228ac61f8abd0fe301ec0c444d39ada1ee414b41af86960d8c11d822b1d72060c09b84dd1696035417a81ae808f1d3428a81cf0a920704188840310ae216442d885d15e228ac44787f11152272c0c484ef191e01f403d841709a6017c023814689cf37c44c541c18aee070450288a5111e2e72242c481090a139a357c4b910fa21ec0c687c30e921aba764ca571dc226246b58ec89dc30e647074ec994ae2772707c00114ae251c4b18c6307721d747074e838e5e1a1c31a86470bda1c5401f811701921432054c72f015139e61ec8bc89ccb34544af4cf58002258a52bc00114ae33d270fc2e10be9370631b85e699f732fc50e4cf59ab207345134c779b82263a269c77f18ee1e021a0c34109a61f2a450c4d10f9520b668a8a6e8af31edc4508578863f20b418f4cc7885213ba647c5450962166263bc5771471318e4ac8d35128530962e085e694af295c0008bc7839a356252bc001072a258a4d9c74b0aea1e02478c43b112e26cc27e418f82122cca003c00d031d000600081a3000e20c669a8a768b1f0d4407b8362831f18e447840bb8b8239e2003ca89000300040038a1c815f135c67d4007834634d451380018002068c00380af021602ec53f8d31089a163c385801f89f6000c03a8643003e063c0ab4491847a31da1d4ce8311e902ee08584d509fa13ec05d8491031e15b42938c2507520d3c63186e3084102be00381a3198e20c44e98387198e068c0218007106227ba003c0010346010c05780010346001c52b8a7e9683093c6be4a578216135427e8c2507521c341a78e650dc6107a1d4c075075102ee0858c12800f277400081a30086001c057cd31168202bc03a8643175e118421a80ba800f0e1c5e34001800e00040d18a73106229a2003c0010346001c52b88311439295e0d180070002000c03a86430f42295c69a89d317521c342658ddf08c22dcc36e823d1799295e52b800695970e1c4f748318e4e163e39c873b0c7e1e82003c0010346010c0038a2685b7054c08f8d7c800f001c16d89f9153e29fc4ee83db0a8e01d4607842b11c623bc578885f17b6163c20182fd0542184c317863b0c822a5c54d8e3112a10b6e54f89f914fe151c60788e315e20f6c5ed85750e861dfc03a88ed115207044748021191e3204477885f04ee2b2c0e584030b322a8c16d893908561fe44184acb87b601d42a38c0f11de217c67a8aa3085627044c187f902062b2c2014d9382063a4c6a0809c99eb2a8c62fc3cb1305312655189f894af0e1c76444e7965a008467a84e6815f190c0b44001800202bc50e40bb894e024c05d8d931891000670f83db0346000462f81cb070e2d046988d3513a60ee41e683eb136e29f453d831114ad3b6e336896e98bf387c057838713a60f3c4bc4c419a6a25e2057c1a31a6a00065398a271c3e068c1ed8cc7079e260c1dc83cd039632b44e080af14fe01d421587f90806215c41f80008ff30bf418882a10c822a6a215ceb906c23a7a000c07514fe0d143a681cb1272290c53083db0282213457883a5011a2f0c3c0877f02ba0a94153858d0d42309475c80f1049e35f409287e90fd61e9c3ed807d00020c3c3ea885d080503c6307829d152e19045958a9a815f15240e583db14fe309475c80f1107e02ba078ceb91272290c53087f910ae100c17e830f06020c4454d8c5f1966227c1b181f301ae2af2057c5490e9a0f6c0e58a050aee15d41a28939148629840a0884d074a02340ae82a5054e0aac76d824f1afa04943f487eb031a1e9c3ed8081085603c4000830f096631040574edb8aee15d449c8a431db6100c42e88a90b3226c454d80750c820a7276dc2fd00ea0a5a0e0c57703813b462cc82db106130f63538c3c95db08fc5764ec98346010c6de4e1f8086068c6de8bc69aef08dc114889c98bf01a432082a0984b03dc095807502a52f2e115823b11392bb6116889c8347068c50f899d00860e344f841e38cd2186c3af88b303c5068e0d18aed10122f2a576c1a3143a068c576898e9797068c51348438e32136450383628347210c0d18ea91849053e392814e9693291c3a18c5e834730940d1804316922b9c4c488fb13352d260218b4915db30940d180431aae23ee393810b0e72) (ReplayFast.packedGroup 6 0x2a5c4e084d3153505961bd812d02523b54656814d02ca3ab444f418b87b20fac1a983d70e520dfc098802b05360f5c1ec83eb06a61ca41be837f025204c40158e630eba13841fe818b07aa046c776899b19ba2cbc69782671b96184c161ce2708d50a6e3fe8eed1335081e3388d0e831707841ec83eb06a60f5c394837f025a04a4098837d07fe04040c58193040e337443a8d2f04ce006c43e8c7d110d081e73182c307260d4c43b820704d20eac04e87570eb20a6c40a42c386a6222c1038269075602743ab8759142a0a6e2c384c10b5107ee02283fd128e356402ec1cd12c501161ed804500ba27841dc89fa80bb01141ec83d700ba3b2c1f58ad30772057e0988a80818b08743368bf480bb252c1dc8964808b12141ff83db0e86017402289e1122227a44f2815f13160314107823d179627cc05f8b670cee23bc5d18829058e07ec1db896c83f71d0c1ef83dd0aa601f4040807b18a21eac2dc82a903f62c2c26788d4818b0f6c20089f913c20d34062836282bf27841a6874308020f6c01583fd1c760edc4b685530ec623bc4748829165a03141b1820f02be1c944fa881708f218c44fb81f38ce218644a8415f87b627841fe8e3b076e25b44f4891107fe0f7c1ee83d90e721cec3ca861313ee19c44a88cd5146a0b1c4fa86a50fae187c40e86df13e503163a183db13c20edc4b685530ec623bc5bf89e513d224441ef83dd01ae041c07b81850312227403e808100f607cc62887ab09a2057c0628b0b11aa16dc2dd88c908f1092e75c89a4808b01743a1848507fe0f7c1ee83db07b20f5c015804506c2092c161820f06ba32b44d2839b076e24e45308983047a212454887db00f60a6a161c20f06960d741f5872915a60edc1cd873902521ff4424879512ce24144ca8a070fb605ac03d8ba284970d843a183ff07be0f741ec83d7005632b41db824b1306154c3b188ef11d220a440c8b2d0a3e29841a5837f06fa04a412781ff113e091c02080331522385c33b807b0f9e184c30d8cdf1535092e1a582bf0e522b4c1be8739026204a43ca824b0ec61d842a986711301092e5a186130e521ce40ff824f04ee083c4778819051201540ab85a50496091c444424b84960104716404587b232b41db804513060d2c02e848508020b0a3fece63165e01bc0f4815685870d8c3a185530ec623bc5bf8a611272290c1a583df07ba0f5c06b8ebb031206140f98e4900fa020403d8a9718a21edc3d584d102be031443c85bb11a901161a5805d0e8612141ae840107b60f5c015872915a632dc39c813102522d0c06b81070f2a184c1618553008a1d8c1cd88e311de211c5788b7f1902062403d892518a10b0e1eb888513023924338895112fd0116015805d1686184c39487390f2a0f5c1a5837d049e2b4c0988743090a0ffc20083df07ba0f642a9876311c623bc5788b7f103232040c4807d00f61ff4695804505120b0c235ca7d12a229ea022c04508d631423fec5530ec623a459688ef103220a45f68a790f9f08746518c8705120b1c15780451931017602e89628d5f1cb45b8405d8d5e0f644a58485076e25041a683db12920ffc1eb872906fa093c0ff8c6307ae0f6c4a48ad300ba22ac09b895880bb083c3a185530ec623bc40c83db1292254c47f801d048e257470b807b18a21f3c5a1861300ba0a22357c74307b2252c24283b71282154c3b188e9165a23bc4148b7f00561abc4b1479f806200fc66f46af8aa60f6c4a4895311fe0d741ff840107be0f741ec8cb701ae062403d8c510fae211c40e839b0d5e257410e8677058e2d0c3098ca30dbf321c15746af968634ac318861312be2584269c67112a112161ed83d9060212144f083b5135512161ec8cad07ae0ed44e08ad3026226da180c94b076a2512015c02b15120ff40158301133a00046f8895a860300ac1fe80010732256a0fcc2330dbd070631e846280570ff40008a570056011e3cf89dc805700ac24283fd0002245c0fc84d3162a14540e7820f09c22a7c1c78a77148624e453089a513f21d341a583cd06c6270406b83cf130615240e08a050ae615d453f804715363a0c5488225042a0c04201885710b221745788a2b115206242cc808101461aba180c301061e1f5c55e87a70ffa008406e4b1583f20ff40008c5889a72f240fcc4d300560ff400081cd09c207e2269c02b07fa0004269491787fa0004015891716292f761dc8cac962b0f6453bccad07722a7a48bc3d907d6134e1dc84d280570ff452b802b13ba00ac1fe8a5713a61d746d9479f8cea251a362c0fb130500ae3ae83fd14ee1e7c2428bdd0a8e1454654838f13f238341a5857714fe0e644d28a611272290c0e78743041e0d8c06b8c0f162a23a442c87ef114a23d4010859909de12bc241802b122e1dfc20186c505fa02b454d873d1d8e18a44e7491787320f5c1ec83dd06fa0dfc60e8263023e245c0a3809f00bd2f7653b8bc987fa33d253bc75d07fa000453b875d07fa00045ee44d392ca0e640e689a6890b0ff4270848509a600045e48bdd9b6625625e4c3fd09c21214269800114ed2afe1fe8a7787320734754487d87ae11e444087291b8d1cf63a186ed0dde1a8432e8cb90efd19d61cc81cd131116f63a1885710b22bc4564877f0ebe1a8439e448589a6295c00089dd090a0f5c1ed83d90802258c28a839914c2))) (q (q (ReplayFast.packedGroup 6 0x131419c439b8e862cac47a8ac905362b646d8839a80bb017429fc05107fa14fc571454b95ce355c4c4453f8056152c29f872716f514fe59f83dd12aa1cec29f8637053627cc1c6899e8a9727d41c689a08a7f269c299c38d13f50f764fb838d13450c3e480894882bf01bc0ab405180a2057c1ee830e85d701d4133862f053e1cb40878c950e2e10941be8d1d05d60ad2260c267053e0bf41fe872d012e1d0c334818111c623bc578885f0efe100c35081bb021e32540ab8d1d08490f76698872d1d110c3e028815f00561384187851f00ea00ac1ee8485826229fa0f8c075152e04c4094844d03e20f5414d8a9a87bb24ec74c815504c62b5a187c3fd0e52025c69a844d00fe190c03a8baf1ba62dcc6b4829d007e0ba415a405180a23b5468a830e81eb03d475f430f80a20c3c74089d8861f014476a8729005625541738b4d1daa0c3c1c9899f167e0a6c4d1430f93ae0a6c59f89da85cf277c1c989a6859b18bc059405182be01441a5802b07fa0b343978131012e2b7c1bf82f515ae05541728d151d9d0b961a5872f02620dfc56f82f5152e1cec02684530afe3052166c051051229ea161c241045e227a15acad702a2055c096804c8513345453f41c9869604c457f8d5d1be901fe3948d2e80a3057c022802b09c20ad403f805081ef072418740518bde0d2c54f83cd138203dc16183dd00ea377c188844d0bbe01441dc81f10c2632b40dfc66d18a903de4d2828908d60d2c1e689c106120f3c4c1858901ee0d8c1dc88b10252177c0a88071037607645d984030e16215c06a8af102e62cac2998a9b09860b9a07bc30914c224e407b8ebb1162170c1dc8e15195a2a6c3538b2b0c3223f44b78673037e094c15282e485130d2c1e689c1134a0c242f783fd152216d430b821d018a2a6c26182e708d60ee4144872f02620b32144c44d051111ae3a68bdc85cf1e3c49d85a70b5e158c2ac8ad7123e352435b87510dd60ba417582e706fa1c2432d428989861e3c2b9878111fa23d442f8819172a100c0dd8b370baa1564213858708b604b40db805506f6093c1444419820e03dc211430f861e100a1eec34b0e5e04c457f8bbf1d750b3657f8adf06fe15fc75d826907f501fe15a85ef02be011401582cd058601fa1eac64116790b0e1a5893b153601d432084c30bbe118475c844d05421cbc2a5407f808a057c15a82c3059a1d0c1a5802b134a01fc56c898303c20f7203fc34b153618cc1ea89c106121d0c47188ef11d22bc442f8021187e01fc201898303760f760818ed906c50f561218cc31d9901fe2a98bdb0ae600ac53089390b120c242018ebd10c229fc28b807e85872a44161861713490b0e548874307aa2b645b382c287ab16d44718ac315e22f6c2b98a7f0e5e04c460a8adf088e20da166c743165623d45648ad905990a6e30a829a873725f41e589ba859b1d0c59588f5159236c4161cc5f13810ad6015872912aa0ad469a8d2f150200ac5a186130e521ce43ca85ef05850ad6015815f0e52255402282b518ba01140af82b500561ca439c8795059a30e4547436b8e521ce43ca81e102063a1c65b81290466091c00d42cd8e8601140158b430c260d741b285890d4e2cac47e88f511f2217c564880b101a153c166896f190a1b3c33083210ec6100c29f80ab06d50c8620c841d0be50b362a783150ec61d144c88995073614fc4258878856b00ac5a186130e521ce43ca89550696162415a8a4714ca2a744d38315018a270c1e58985059a309c7298a80837f23f447c885f101a100c36781bf03921e92166c6a7117e2b0c45d885f119623dc20186cb0d9e318459581c90cd612dc3a58c34856b00ac5a187290e721e542da861306961d0c14d89a3199e26fc1e589810aa61d8c4718ac315e22f6c2b98a7d1c7a04c41278992853719a44a8415f82be258a12ec09706fa35b43dc809d05f21bb20fdc5b50302238c4748ac3165a17dc5fb85ce82bf057c0c5c94707fa2f1a0afc1cd0056250c0af818b12c9057e7328743008a00ac0af8961062a2cac30c86a703f6335447a894b0ce22b2464f8945079625020fdc61912a20ed4338894482bf1e54068404580560f6c022815f13f627e43c58e1282bf01141ec8cad07ae0d4c0fd829b00561ca41bf895502bd07ee015896512c6062e3c580d196262562022c3d9008a32b41ff840107b600ac1fe875d03162a844e2891315ce27e466e89f701a207ec12e8075053e055c56b81e106420f5212ec2b503f61d7412e8aed047203d41ea42b583f601d414e425d93e612ac66889f483f718e416640d187b633744fb83dd12261d741eb83fd03f60a3c146802504ba055c0a98ad703c20bbc1d580d11aee0f5212ec28d03fe00f415a889d0d82032c1d541fb87b633744fb83dd03f609721eec70d1a5e1cec166c9f30c5a12ac4fa425d80ea33744fb891302ae2b5c1748265054227d431c84ab13e507ee1ed874307ae0ff40fd807507b633744fb875d07ae0ff415a89f50d8212ac23c86391a5e2f34150825d05a60f5215ac91304ca098456b8e07113907ee06b875d020200c44b685530ec623bc5bf818502b2190c150802507560b341ea418b808a07ec0c583d9195a0f5c14dc7b514fd059676a8cad06a6398c1be837b0e121cb4094812d02ca0a6c034806f113e0ad404e429b9daa0a5c14e87b90c26) (ReplayFast.packedGroup 6 0x211438e835314be0dfc1be8a8114fe274c53d812904da33542548dbb111219744db8a79048230c2180c965128e12a4180479f87722712062c30d0189001e11f800681370d4c04d432b8e460caa2f8c72d0be11d2e31788528e8b08c476042d58e5e0b52351c6f50d451266252849885e30d5417846f98e562faa33ac71f0df119ce20e8c9c8cab1cb475b41838e5e060a318c72d1c8d026e6e7809a89771cb425d411d8c2a0472302c72f19c50cae30b88948027004c19545f186aa2c22239c71f08e5139e65a84e68b7b18dc72c427d8c3a2be2081c04f04f903d608180f48af3157c460456f8e5a2c8a29fc9c1079a2772290c04f0272027228dc5510102061a283c26714f514163978adc8a071a9c6dd831503e90c663218b3a860f34d453c425d9a6227620fac6150d4e19a43a181811a4e12ac66588e306320c1c24f8ac315e2309c3bf804903ea0f6c12e442b8e522552200c38d12910fa63ca8b1686d7105c20e85ce8537389454782898b6a333a062c61901890976495825a841b01ac5fd40cf8e52006c1b58e94805725944b0895f1dce257200ec02b07fa01141ca8399071e0a244ee89a513f20d2c00e820d0f1e190426180cf0e5a099c5f1825c819f1e3c26189a50c820d2c0678363049603dc131828b07bd033e1e784e10c820d2c49d814106c207dc14d81170a3e033a1efc6ed0dde19fc17940cf8122130c3c780c9019e0dfc5d981b707d2158c2ac876f0ee6005c38d86550dc90a6e320879e841b0a240228399134a0e3c4fc801d00562a6c215839513ba0f344e083110eba29dc1e78983038a2bf202ec031052d0076022838f051227e41ca89dd07322694015805d1536007428f893b047a07dc1a583630c6a0ff41068a7f0afe1e7c6ff401d8512011402e8a9b071e27e41ca89dd06960e644d2893b003a1cb431482671ada1ee414c81fb849603de5a58a7e803b01141448a91071e27e41ca89dd06960e644d28a97003a03dc11a836281ef01141448a97003a00ac02e8a9b09860e644d28641153e03dc4e041f78c821ee40ca82630531065632087b91aca027207bc04505122a5c5b388e311d22cb433b85b5071e27e41ca89dd06960e644d28363041e08ac125823b0bae147c2138af10e8603dc1eb87810ae6380453f40f786fa060c146844d08b9007606b802b0512011402e8a9b09860e644d28641153e1d0c1c789f9072a277453089391276007415f8235065a18141da829900e632b41e5826307b2260c04e81c515b2154c0ca88e311de16f45788b7f080630fc0c480a1063d0076144804500ba2a6c1cc89a50c822a7c3a1838f13f20e544ee802b13822d9c47188ef15e2217c00e81450f3e29fc397805f07ae1e04201857305fa380475c889f04be0a6202fc72f10ea060a00ec045051227041c789f90a3e01141448a9f0e862d9c4718af1187e23a4596802111de2dfc3e380d70056017454d84c307322694320838f13f20e544ee834b14c224e4521893b003a1dfc3c086ad0a36017c2f880f7130603ec12f822b1ada1ee414c40f78e862d9c4718af1187e23bc5bf885f038a154c07b8189030a02040cf81f680bf19dc2da8a61148617442e7821508520634407825b03f5007606b838f13f20e544ee834b0732269453083d707be10041bf8875023e032407d8147113e260c00e85530fe2017a02ec04502820a2454f838f13f20e544ee834b073226940158589053608f431d836300ba2a5c39682670976311a02ec38f13f20e544ee834b0732269411e836301ae1d0c530893900ba1d8447188ef15e22dfc63f8b2b18da30fc65683df08020ed41db89c11306154c0c281890a4201ec2bc405d8e86197433881f9138203ec1da805c85370a240228a9f071e27e41cc89a500562a4414d842b952e1cb425d8a7e80bb32b402e898285130a240228395028219d2144c0450282073401583fd008a10ac3c58288885701140a0802b039a03c61cc89a71a2a0ff41cc838f09ce03c43ca828996263aca078c9a1134603c44a88c391c4903c64d187430ce2261c1e583b512ce0fac02ecad907b2378a028c3630a060a5a022c051008a01740788c4905a624ec015862f00ea141414e842b0511141603a826504c22b5c75d81568a0701a4659430f8e5625ca169c3fd15c503c668a804480bb0c3c6988962808b0144022853f00ba18c454b8c49127600ac1698a9b01e208f403a82e908d711341ea40f185a62a6c49d802b09c203c454f80750c82130c1ea878f19be1134174823b1b5e111423882ec85d3190403a82e9053903c603a802b05a624ec3a18a91153616d432083d50c0a337c22689c1084e2d9c33b88e311d22bc4596877f0bae1a8410780f105d30a8417487b915ae0e6e097815485a70ff449d802b09c21b0c03a839b163a08f431d82a105d22b5c13a8d9302aa00541a785c303f217a424982d306722edc26284610a0e140c282871b0b521db4295856e87370e6c54f8a910c2a0f344e083110cda11ac4b7463180ba14fc028802b19ba18c43a2867313b20e1c4fa474593b60e1c4fb467380a214fc02e86310e8a34bc39380510ce51d1672a829b0dbe00ac3c58b130ce51b7e4ef838713f519ce56589d28c6300ac27083fd0a9e187e3218ba900ea1c342658dea8a9f337411e86391a5e35a45e684cb00ea2c74174846105a6)) (q (ReplayFast.packedGroup 6 0xe3470e40cf806a055a058c04300fe09dc00d80b1019e0f743a1838d062a1864489896f1a323612067c27700360f741c68315081e27ca058c10b13c20f6c1a689f706c60c5430c86a7076a12ac4d589f30ce228043658adb1ba2233203fc35d012e010c00d83fd13da0f6c390800100fe266466e854f1a6229c45368a6f0c2a00ac53a83b9079a32b44da8dad037d01fe1c689ec8087006c4b1840118c5006e1ae8097003602c40218a73111a2692021c0b100360d7404b83fd00fe010c44689a7085631ea021c729133229d4698895514de1c7c021407f86961ca46e7835d012e02c400d807f0e76178c446899f122a268c015862b134101fe1fe89991a6229bc38f800119ba01fc538802b14d902c600d8c6312c500ae38f81f480370d2c1ae8097003600ac0588a73153e042c29f836307723584656874d0bfa0c2408583fd0e3e00042af80af05622b6c4588a910c2e3b6c54d878f1a921dd2058c02b00360d7404b83fd0e5202c4067895518f629bc76e8a68819f0d7404b801b005602c453a8a991cfa2a02058c34b0e52373c1fe871f00020fa44aa8a75153a042c2f1836315260ad404986fb025222f406289c280570d7404b801b12ae258c4b28e65005625843c480d0805710ac4ad831512b20fbc4a081cb15fa0ee44a5401b803600ac42d80b1122a17f2058c02b00361d741fe80b10f421ce454b8edd14fd02c6015801b06960d7404b80cf051229cc08580b106c50a261a58dcf1a56178c53740cf869600ac00d835d012e033c539810b1661033e1a5882d02162bfc53c8d150696042c1b1820f15fe2d0c3098dcf0e861d7454a83150cd20ad46dd8b8d0ec2024c35084af11d21bec59681290bb2298c21385b31c5a13f428088d900d6135c2ae88870402006411786990cb500ae00d8e6512c5006e3a1834b06ba025c1fe871f0056000400d83e914e6042c1b1820f019e1c2c27e84fb084e14ec17881f38c2e16d42ea88b30ec5033e1a5810b06c6033c4e081f3152202c645881290162177a0f9c6170511033e1a58dcf02160d8c16183830569006e1fe871f005600041ae80970536006c3948a730d8e260a00dc29b07fa1c7c01580010bde1d7413b834b06ba025c172801b06c608cc1218247019e07cc4b48855141a26d2067c0cf15350a6e015835d012e0a6c3858729153629cc30c86a7062a042c6dd84fd05e310ec548429b82ea00ac2f7875d04ee0d2c1ae809707fa373c172801b06c608cc121824707a230cc0948c83083e2364463401b86ba025c01582e50696373c1fe871f000217bc3ae82771c4a0a6c1788cad00361a9c18a8dbb15fa26ec0dd8cb704820544117812908ed006e1a58dcf137e32dc120822f056a006c1c1c0930ea90bc62f782771c4a0bc435383151b760ed44dd42f1876a26fa14dc5ef0e8609dc0f9829a85cb0d2c0858a7314e20c5463e8b430c6e29b2015c35d012e255c4b18729005625041e5894503e631d44b0402b8e5231d4015417b964a2562015c7290e3e17bc3a1875d06960ff401589610c321a9c18a84d3128a090c1da8cb71296044c07f83d9185e2bf445588fd11ea23e42e182f110a22b24405824f0bea1c040bd87628353041c12383628097012c02485f6812f007438f8721012e27744b181a914fd025e00e871f0e3a02ac04b89db0c4a276204bc01d0e421c7c38e80ab07fa0b9404b89150696258453e8a950262357420c8b42860303543858bb285cb1c744fc8e8f0c4a27da166c399072a2622156c72d1b8507263908dbd1315065e1ec8bdc81eb003c00c8c8281570074055871f108a392c4ec40ab803a1c843bc801d0e3e1c741fe834b01ea29fc54b80ab134a099c5a5837d1ada3ae40cb83fb05f2183a0cbc267059a026a07acd150156007438f80f481570e6400e87210e3e211405583ff032e29fc4ee81a9952e3b3c4fc4197908a065c68a89d8832f0ee461d871d12aa0ff41a583cf032e04c452f8b4317ce18120cbca7b0c5612a2055c01d0e421c7c38e83ff0156065c42289dd04ba26220cbc19714fe2a5c4fc89a50262341a0cbc1971d1e34c44c5419781ea0e0c0e4899a81eb39ec69a89a081570ffc180801d0e421c7c42286f30de21bdc18a80f5195a06a44ef841b13b227344868d2b13ae19a430d87f3199e36ec5c688e311de23a435286ab109a217c59683a5011a100c6438197055a02ac64c41a98f4a1b0c2fe83fd1a2a0d2c38e8e7b14be04c471e82f50e722d0c1fd87a103521444229815481eb0c5442286f105ca277c20d89c513b23abc1a98a5f02620fe41fb8d5d1a562bfc4eb80d701ea19a430d896b0aa62e3444984af084e112c026845a85cb1e9417285fd94fe141e7678a9688332bfc20c85fc85cb345438e83fd012e0d343618e7b14be04c41fb87390f422b5c172815487ff0ffc00e4301803a1c8438f88450e3a0f5c1ec8cad060218443e785070f3d1f3e1fe87cf0772355a3e7c3b90f9d18464b18e79128d0c0600e83d9195a0f5c390871f0e3a0c0430885070ef33a3c68a89f88a0f0d4c52f837d0a0e266a308c71d129218446f08942860300741ec8cad07ae1c84422871d0602184c1ff8779138a1f3e3da8eae8ef30d342548a5f0e76294a254c73b14fd0ffe3088d1512c50c0600e83d9195a1de41ff83d7108a0c0425487a59d1e345452944a98e3e) (ReplayFast.packedGroup 6 0x34544d3816b13462684712895080ff004403f829b8856044203fc0110282073403f408b8e9a056c2bb808b074909761888afc808f05041ca8046812f1c443a88753012d07d634485ec83e3044c07f889e83932cac61f831e831f19ec3338878816700441ca801d00be2774539823b02260d8a00ec0ab153609dc0088395003a277438f8a7f06962a5c15682670c5202cc09b832504960a620b2c223002502ce13b82ad04ce18a409b8521049602ca0a7c6890bc904461fe838f09cd03c64228a5680ff0e6416680f1133101161ca8010808733dc6cf401b822237544e340138cee218a008c04300262a6c008820f12c6006c4ee884507fa0004022893b029e10ec319807f166617a20a7c043003627740098a9b0022083c4b18a910112088c4d289c100ea19042ce40b78b82357a042c0f9016d004e008820f0086258c00d89dd108a0ff40008045127602142af8adb0082227c0a789a5021a2a440098c48829f2774044821908761d144e040858022083c02189630036011449d8a9f010a269403a810d152200ac54b8aa30c5e0e744fc410d887618ec04dcbc1031e3362042c01b0086106a008c043003631240218963008a006c4ee884507fa0004008855f15b624ec0fa804100ea227c086809b1536004c548863b0109026e32087b91621004e021896300ea011400d89dd108a0ff4000855f15b6010444f825f021a004c4e0893b0136394468d8a9705d627fc318410d83b2350a04dc04312c6011400d89dd108a0ff4000855f15b6010444f825f176224ec769814d1382394454b885b0b2a2d7c6b6809b09ae2b5c2628d4c819f09a41bd4041821239a2008c01b00863124021896303ea01d454f87430036277442283fd0002011449d801102ca10ec31d8463098a0104656833f053606043b1865d0a7633b2020c0cf07f23baa008c04312c607d403a801b13ba2a7c42283fd0002011449d8a9104ba053c0088cad067e0a6c0c08b671c622704261864107aa0cb40e484631556010468d844c80230974021896300ea006c4ee884507fa0004022893b07f20fdc56b809d00220554086813103e22a6c31784c0829f010c54f81f5152209744b180750036277442283fd000224ec0a78cad067e0a6c0c08b671c622704261864107aa0cb40e48b1108c62aac020818308990a6e021896303ea01d454f87430036277442283fd000224ec47188ef15e220f43bf835f0d42035c0a9813102520bac0f8414f8086258c13b801b13ba21141fe814f00010976021896304ee006c4ee884507fa00041eb83d9195a053e1a9814f0d5e2a6c0158a9683eb006c0218ed4819f0e7c06741658086258c1ed89f907b232b41eb801b13ba2a7c42283fd0002011449d80cf83ea033c0fa816506f608fc76b41f584be08b40b240cf84c62b5c00880cf113d072e020841e839301d41ea839d05d211320a7c0750f6a1abc235407f8c6601ac21f8cde80a3247c3a88774808b010c00d89dd108a011453940438086014403f814f0c7205a4243414f803601fc1fe8c390a95025e22084f880ff025c00d804300a201fc42283fd0002053c0e483190dbd072642283fd00021ca469a89551501053e00d83fd0086014403f80970a9621141fe8001162e1e2c1734097812e0c1c00d804300a201fc04b814f031734c471c414f908a0ff40008cdd04ee07d46db40cf80d202c60848156812f006c021805100fe025c1c9899e812f006c0218051012e0ff405889a10a9639f44cd40b1872601fa031c10900c5025e00d804300a201fc42283fd0002025c3ca8b170a95025e2f7807f108a38942818393134501fe4eb83fd012e000403f89df07fa025c00089d30f162c4a04bc71f0e423abc4ec8e7d138901fe03f827719ba097401589da80ff0ff42a583e91c56276c25589d91cfa274a028c04300a2211400e8bb5108a00743948dab108a007404b8d3100fd025e422801d07fa1ca4000895514ea29bc04b827719ba00ac5384097908a007403fc3931331014600d809713a1010e00d818a803f02bc2af878f1a920ac455a401b86ba025c1fe801b0086007c539893b13f2042c390800100a22a7c2af84fb1baa0b4a028c04306ba025c00f8a73003627e439083db021624ec03f89a509220ff4000810b127626946ea84fb0a761d0c548807502ae1d8c0dd8ad70b46168447188ef15e2217c3bf84030d420bf40288a9b0e7a1bac3098629139e19742da8a0280a326943a181f5127a2a5c4e08265046a014203fc01f0036294a00fc04300360ff403f80b1019e007c0e48000803f042c0df893f134e375400f84fb00ea072c39c40cf87fa1d74067814f0001033e1fe8b3f019e268c00f8ba88397168c0ab401f82161c2c265801e819f042c3a180cf1a56072c15a89a11a660a6a15acd2f047a2c1a14dc10b120e210c68c84fb130e14ec144c6710ecd072e4f083db069a148c4c540cf8396033c144810b1a6224cc6ea84fb00ea055c2d18002851337cc067cb3f02161d0c0158b2b133e24bc47a8dd5159213ec27e853b0ece2fb44dd823506c62c1c1a783510e72033c44041cb87b611e44c5802b1a6227d2058c04300fe006c1fe82770162072c0d18e8b11f63a920e5c10b0a6606fe4aa870b160502c613b804300360ff43ae80b10346053e0a78e8e8163006c59f80b1037d033e2d180ce837f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c33b8b7c883339344d1440b826225d4205440f877e26fa201c45509f91006085815087ff0ff41ff8d351b010ffe589873f0c7e29f21fdc72714d10fe621e84351ce50fde086863b090e2244116842087df10c4157882310cd0fa638a85c905850f7623e8019001e005c20f842309f10f6e33c82cb09121762129c6a904a617e20cec74d03390f6634a868513cd0f564fe8747043e0d7413b854b0e5233345a38a2287a31d1c3e541bf837e28921e7c20f04462d4c15041bf8c7a28740df8cc487732e041af41c1838225c2184c1131d2d0c166f88cb5131d0ad64598816837f28943c48d791011043e182810f167e2892087c10f06122882087c1bf14521d0c0878a1b0216246c68c82b51a5626bc4c78a230ce20c3430c86a71d210c260df8a290612278c0878a1b0216246c5a8866911c60ee4561873b0c26345451185b508e6280c6ea898e8613043c50d810b06962bfc50e4305821e286c08583ce837f043c50d810b037e0f3a0d1c317060a2c2a087ccfb09c2288430f8d15131e288c0878a2906121c7c0d143099a2a288c59f8a250e3e349c25586a716a209e46c1410f9a2a288c270861f131e28844208a250e3e00044aa830911722e5408783cd135d0f3e0008a1d1d1a0d2c57f43b98e4a288c385870d030223a4596810b06c613f410784270876119c51041c1838200841dbc8e91a25070607385150aa613bc0e38b9d0ec623bc5bf818900520e3c452859911d230dc24181c1144d0e76432887e83832cb421386ff143a071c28a88a515aa15cc2a98599095e1fbc45c80e71232285c509839d023e051c02a8d15197e34d40e08a231c4a28844c78a250d4619a4643439d943a1c9c1cac4cd0a190e3e4478ac918450e3626386ec8707186c748419f87ca0e940cf8780869b1e2c078431f859a132c59443198e8619a43f9897717e223a216fc3e307460b7c3bf43158aca025a188c35f165a1c0453143098e4a1ca4511847313c50bfe0e3854d0cee1d1c3b288ef16fe20a451a8abd05e30a9417f82c685d311bc23d869c85cf2b0c5788d8f16f22cac636824f088e0f5c2b98df685a700444e0878d135d01161a58044856f091c1198422855b225c1198247084104f60d3813c84cf07fc101837c84bb18cc771421183d23a9c00041f58d0a30920e7c35710e107263348a6c829f11040a741c5892e1a6a0d7c2271a75065e12887dc832b131c572416f8a8a331a088c07308b9043e30c890281eb122c3488b54816711f400b80f4814b084412881208143290c49c8a61123e11fc58540479d362702022c1370fcd00ae1c7811113f1007e1a488e0803b10dc0fa401b8696297a008c07f003627e41c7801080370044023807f003e260c00d801d07de29fa00fc011003e011c015801b003a01fc00883fd073226941dc8a7f069624ec39781af022603fc1b0889f03ee097c6b6402b80fe2a6c00d8045002207141b2801d09c20ee46568a7f15fa1cbc4f5401f802201fc00d801d0abe00ac54d801f0f1e130c59b85a703560ba4008807f12760d840fb82ac805701fc00882e9003a006c2af8011038a01fc270893b005601141cc89a50772100c65688570e9a2bf457880a5152e216c350825d04ce12ec087404586220f344e0402b832e006e03f801105ce0044023801d003601fc059401b802201fc548804700fe00441738045005601fc4e0834b003a004400d8a89039e2a7c3a18a6112720ff41cc83b5134a0f2c656823513062f3c1b1854d11c623bc06b811301fe2bc442f8b7f0312227c20181bd014219540e48a9681531be454b404580fe2a7c008801b1512073c00e874316ce0e6447789a510be00ac49e840314fe2a6c17e864102de092c1b080a8805701fc0088a9f073226941a5893b07ae0f643578cad152e00ac54d8a7f0e5e017c60e8b5f0476065200dc01100fe01144ee82e700fe006c00e80b3927600441a582ad087618ec11e85e919b21c2438782d2803701fc00882e900fe006c54840a58efe029438e871f14fe15cc54b827b1815006e00e807f153e00441fe838f073227e44d2834b003627041da823506c6044c07f889f0caa2a5c0158a9b0c820cb40b7401b80fe24ec00e80110732269400d83fd057e0f4403f8a9f002200745b388e9165a23bc42f867701660e644d2838f13f21d0c1db8983038a24f42018a9b05fa19040b7820f1d720d8426c84fd084e175c53f8cbb16c105be1a583630532044c07f8ec2816701fc008838f13f20d2c00e8399134a2a7c49d83d707b21abc0598cad152e11341da85b50056270454d867716ce130c32083d511d211640368b2d084e10d42eb820f06c607dc07f816f113e247c12f82b6803b01fc5398011003a0b9a175c1f911621ddc44f401d80fe0072156c39913490076156801d13490ba61ca89dc85cf0e3c4fc42e5877632b2169c5c31d690b3631b82b0858733dc27c84351ce90ac621d845f08b202d403b80330062336212ec7150b8e010a03fc2c30e4e2ea403f8047002101fe008811105620ee4656807f00220f3c62183cd168618f43158399130e268c12e89a0858700440a081cd1d620042158c07f0022050455f42ad8732004214dc53b0b7901fe03f829b002101fe0088141039a01fc15682cd00210ab6156843b05620d846968b4c856335cc5a642ad967e00440a08399039a) (ReplayFast.packedGroup 6 0x25ec39c46b5932e22e2357c727183e1812354c26501391a9626a853f0e350ffe3938a7c82932a6c1ff8960809f013c0a4409b809e026a2f1c04f0bc508460278210856f013c15b43f9809e0fe20e5c04f03950fde02783f6821b013c0864043809e010a0fbc04f03ed18b6027862c8d33013c7534625809e189234ac04f1d69183e027860e8d13013c5cd4477809e11da342c04f1b3d19ee0278b9683ab013c0ea4667809e336a2fbc04f0bed195602787b88c7f013c641441f809e107a212c04f084918f60278b8e8847013c211446d809e11b2318c04f17f10fc602783f0840b013c102462f809e2cca04ec04f0139164e4ba81311ab507260e48a70833315dc0cc8592822319042638110827704ec28745ef8dfa1c0c5cc446b875a32b2094c5ef025106562f78194811711ac04542ad855a022a07ac0f501150f7e2f783de861f0c3c045462d91e2022a003c5ef000d18ae527808a8c533a1404546279aba022a2f8c5f101151896637808a8adf15bc04546238e96022a310ce7d01151876601808a84fb09f404546118bde3892307cdf901150ace159808a8c1b1f14045436786ce022a176c5ef05d9182e5d5808a8c1330ac045460796aa022a302cd150115180e63c808a8c0334e404545ff9962022a2fecb5b011517e6695808a8bef20d404545ed9976022a2efcc5b0115171e645808a8b8b325c04545bf992a022a2decc29011516ce44b808a8b3b2ab40454599970a022a135c26b011509be137808a84cb099404545958c06022a130c261011509b6136808a8897112c045454f8d72022a2a5c6b5011515162e3808a8a7f1cac04545338c52022a291c62d01151486317808a8a2318ac04545038c42022a273c6270115134e2f786c084e717bc13942758bde09d2260c60b011512ee304808a88fb183404544758c0e022a229c601011511362ff808a8707171404542f38b7e022a134c5ef0899078e2f782f2812b187404540538bde1cc2027c92712761c9c0f1809500a6013c5e841e39276249c0088af7123505c612185c11d45022e0458a96829b1d1c23a412985f20bca045c383172212ec04589d9025227d41c48e57152d04a60948a96829301d40988bf3175a3a9a094c12916da2682094c72915e6022c4ec88450b121ca40a68a99029214ec23e8a9512621ce439d8637151a28bc3a181e30cd21d7c21388ef11d220f45968a63190e1c04094897f0ad613841af80d701de037c27e87a309ae11fc2b64129811627641c98a2304ee1ca4094810502e105360a687388293052425d41299266077c749815702a22fe40358129025a221c04e835504d10eee2a3882682932a5c0a4858911ce29ec04589d91a6a1cec4d0838913ea04c476f845302a509a6134837c8003211459c8000870f077c60943598e5e301a0a4ca971246052425d8e3902e329bc04589d9108a16240a68a990a8e035c4d0835914160cfc41388ef14f620f40b843599342022c4ec88450b12053454c8a6f0a8e035c23e8a9506b20eec4de867104321d9c477883d06be0cf41c989f514460b5453d43598116306c4d08a7b11ce0d644fa813118650d66045838913b105c604589d906be32fc517414d8f1a00020a4c4bb0292282c0088a2314f6135454b88e701ae022c4ec81050e7225fc39d878d15322f3c477883d17be190c4d08aa7145d052625d810901f2221c1ac8105029a035c23e858901162764499838713ea05244d0839314462a5c42d83ed1c7e0dfc705820b02e21c443ac875707f213e20a4c84504be000471f83ed169e04b40a48b9b0f390e1e4bf89bd08fa2a5404589d9070e0cf41c48a2313422a5c1d98a99085623bc41e8dd9151a239c697414d811627641dd84d30982221c08a814d13ea0e1c273414d811627640a689a10726139e1d78a2289a700fc6808a7a898303e425dc95f08fa2a5404580a688fb004423e8a22832b131c04986410dda36240ca44a980d22c121a0c8450681026e21d809a8117022c1c144998c661ffa24ac35116b91226338890a87ab1d3458740c782ba031a045ca7b077e26f41e18a9908fa2a541d68a0b0e8e0f544fa8345078225fc51d89311d1e0f84244842b11c62134578808b011a0b7c1d2877f0556058424c8a97152a32fc69a8e2519822682248c1c3031111f623e8a7b148a2a5a245c549170d12265c88a9688fb1e5c54b42ff843a0bfa1eaca9707aa2a1469f838288f30f9404543d587aa0f0c1c143d58e522ea454c89a10022288c1d683c1077e282c4bf89bd0a9a1d1c3948a59147624c423c830d085619c447188e911d62bc4596880d0e76184c31b86d10d962a3425a84b10d561a946648a5b1786128c58586ff07a911e66ba8b1314f50f560b08524873f0e9440987608707004451143199c52292a013ca290e8606fc13b835d1232284c10c830d0ce21d845d1854b11de23a44148b2d058e30e4510861b06320e0c6328c8707b60f5466080270d560e7c05182af103e20843d587d301be020a235c5bf0c45119e0df8a26888b18ec3bb403b80761254222445b908a0cfc639445589ba04ac287442b8a9a0a22205c74d074a02340ad815d0f590ffe1ff840f081510663cb83fb87f61ce2207c7971749102e5388d15134624dc1fe8a9514fa2c4c26a8727197e368c3718a8f0e86102c4fb841902160dbc207853b0837)) (q (ReplayFast.packedGroup 6 0x8f40068069095206a414e832504e91f3e2af87748f3f1a9c63686c90ae612bc2d3477b87ea04cc1bd457f8bce1b9c17b8be48a4b076c2bf8392866b0cd40ca440b8c820ccc5cf402995e221343a1866d043a0c3430d8cc1199e385c52d8ca3190e0f6c2ec8cd50e021bfc05189cb0052067c51c87cf08161e642a1877b0a491e660ae81610fb51e560da85aa8eaf14fc2258bfe8cab076c0f6809c8b53004450d459d8fde32222b8c4c308c1142e37686ef0c9a078a252c6410f290ace32a86ec816f0bcc2a580b70f0a19f43ab865b0566002c10081ca84d709ac098859d0896142c137879884fb0bcc21d86390b66129413e85710f0a16a23cdc13117651dde09881eb02aa164c29bc0710c62297a135c4e70986180429f844b0f3e16743018461086e09ac00c804d17fe076429b476b89861b02392c4c309ce112c360879f0b6211842468d528d831e3c0f681db0e4918e626b8557154d110626a853f08961424273877681b3057406c818484670d2c42d871a812f14fc26a879a80ff1d74383876b0fde01fc04b823d0c721cdc22040978ed61b0411980968d831dac4048231012f1fbc04b876b0ea61d4438786370d82179400b81ca90131dac3a987510d8216a23fecb1314f91fc658989b68d831fbc04b870f0d811fbe1c086f18022289a24fc49f0de1068e24f81a285ff127c17f440b893e102a3f3c49f1899063e24f818e8fb7127c55b4673893e19ca351c49f0d450c6e24f831a8faf127c6cb47d3893e33fa3e7c49f1a091f1624f88a28f87127c5c943e7893e0f9a3dec49f16150d6e24f835a88d3127c23447b1893e1ec20c6c49f03191ede24f87b68f77127c3ed47b9893e1f5a047c49f011d1ed624f87c28f5b127c4394693893e1eea2efc49f15790e0634987ad070231c2242cc8d14e50e063d686931c66177c34982770ed61c1c389848507011eb61e189dc87030e041bf83f30ed1177e04b85df14cd1da60ff8272897f12fc2d8400b80160054124469394ce269431d80970e1e2c62055c63106fd025e3a887530b9628cc3b585e10d22005c0078019012e234405588990d26312c5b588b08d271dac38387530ea21a4400780190d261da41ae82491a52352a3b5c7530ea21c3c3b587ad0d22005c00c800f083e18dc2f447ad8ed61c3c6e0434d8f1a0d323b5c7530e1e352c6338a6688832c8469489dc862b08cc07f846c812f1d443a984410e1e025c31b831514cd025e2f2876b012d04560ba81148b53006473b45378afa16a2297c52f163d14d629a85370e351e9600889ae8f43076c04e422b869608ac12f88751ada18c43448073052d1e7e22584588f3b08f42c747998afe027402684c508c1127e526879914c21c9c5d489950f3a1e7c52a8617093e31d452e479f997e29823cec60514c11e66530871f0c091dde261857b089618041fc84588c5b098414e44a58a060ab421d85b30c5a117c22c823d048e042c6b144a18a060bcc3ff449f8f32299425284a1093e1dda3cdc44b0a111e665268a610022339c50b479589861bba3c9c5a70b6206ac0f68725813a0fc42a786ec8dfb07ac2d8439f8e8e0e7a16fc74d05bd067e3a6819e829f11bc0a745af8e3e1c92129c61904a5162632086fc833b1c840ce43d58e420f52108c093042103c63c880f083df16240f7456d8b1215b22b4c5890ad1129e2c484a68b0716242c145858b1216122b5c5890ad50e4e2d783928b5316a41c945ad8b5a0e4a2d5c5ab0725169e2d383928b6316c41c941e983d20e4a0f6c1ed072507660ec839283b7076c1c9457b8af60e4a2acc5590725168e2d183928aaf155c1c941eb83d60e4a2cfc59f072516862d08392899313241c945a58b4a0e4a262c4c50725130e26183928aff15fc1c9459b8b360e4a2bec57d072512fe25f83928abb15741c945638ac60e4a2b0c561072507860f083928f1f1e6c1c9455f8abe0e4a3c5c78f07251e263cc839283cb07941c947838f160e4a3c0c79307251de62a5886e81e31e3c07845798e221d443a9857888fb14fc225847c8e6f2da41a687368eef19a42da8cea8ee3190c000cb3b00011bf61998bd888eb11d4304864d0c0d0fae21d862e87271dc44ce8a8907d627541c4839313e2287c37e8797162d1cae5dc872a8dfb2a1c54483eb13aa1dc44ce838913e21ca439d8da70dfa0fac4ea8771133a087c69385108ee320c454447598a7e112c685475585ee09d23a5c6411acd1d1608583628e7b18cc5e04731845609842998d3688631204218839d096d1cb631d87c087a30d141e8415f83ce057a243c1e70bed043621d8075021a121c116823f04d218f426a80f909f910962e184248e571ef41af47258e861864338830d0d4e263235cc72916c50fae3028cef1506004450f86b907d603141df89b887d71a9c37e86690022287c38f8743125229441d683bf0956060466683eb13720c4c18188e3042a2b0c5788d8f16560674636825b034234f235cc0111b1a1ae238ec6c300223632103c30d040d0ab615680ff0c591bf637e8011143d1bf65448a8b0f1a1ae237dc44b08a917f634385fc83530d2c0d446f9888e17ca2bcc57905850e0e3a883830a96196a37bc1cb1bb51a0e34187828de714cc3c883330cfe152c37346f1803e102a36fc77108291b463c88bd28d8f151442d83550e351b0621b8ce08d73) (ReplayFast.packedGroup 6 0x260c07280f711de20f45ef820f014e0f4c31d8e6f03ea18e46a38cd881ef2a6c0768a910e8629cc3b0814d0cba270411c863b1a4501be54d80ed152201bc53940ed9ae22d42037c0fd164e10ec44f84d909fe029c2b0405d93ba097c131824f12c603b402e8a9f00de2a6c53f80f7195a05b41e289c10ce221540918a91041e38120b6ca9f13060f4c2a98d7f152208e470240f787da0ec402f8983164e154c6bf8a9080df017454f896313ba01bc3c780f707ea0fb46568d51041e07da07bc05d153e01bc3c7854712c614544ee80ed04be098c607885714fe23bc474820f00be2dfc01080f713060ec465683c51382384408cce05152103de2a3851501da13840ba81c7023201b403c406f80ba2a7c4b189dd01da1384131806f0a2a151c07b841503760754607838f10ae260c08c8a7f11de23a4452820f00be2dfc010848b00f212bc14a850a80df195407b841480bb13844ee896300ba0f2408c80ed01e20ecc65683c713821904131816d07be105405c809d034e06ac0c08a910d0e15fc74e835700dd06062da822317be20cc53f845b0e5e0e520b6c0f101ef0cd4318405d92c6098c54d805d195a0fb407b405d9536258c131805d07ae03de05380a0817b017c53f405d92c6098c02e40a18f0205b43d0841480bb2a6c02e8631013a029c3c0880a80bb277407681dd152218ec593874d067e2a6c04f80731c06083c11c89c1014e0d7c0f684c510660f2405e884d1306021c1d2808d08de11c40b0815b054a0aac05040318de20354307819112c6269407b89dd0062121402e81c507da32b40c081cb03ba2a4431d886683bb2a6c4ee88551a3d072e5f1863083030fb4318809f10ce2f8c03986130c762a6c14b8e31041e060209cc0810f31017607b803113ba064424289a501aa0174307411784460ee202ecbb11b9a0d4c656830100da19045488297153608dc42a89c0806303dc4d286f101aa183c0c8896300622a7c08b837b039607741ab8355176207ec09c86f700ba1b7c2b381ef0abd07ee5d8835706f604f436f843d00b907763fa8a7e8397258c08b8073052e071438c835706aa2ec40e5803d09f9071628f837c82db07b43c08414822f2a7c4ee8631022e2f8c099c0a71535045e1f68cad0c6207b43c0855f07920f1c4c189c101ca02d414b829f10b22a6c42a8a9100fe17843e740b58abe02d42d8403181ee27744d286f101aa183c0c8811700620f5c31883ed02da04cc0f68409098a16c2099c9c1026615341e28982826727043ef809f026505b61f689c10c621f7c04f83d70a7604ce656833f0e862ec43ae88451272209c471884d15e2067c1d182df0efe192453f808f1c1a2d2c41081dd08ed00c608b89c10a3e0df438c8bb1046e0a5c018803509f9045e08b8a91026629fa0b3cde3029904ce15f875d0e5e2d2c26a8c191d3a32b414c82970c6a2a6c3388aaf11c62bc4629837b00be0df409c803108861afc38b809d0bd613fc0e286530c9a0bea08bc9dd09c221144b18939148616d433b8a7f0e5e3064656833f0e8e045c45688b5165a21343e5883d11d238643b280e501d2036c28e83410fca1fdc34f82a702cd045e4ee82230b6a172c15f85d10c260a646e6886704ce093207dc78f1a4e2a6a07bc1fb0696269406a8191052e04cc1b1886f01f600c407b811682671bc44d2851f0455035637882fd0c1e06444d2833306521a2419183311536270414e837504be0a4414582930786277461e8a9106020de444f8d6f02661c243858bcd1012352c0b680d5079204621bcc3f51c0a0c0403f843f088a08fc134845d0d22352c3848715094e15f41bf8559035b06b429c4375934a183c14e868907ea0ca44e0833315360bf43bd837b036a06b41e189dd187a2a4431d830100fe3a746b6870b179a352c3b98538853b1a241fa833306460bf414e8b4f06f60a2c1ba8a911c0a29fa1baca9f09562a6a14eca9f06662a6c3538329138219c434483f505fa04cc09c81ad04d20a7412f828b06ea0de444f8c7d1522371422284af0d9a2334564848f0d3634840a68cac853b04cc54f8a9b09562a4474e863b06020a746b6806d0e122f3444f85e9184210dc329869a90df07c465b460f8de2183c4d2405d9762235c01e805c8c1f183c53f486787ea18c43448be083032a444ee8cad067e2114361893914862a7c4338181106e16e447180e901b6213457887ab05be067c349486795221b0c54f8e310ba222cc55745718c8215c2180c717047e2ec20f4c03f02ad06464d2804f0de101be04881a5060100de0f4806f017a055c01b81910b6115c603a857090cb05840ad87bc90c70044431804f1a6a289a431c04f10bf004450e485d80d2372242cc4c90b6100e601c88da90af1d0c6d24855867e2aea429c1eb182500de01b85b090a307ac0ab404f96da013c53f484b8f121ce2424c07502a9211e3c78a9a9087154c1c74841976217da41bc9dd195a2a7c7188122906b07a40ec809c90631364211482d89b210f421148238a8a098423e481d898616c2396c4c30dc908fe11f872c903301fc644475596221d5240ac2ab054a1ef2409c78f03d61052236c0ff022611b2357c6af11c5203e06b8dd8893702f4377849b010d202e0ed8414901318ec5e047f58e5e18c4602867a8fdf1904261846284232fcc0988211176512a613287f48353))) (q (q (ReplayFast.packedGroup 6 0x2fcc09885930df62d1403586270c7d0d5633081a31b690d4e26186c1062e149c1c943479dc602721a0c3370dd10cd61f0878686631064538432f80222882195c011037d0c5e26186fc86031c9453f41038a96247a054c5450e2a166405481028463017c165401784620192007c019001e005c21042f595a20192177c72710bd0a4630d829082bf190c5d78075086e118425381e7176e381c0af40f98c862ebc03a843508c2129c0f38bb701f2057a13acb1104e90b8e087894c85c320d41c942d984b62772046c34507c20232169cc1100c90aee1798474853b151c3af4297865e019214ac5650da10a4e1d7806484b7096c00889c883d319b41de8064817311845b9845f017207a2148c8b70655096e207825a851f0ecc656428d90561a4a145c7a707cd096e302828b07fa2c843c4825b138a276c4e98d6b197e262430889d704aa16d433484731afe22e429d8547172a27442e784271a010a2e58989d284b7276c5a18caf0c6e275c58b872919ca277c309878913a61d0c2da866905ce22b447185cf0ebe109c29d85471a022742056c6690e8e0ff413b85b50c2a02b43f988e311d62b0c578880d0d4e1c7c3bf89cb00960f94088416d878a01920b2c2bb05720bbc25d40ad8c2a16d433487470d4e05940b38013095603b4665890d05c20f841f28215015a05b412d42678d4e0442131c3c700c9097e2da84290d4509361d783c7142108ee2ba8cf884730b8c70f422d8e9a0e9400f8798816b08b405a422b8ee2263a0fdc35d03ef31a44b141f586ba07be6f4896283db148c39b41dd8d4a29fa0eac03113f1072e2b98674838b1a245ec41af84ca2f620d3c58b0d9106961a283e10e9a0e9462b83d4832b15345c3419189aa1d64057806e830b1e442af876b103901be29f806e830301d435d416d90221a4a0a6c2f30bd217ac04a869a82231b2c08886c8827b0d1c45041398fe6307c47141338f1e1292037c4d500dd04863c781e50ac2207208cc6cb0d920b64088c0ad063503f61aa8e7081f720b428040f784da1514273847c817b148441140b58b862022050c1af0f5901be225859900f22b82032c9c100ca26ac037814107221fe203cc1b50b05019605a8065014201e468b80b500ca26fc03c806f017a0f0405340bd93821ca405089c300f225a42a689c1016a01944df80a113861cec5d486050c2618dc4c386a7137636ec69382791afd02864e0875d017a1fc203cc9c1136e1c9c65e87a480df270405a806f138201e44dd8cbf136d01e605a80bd13821d0c03c89b50a8e01944df80a1130e19a430d875f11c623a44758ac3165a203430286a71b1e366413c86ca81e318dc39f40e984aa19a430d874308e635fc56188bb0a76232c47b879e81b7156c401407980f202d63f889c080f3251403289bf017a27040508987121200444d78789016a26a41d689ad00f2184c39985e31376035630280bf8e861fcc4718af115861a9c38f85b509562f0c18b87c4816b261c42280b5071226aa05ec2d31385019603289c0816b01b44db40a19382190c4e08079964a26da037c7890f4901b60988d450e5e135467e850d1a9e297c282821105ea06dc02640658f2e1e92014cb5111c623bc4748829165a00a202fc07d00f601761a2849e808b0f842354031934a183c06a86f10062098c01c80450caa01741078235051a0a3c11e823b15222e0c07d8d27082a2a6c31883c10992126a02ec6f1134a00c4131803904be093c30783c3153e0d2c53f87f5012204640768064808b29fc01c86f1170601b4656874d00720d2c4d286f10fea027c307871f0062097c127819112c624e4521805d041e08d411e824b13822a4405f804516ce16d433b83d711c623a45788121165a2f0c5ed877f0bae15d435886ad0d261ef421687aa80bb0d2c3fa809110de29cc2a38c0f11c62bc402e805f18a601960fb8a9a80bb151c60788ed115223a401088e315e22b0c42685150e9a027c49c8a4300ca37b402e861301ae1b1460b8d0d09161c0c37f848305be3b142fa406d80720eb4378405d91d200844778b7f0a2a0f044c180e7038e01e201cc9a50322183c06a86f1006201bc4b1805d007218d402e8a73087601b43188073098e118a036c25f164e227c02e8a73087618d4131805f04d2044404e8d6f0e121cf424c828d08ba1b7405a8414807329cc4ee8263049e24e45218a9100722a7c07883c9078e0ecc4c189c1195a03941118bdf106620ec09085d30c8201b40ca83df0142105404e84bd038e06ac0d28a671186352448f87750c8a14ec0c4818500fa04e201cc263049e01b401c878f0caa105201cc06d017a00e44c1406d8c62102419a403994fe1904361806d066a380c263805f082200e205ec5b51272290c1d883c5195a27045b386770446238c47481230242116c59680e901b61a7c2eb87e508ca1e8a036c3fd01ca344c53f88ef00be1fd441e806d06760f3c1af40b5817a069c0d58a6b14fd01be4d281910c1e0354378803100ba097c127806f153e02d41e386f0817b1c6438584d909aa04f41bf40b5849e097c02e806f153e2a6c53989dd12c6270409982630f02157c050865507920ecc1bb83730c62260c65680e510aa02d4548807f0eea352c26b871b0bb61774150406f953601bc1f680ed15222c9c05e406f95361d7453989dd12c632b40768a9100de) (ReplayFast.packedGroup 6 0x367207cc3ad04b5035600880451b1628b4490875d045e345c3a180d504b602fc33880f913320c340148a6d0bf21d3c1e084f708560caa07cc0bf009e062c1e089ed0d4e0cac0ce854d166a0a2206ac011008a362c3ae822f1a2e0d7406a80f9015a29b4129c4ad14d103e60c580d5808a266406a8a6d169a1ca41c489ec81ab00440228d8b1242186c06a40458eba08bc68b8141029201140d38604808b1d741178d1701f2094c3938b25053614445a6871f00da267c4f9838904b602fc02285ae853708bc65f8a8e84a71d741178d1701f21d0c0088d81133629e42fc825318da23d456484f50cba0a6c60744f58e8613d43af42538bf21864353871f124a28c43a184fb09ea1d7c47188eb1586203412986c889eb10ec27a44fb924a28c4338866f0cc2388427b8d131bad13de30c86a70e3e238c4758ac3101a094c36740f99a6a062c027822f04d203e20d3c6a70e3e1d0c33485b50c2a13dc2e788ad165a2bc447488cf0efa069c3af44f78c2a16d433486a70e3e1d0c213841709ea1d7c6bf88e311d623b4093804915862bc440688a9033217cc3be8b2b04761b2458684490b2220ac2cb44f58a7615342808105820a0caa0b6c16d065513a621f862287ef10ec5ab83f689b3168437642cf8a7e041a0b2c561065502de2a980f30e5502562e0868710b602542fe854b070602dc2df8165059d124e18682191cfd11de1be881c83cb0794195c32b1305103e3c087ce869f0d3c73842b78876042c56282b6862b091c18a43cb89aa1662083c52100ea02f437d863c80d3041c0348156878b0d2c2fb43b58f1e0c5a195c32b162625e2195c3b5130a1e3419543b59b5208bc4c083b504b602fc62089670773031430243b58c0a08bc4c08743076a25f462088d319990ed665f897886c31e24491432b802225c218cc6690fe622cc5314017802e0c6212bc2570fb10c7e3db818e85cf07344cd42bf8312028c25c82df078909e63938a7884870dd416985e519ae00f43174241817e096a117c6c3081e0caa105c275053d030606087e2838311cc4d1403f89ee00fc68440e189a2038427440fd857e0ad2074c0110e6902fe1df8011017e03a417180fd143503ae21780eb09d503f61dc83cb038228a205fc3b9077e02fc11a8243002203a40df8a29065e263c3618d17143a0d840df836f162e14ec4f18e2f124502fe1da83bf195a02fc00880fd0e320d44184889881fb361c07e8362817f0044074834f0e8a0efc5148d87017e2ea44c740bf837e1b0c68b891904160cbc30d80bf1245082e0df86c304ee345c18f40fd822603fc23b40fb81f613ea074c3bf01fa00440748b1713c503a607e801104160ee451481bf0006248c074898e841703f409ccb130e7e18dc53c40fd81fa0ed465640fd802209e43c4832b0f06043c514824113c6229c4b880fd193e238c50e8139197e0cba09cc7290e860b9c1b640fd8e520d2c3a1871d0f120cac3c185a9092603fc089822f0c7e1c6c07e86c704160cbc09c8c4684831e241b2824084f31e2413c8cb7041e090c19780110f120cac3c18a291a4e181213cc7890022090618282e2845f1c6413c822f106209041b1422f8e3208bc1b1427989ae1c643c4869509ea08bc18c832f0022135438c82e3060a1ae42f88279131d124e3c48011143618143c480110e2213fc4c784d90ca2124c4f386390d2d124e249849709f113fe00887410e2234bc1978b5111c6307c50e44d980220b8c38984d9065e32d413ccc7d1a4e09e407644d98e1e1aca25dc4bb0b1d0ffe54e82bf95360ffc54d8ce50655019642e806482cb0afc0b24037857e00da126c24d00c9053615f814c80170afc00542e9857e0ba225dc2bf15810f661ec8064800b0014032449b857e2e2a043c2bf010d123e15f869c86530ca40324249857e092219cc2bf06710ae615f82b8857b0afc15e43d3857e0f4a242c68100c908de11b8064845308a4032422f845e0192120c24100c909161228064859f0b3c032432d865a019211ac23500c90f2e1e58064856b2a6c5388a9d08de0cac2218a9b090a0ad41df4485964a29f215aca8f0e86151c23989a317da1d7c15a851088df2a6c237832a85cb0b9403244758f12000a239cdb715350ed61da806488e328940798a9b08e211cc4fb833d090a11d4477883d07120d7c22289a3041e2a3c6ec8b531ad112163fe8a9a88e711cc2228a8e88eb344c6d14473944a013c4d1847101e62a6c10f84751b46344c23988ee88eb2c5c54d4473907a2f7c65682d514f911c654d846f94fa11963c48b12888b2a6c221ccbf14f910de35a8d8e886b00441d98a1c8013085c1138008821b18ec08644218a7e1bec22580750a4202f4209863c8833278c431898e87cf1d2464843df82aa03240ab43bf877e01921e6c4c30c661bba1e3c7150dc60faa18cc31900c90ade0858bbd056e13f21e2c7b711050ef62258608871f258c1de878d071d0ef639c896287730f3403243af81e62f7a1cac30d19e503460688962871f00444a640a18dfe138c26884cf01420ee2068c78301a10df626184e70d81045e19f811686f3197433885eb0487090c0324377848e140c3e0417182e201921bac68b00c90776383870d0e12239c0ee4373898e01c423142e189860b82129c6190d4e12d425885770f8a16ec2518b8904a50d5e42d8a7f0896)) (q (ReplayFast.packedGroup 6 0x35620d8604815b00441178a2508e205b2036cb130006013a013c22f0f1a1ff2012c22f0006006c27080fc800700440018025069a1e34087825a804b248c00180110282009c00d8001000600940368cad015a1e0c13180e8815b1e0c008885501e60cac58983c9143901b600180250f0602b2012c0010022006c00180250e9a32b4036825b069a02b6589843480db05041d982e2804b00440a08025004f096c1e182e2804b004401288f5172a37bc1a68b1304c62872012c34d004a2c4c49240258d4e1c7c3bf877d04760044012865f0cd607a43368cad07c2272c013821f00da22b45618b8916f101b62bb86a70c2a16d438f85d5082e2e240d189b119d1009e1318418804b1a9c38f877d0aee1dfc0138c4f0049009e30a85b50e3e22b45968ac3119e2de411c87fb089212d414640258d4e18542da8def1b2a0dac2e78227042e00944658118804b18542da871f15862de412f84490f960d0c43440038002006c008800304b6211401280270e8619a414e88e311d223ac5618af1165a203430285b50c2a1a9c6f781d3009631b459587fb0d9615dc11c84b50635009e6df801b0002009c5a189a70006388c12d4027803600040138733134e0044514800304b621141c489fb150201142088592808b14dc1084027934e000c12d83890425009600d80010006096c00880251452009c4d3838913f61ddc54040278022009423a8a28804b009400d80010006096c01387890e7e0a4c6568045015a148a022c789052632b419f80010cd22abc471884d108a2bc40cf89cb11d6203439f801b02da184c3348011016e087c288890504cd009e00d8001004a000c12d801116a223a4596802713c6218c4c781d30c09009e0008b5111de20f400d8011067a0e244c7864300ea009c1078229046e0d7c31e80f300da0f7a013cd6905fa12ac0c540258002009400d800304b6088c6938011008a009c0c5898e80db078419540458446349c1b0402580220114514400380220504171800303d6212c23288e715021a9c3c4873f0c2602fc1d68dbb195a0bf45ba8166800702fc33685cb09c208bc0018743053a238c47488eb15862bc4596880d0c3e1814308871f0b6a1a9c6ca87fb18da2cac0258321047208ec3658007858215dc168400389c202fc2e5861f0c0a03144d34001802208bc001832f0c6e00040788d17169a32fc2fc80250e161ca4265806d131e001c03a84610b3e16942cd84c510920f7c09f88df1132026429c8af516220ce41ec406d8022278c08783891391000631b810f00022722001c06d0f121cfc001863701aa2a4c58b83c31bc9035606a87890e7e144431b8003133e184c0a4825b071227cc3bb8a788293081c05f406d80360354117806d04b602fc302814b169a18dc65f872909962ce40af8a81133628c449281488297181405f80d509c2187c4968a37133e05241e18a9282930c343a18671053a13dc3a7406d80360354270835d029206cc6728a9314f201b41958d1311c623bc578883d045615cc3ad814b00ea01ac4cf811b071227cc4ba8afe82971d6c1958845003605540eb814b042204c45fe414b81e60d744f9833d06be3794107814a82ab0d742708bf302ae0554600812f1bca052e3448d6880db03540a48ce515261d0c42284e1045e077c106825304b2238c47488eb15862bc4010880d045601b45f989f302961a9c0ce83b11959052e288844b16e501b62bb8573146e24b403a814b133e07242c6861d0d4e184411d806c84b3151c14e88270ce20b92129c1df06ba05441c381311bc908ae3a18c6d0c0907260aa815100ea035c5d384cd0dfe166428786a70c221be20d9c279029308bc5a68cbf0e52132c0af89ef0712266a06ac22f08862a3a036c6c91a4a19bc1aa404f845e29f2022c7891239006e0088141008a013c0a4806d04b60b8c1e1801b1526243c2f1401b845e050400882e307862a7405f830d075a32b43a6866d0c361814353896f05222a041eb801b13f501b6008804f02920e24422806d01aa278a036c845029201140d989fb00da2a020d9c78d162e384a0a4c04500220522027c0450022013c0a4cda107f5013e0228011009e05241158a28834f37bc21b811d115a09641b484b509622bc43e94149808a013c0a4878d16261dc44cd4149808a269c0228dbe809f00440a0825b05c6042c1e189a700ea055c2088002808b004402780451436004408789c90e860524510866916a2238c47488eb15862bc4596880d034e074c6ab86211439069e008810f1392211448c898f03161a9c2da861518da2cac6f78239034306840884149802205244c782ef1a5d0526008810f13923554008810f1392211406ac06d1439011602280d5009d04e62d88e09072503563c4873f0c2607ac3a18b170e722c4c47386a701aa115c2d883930a7615cc1d48c6c81ab07ac1ef8155027e06d40d985ab0726105429d84af05fa303c57d86ce809f0044117814102710116008822f0282011402780d50273052451240f98712096a06ac923034e04e2027c3fb008b1d741178d17008a0354656829b04a600446c580f9009e27b413b8921045e1d0c53681c916a2238c47488eb15862bc4596880d03161a9c30a85b518da37bc554857702210a6e3ae822f1a2e01140088d8b01aa32b407c89990c0a0a6c6bd8b5114d90a6e4748b2d03a6) (ReplayFast.packedGroup 6 0x184c0e18a270246002c30b861915222a6c033843b08c6026421d82770126026c03b80150485026e21d8033002a0b4a049c09908761e1404981e3032e0dd400ac2d904ee00547508499078e07ea033c1c30016185c54886130c322a6c09180670133324c0f8809181e229fa033c43b0f0a12f448f827705b200541ba82d3093209141f581fa802b135c13b8c6912c60f1c04d86e301ee2a9a005c0110386289c3098277002a019c4b180910016130c54d861b15220ac41568c68812318e42ab8a910c362a6c023c78f08ed002e0e1806712c600540918011144e09dc048800b08821e3c1be813907260fd40da8aef18d1002e04880670386184c13b8a9b0c362a4421d85b309420ac4156804708c6002c019889f00ee16fc04988f28123070c033806f8392258a033c015024600440e18a270c2609dc0f5806713f2024403784c304fa0c5c1a98a91088204e42ae891f0242026410485fe80df070c033806e8123070c033801502c201be54d861b15220adc71a4067802a00440e18a2703d6184c3148063176217dc04884c500e204e4231816108762a6c30d8a90802b070c03781c30c2606c4033801481ef092429582030e35019e0338a7e81530eac65640678896025c054860b0b02153c0268346802b06c409181c30c2609dc0e984d703ba112c04b80a90c1611f42c0854f013a131c230806701ee00542f6827081ef112c09d80f7113d07760e18a7e83a7070c037c06f14fd07461e0832a8363070c09186131536186c548843b057606162258a7e8247048c0ee41219272290c3c7837d098604840c2881d02720e4c1958a9f0a76155c2ae81b1036e1d0c5cf891f05fa0a5c2a58677043a1b943b28d2111c623bc656884d10520f8411841238e0e1c2c38687090022070c513861304ee185c30c8a91153610ec3ff8bc10cba0dd43438ea1041e2a7c0e882b7154e13f437182d9049214b406b8123040232b471983ed0755074613b8963056209a439781c9872227e20e1c277045e000457984cb11ce0b34308408185960b1c0408814836714fc1de4197898e0d020c3c4c306fa1e3c225826b08c216c403b87571cd5042665187da80c7042403181570bee00d45dd417f8aba22ba0b0c22f02b71e3c37840f58af629fa01cc22f00721e2c2ac84c301c229fa075c54f0dcd039615e82fa81c315ec2d340a1845e29fa04ac533098615c403a86ed0b2a0a7a02dc34b0e5e1e6a01cc22f00721bc202cc349054e094438240398f1608bc6a480e1045e352401c86130f16269402d8059030a0c0202cc0390c261e2c117838101ea016448f405b8f1608bc30b8a9109860f341f8852514fd00e61e48039065501663c580ea80731e2c01c867f045e028402c80e1134901661178161152203943c5867f0ea20f0c16c840f045e29cc079816104c608641d98cad17be20e45d0883b159a174c419884d067e1dd429d8a910b8224e4521864507fa13b437f84cf09a229fc02c8095093e016c1f183e50a361ef204ac2190ea219fc117809f061601ec0c482c50376070c15180d10cb638cc35b85930cf5016e0ad884d05b20cfc10c8277045e24e4521849f07c20f8c1d089f90d2602540cb87aa80b301f43df81870312016c02c815b03a2145c430880682c319fc3a883c305b2103c1178a7301e6211449c8a430c8a087c1d98cad0e9a0cfc5ef8833107620e44268acd157206cc37f85b50b720e0c15183a3074e0f8c1f2816102ba0724276855102fe1e643de80590f7d0726214842f06b506ce22d84e30ba90286050828e81d7130c273877881c30ccc25240a18f1600e433f875107860b6405080d1067e103c1178a7301e624e452186450eea098c29d81b31522088c1af8833107620e45668ab9098603ac2a084eb01c210a43398a7f0fb61c9415387dd081609444d241b3867e03cc2e081c903660d7a0e4c22f03a5028601c867f0ea2103c1178a7305b203cc0508a9104c617040e48bdf03a7083c10c8647134907263a8878b0cfe1dd429d81b390762b3427780e5884e18cc3c240a1807219fc3a8840f0c8a1e2c13185cb05b20cfc1178a7301e624e4521822306be20cc41d8839159a2ae426183170a8213ac29d840b085210bc07089a50f5a1eac33982a70fba29fc128872480731e2c1178d49123e158c18b822f0f16158c2ce8a9107860b641d98cad067e098c11183c9065611fc49c8a4301a203941af8833107620e44268acd1572068c0d98a73014203ac11683e113f20e5c01c40a18ac6098c117878b0b3a2a44111833f06be20e455c81a3106611fc49c8a43014212fc22d85b506f906ce2bc840e834716dc33285d083170e8c1d282a510c9057e42287211389055672089fa829708bc3784149934a046611781c0821f1e34589899a804f006c4d2822f038202fc013899907860f041d689a7065632b43a3899b08ca32fc26a842b0d5e267a07ec001128503c626a8a0e802f10ec31c801681d30d2c3978044815b0fc4409406d8e8e213c47483a3074a1d94152816102b60c7a013c9a5004e00444c784651335009e00d89a5045e009c4d380bf038219c42a3876711c60f041d6832b195a1d1c01289430a2a36e4266899b0e4e32fc3028c1f133d009e1e1801b8022263a001ca9b000308bc008801b0002000c0e08a25004a096c0138a9d0e8601b46c68547015a)))) (q (q (q (ReplayFast.packedGroup 6 0x45426f80c90796161452081ab08290106094802f0db21db4346854f0a9603ac0d982630f22010434c808707ba237426b809d14821052094c22f005e1a3407581e909ce0614106402f8a9603ac3c8822f005e247c03bc7530ee900be3c884e7036603ac2a58093040204a4377840d0a9e02741e1822f17aa061453f802f00ee1182097c397018501de03b8455025e046c0a8402f88721274017845c82531dd43888753058503ae27387910ee604a419380ea825305d413183b3045e082415c81291cb908260ba855b0aca08bc00c86f30a9617144fc822f041208461c489a482eb06cc2738039014214fc2258bff091a05d2106c4591aa61182104c3c305b1081e1f0884d15e20b7c046801f033a0aac3d388c484070cf41af42018a662baa0fcc4e7071907a63c8881883c3139c39641df8aae2dda039c45f08b201cc25341a18d4e238c4758ac315e220345548c6d03422caa0eec4d50eb20dba03cc0790a1d073e1a68922820301ac0808156837f073c0e9898f037e0e5c4e441d3800207320e7c001129906fe1b681bf18ed059e1f08166837f0b8c05f81bf018a0e445108c3913c505d60ba8568839305d42b641c382ea0f4a08dc1750235021e0ba808682e705d40b9410182020caa0c9c193065506e60ef832a836f0ec419541b387920caa004c223001102662a4809880df110403741b18c360e520d4c6350351069628a848a832f0bcc1bb4181847a0602099c3330265056629984a8829f20c43424139845e1a3a09ac22f1d4104a633f838282471cbc0e74107845e3522015c02b020d007605f801c82430cc42d44107860a289a07bc3c707ed03a649c822f1269030e4b1822f12c102e6521822f147d026e1178c708133039c0e38188810301d46b380538d12075c1cd404d8c7210ec2618633089e1e14007814f0e2a05fa022c34500be124424f403b94fe02f4225853f0a423aec03a86231a8202e408386a91a21008e10e85b9054e0d2464387dd04fe0b1a00ec011077e289a00ace331349002e00e80151522185c0c28011003a289c00a8a910c362a6c0118963008a0b641d68cad0c2e002c309804d13f20d2c2fb84c703ce01c419b88dd00761172026c04d0656002c00e8a73002a00445138a91008a02042a982d91272290c1f083bf043a19dc5eb88e311de2134414805f050e0b2a022c01d0046258c00a8a910c2e00445138e33108a29fc42d80450e320d9a026c01d0046258c00a8a910c2e004451381df009a0d5c4fc404d8022007451383c107120b62011c01d00220134029802280df1e3c392405385b20eb45134023809a0b6400a801d1522186c0058a730022289c49c8cad00a601bc04081d10a2a1d345e78023194a071c07388e311de1c0c37a85cd08522c044268af116fe23942bb82be81032e0c16c406f8a92151c033c32b07922a7a029c015003a2a4430d8a9b0c2e002c0088a270f1e0c02026c01d028231c200ec015045e09dc3088604802b014c00e8067002a09dc2de8a7e803b014c033801505e6172c309827700de29fc50c844b0c16180417b8e61003a247c26d8599025e013412e809c80df014c037806780a6184c00a8a7f10b60bcc225860b0ade019c44f8bb109ba144c38d852f0cae39b40d9406785e6182c225843f0576181c2f486d71cb5014e30280158c3200541178444802b004430c84670e3e002c3098a4314e62a6c00a83c3153e1d0c0298067010219741ba8ea1053a1464471883f109a2bc453f84db07820eb404c856b195a258c07489f9050206946be853117d1026628a8743053a23b445488e9004223bc5bf88e30a8e0f041d6832b195a071c0738db90916062424186ff0146192c3f340818c322a6c0088467002a0f0c54f86130016014c0338a730a8e1d0c1758081075a10243b18cad14fe238c0e78af113f20f541c885730eb6258a040c0150c260bac30c8a9b0022119c1e18a9f0016014c0338a730126020404c83f1064e075c6b7806e8133151c3a186e70d420eb42038763195a29fc47181cf15e206744fc408185d607441a881f907862a7c3a1871f04ee344c53f88e3109a2bc404083f1064e04d413983ad080a32b46b689f907aa0f841a2857303720e92040c6e70d422dd43bf406783a2019c261878f078609dc0ba808105d60f3467885e705da0d441f883270ed22acc18b85ad12c606d40db8385039102062618ea114fe15ec1c9406789861e3c0f581db0caa258c1f883cd0dda19f409482f705ba0722029c6191536004423380670f1e130c28f89f900a614941f883cd1d4215ec1c981eb1479019e28f861915360044233801507862a7c309870905ea1d0c0058a731272290c38f89f90502019c32e8ea1053a146447188ef107e2bc441483ad195a0d141f08d7d07222f0c1cf8285050e030c51a808080cf0f0c54f82eb08d61d0c1dd88e3107e21340334093898e3aaa033c70b0e1a0d141f08d7d07220e9408f896302b22dba00ac01505b229fc3978e32802b0b640058619153629cc00884670c26019c6358093002a32b453f82d51c6500562a3871f104e23bc53f883d1c6601142c9801503be0dd41958219075d024e3c784c303d60c5c1c98527173e0fc429281b7036a09a4230845900d638cc333837e80cf0b6438f8277153e1a1c53f8e33002a01140fd40158e2e30b45d8400b8022) (ReplayFast.packedGroup 6 0x20f459688a900ea16246ec85d70936093c06b8427082602c40a98463088e06ec08f84af0bf6198c1b840eb8cee03cc5b28acf1bb1016616c80590137061408c4059820a056c16c803501d202e40088467153600bc1d98cad01d6026c1c480c7015e185c3a685b514e6088c422810917be035c07780df022e19e402c85d5115a116c26686e314fe2ec457f4059884e1e8c27e84cd00b1045e06f80ef067e1d340578223189e22b445a884d014a20a40a387ab146a0a9424f83e50d25042605786170b6a088c419883908b62ae426685d50dc6109c5d884fd09f2021472e876f0b92147c38d40eb82b60414539803103de00442338a9b02920ccc017864101d601d426a849b04d2104a082c15b006a0b6400884e1020a0464090812e820b0b6401a80e9017200442338a9b007200bc082828f015e185c2da80f304462f7c08b8833107210a421780a508b6329c55c84d1021104160578a9b05b200d4008846701e6088c0a481d50062080c4198a7f107e04146f380c2820b190419983b300ea16240408cad0936093c01e82da806b0b640b98185006a0b640ba810502e5055e0f2878f02c9041613b81fb015e2d9c1c480c711d22cb440b801108ce04065398105037204040ab818b80e2210201ac2d902e600d40c2c3970002030a01ac2d902ea05cc0c2801108ce0e2406381790022119c01a8a9a830b00442338a9b05b205cc0ba8389018e05e43a180af04ee106c29d83b503f505e63a180af072e151c4b1841b03720d5a0bac01108ce06cc0ad416582ca20720b9c01108ce05cc0f281c10232052401881ef182607bc0c983b482e70b640b9815b0232075419e801108ce052401880af044621145b381ef11de06e441e8dd902ea0534539417581ae1d0c05786770a8e13942da805082e700440d9846682c329fc13d875882b72a7c1178a9c80ab071c2a680e70a2a366c3d48a0909de13342578a7f0ae6109c225860d00aa1172090c22f08e20482028c0750a42304c6a0868900a1056601881ee829b04146094055823e01520a3c2c902fa0e9a0a1c8010415031e4fc822f13ed01b633b83450e8e039c2a9806d0eca008447188ef11da21340638b7f07460e940de82a705560a942ef818b0f7205e421487a709de08940a187b2827f157425f40b7816e11c406140b7843e186c33480b6825b01d46818848822b130c08a84a481a303444b241298022036e0df8a26815f02bc1838a90815f2a4405789d701b6267a08ac0190b4d042e26184e703c200643c940db872e036a083c64f0c9a182a075c6410dc601d424d40e58eaa1b9a06dc00112b903263a98c9a815f02bc548405580aa051a057c0af144203240578a2103a2036c549822f151e02fc183899f061a2fb421588eb101a181430c8ae881b702bc510878d162629e2064c46514f102be1fe832e813b07ac3c78392812b14d40b9408780022a7a03bc4dd047e108a02ec4e9059d01460d78698807f0f8402e842d031500de40981c3040a132401b403580de29fa019c34b0cb100ae261878f007207ac0e8839300a2149c2c383f1181a2e7c26a810b0806214200cc0190066125c326802b045e247c295822f0c9a247c36986d90072027414c82f70542078c378873108a611341df848f029a32ac01a841e8057006436c86d50da601dc019822f03de00ac40982f90b1201d413a8094803301dc019822f003202b4015c9f91546289a00cc22f02b600e424b8033007e0274015874b0072125c019803f013a00ac043832d064a1b6c24781a90f3a10942f4841f0032149c170409d847a123c11a402b80ee00cc11780ad005500fe019867d00ee08bc32080ad0056027401f40ad8c82130c3c78b1a807f01d4609803f0fdd00ae0158962813b07642d185a10565021e019808702c214cc26186ec810f00cc199814a80ef00cc13b822f006101460f583930a4e06d42008c0c80831e3c0f5863109920e4c29381eb0f1e18c41fa84c907261ddc2c34033845e1bc411789a500722a7c01984970a7607ac020836507120b641d6801d195a1d1c0e880510a4e04d46068401152212ec0da841b00de04fa028c1eb02c2130c1c9404183d6058411789f9008218c42648393007208bc54f80410e860fb41fa81eb0a76149c09c81350b0e164c5488aff0836064c28381c2808305840f58039045e2a7c29d8813015a0a5c19b86e1025a0e4c29381351ab61d0c548841b108100ce01c822f006611ec295852900a231a40b089a507320e4451389f906960efc05082e90e5e0d3c38d82f30bb6010416e8c1d04e60fc417b84d9082901461178962808318c41f984050992078c3764033845e125c01c891f006630344b1822f18d22694117839903a2289a019c64f090a1934328867d045e07ec29d80390d862a7c54882d9134a030c1cc8391144e27e41d6834b195a1d1c20d82330b8a13cc41884f106c600cc26184e708c500be3c884e701d600bc7338041045e041c0284041805e0f0c13183b309ce1e4423d804107e207e4376809d00ee139c0438265098211440ac4087845e38da03bc26f0b8a0fcc07240418ea603ac117807717de010203bc07709b6028203bc0a10b021832020c1b5035900be3c880eb0a9600bc25e86d700ee08bc48f402f82521e4401c81b3078603ac2a5802f0d1a1db436c804107ba02bc06d84d7087a)) (q (ReplayFast.packedGroup 6 0x9430d8a9f1272290c00880db00560a3a023cab1062100ae0798845067e2f7c4198839109a2bc4653880d033e272c3e14013953e004406d83c3002600c40ea89a5153e004406d8003015e0b6401587810766157c6568047071603440f5842110921e54096404790aa07bc06b885280570b6401881d51272290c01580470282064453f4047934a290c49c81d505b200ac4b18037884229fa015c003034e02ba009ca9f0022036c1e18a73006207544d28a9f004a004406d8003015e0b64111833d01e60d7c4198839107e2ae46f78521002607bc0f580750766304c42483df195a046c08f8b411a39004e4d28003015e0b6401281d5067a088c53980f306be20e455c8def0a4229fc0538012804b004406d8003015e00ac3a18025006e1e2423a8047018a0d82023c02705b2088c6668922806f004406d8003005602bc521893900de00dc00880db0062011c0a081d103dd00de00880db14e6074449c8a430022036c01281e5000600ac3a180af0cda0b6411187f311de23a4475883d10522cb44068037061a186c1108c87194612240d8802917460b1c1ed86ab0146020c157881b0fa100de16c89a503aa056419e880f1825009602c8003015e0ee402c8037004a026e0e68026806f000c0e980a7006d0166001802b015e004406d8a4312720164037c029036e32b202cc0590022036c02381d1014e000a02cc01101b6074402c4067833a32b2003c72111d620344748b2d11c62bc456180030e8602bc33686a70b6a18546cc8c6d15521b2c364823b000d016605780030cda00ac3a18a73053a23a4596801101b60b646f78a7f001605e4719400b889626940ac8521001500ae00880db005601640d9806703a20b62033c01101b611d400880db0f122c5c0aa40598022019c06d403f8c16041c35e847c8057004406d81d100560b644228003015e181408e86a70b6a185461e803f1bdd00ae05782d90056000c00880db00b209dc06281fb09c2040471940598022036c00180a7008f26944b181b9029900ae00880db03a2000c05382d9000602bc0158059008e01bc4b181cf12c901be001802b015e0164023806f006d01ee000806b031501be00880db0372000416c83571c65016630d803781fa2692015c2d9006e011c01582d9006e011c011c5210026008a023c0af05b2088c42280030cda047435385b51b2a010e61e803f896a12c4456830315862bc45bc804b064208ec224886910da06343db87490aee31b201bc2d9000602bc30986150026008c015c96312ca239c0f64023800229fa009c44b0a7e002c4b181ed12c9002e00880db010201d46e940038016000c237400b8006052c3c7822f005629cc005837d008e042c09f85570205002e02c8003029608bc0158a7302ae004c011802709861e3c00581410e8602bc33b875d0836205c29d85430aaa22b440e85a71586076c32a83f1006e161c17481df0dd607c462286a105f22b1c06780c6806f130c2d380b909aa34042bd804307f20fa432286b7031a1bac4348651089200cc52480c68057000c261814b0f1e08bc02c8743015e19dc009802b0aa629fc3b2806f0a4a238c38f841b07e22bc40a481d5022a02b42b983ad0d420cd4656402b8162052a005c00302961e3c117801312c607ac0058a73027e00ac1da400b802600dc0e88059004e002c057821d075a32b407480b90e8619dc2a98bd708362ee447188ef11d221344148b2d146a328c2ec8427007e031c2738373078900de0018035876a0064099402380061e3c01c84c3015a04cc00c82e90c9a20742d383f903b634042c3401f868a0f8404680350339000e05780031536070401b801f0e86153406a401f87fe000e00180c301d202e400884670026016401b801f08d602bc5b388ef105219dc10e8a3511d22cb45bf88e315e221342a681c7004611e406c82ff01c61e9c17887b8803f02bc02c803716ce23bc5bf88e315e2213400180c30a9a071c11780e901720044233801303aa1c8403d83ad195a0f8406c89b300be007c0c480e301361ebc2da80c107a101ee39080af00b200dc5b388ed115223a401088ef16fe238c57888eb0a9a000c06181c70e8619dc07480b90a2a039c6cd8099034a14f406e81990bde05bc37f807d00f612e43f3887f10f61eac3da82150552095a058c1d10025026e39080e9017232b41a2820680b3004423380130786056a001c0030022119c00980af045e00dc02c815b0e86153404d81d5018e106c1a585f703ce0d5a04dc03700b2056c057854d0e861d8c4748b2d11de20a4471884d0cee0044233801301d202e404d821d001628d42ec8bb9034611ac01fc03f015d026e009801108ce0524199822f14fe190403a874b1622092c75d8e9e80b3004423383c3002500de009801103a2119a01ac6490459004e16c809b05b200d402c80130022119c01b8389018e02c453983970213258c082c62914fd02c61cb89630e8602bc07583570676121a01bca9b0e8602bc0088467083614ec2a68397076a258a009c03103de004c16c803500b2075419e801108ce2a6c0a483330eba00dc0088467015e344c477883d00a3376406b8050802700d402c81d502922a6c008846702b20ccc3ae8013006f1e3c01b4013815e16d416c8743067a03ac53983330cee088c4228d130a9a004c47188ef11d223b4309883f1586) (ReplayFast.packedGroup 6 0x2d243a18669115a238c3af85cf0a7618540ee8a30806b00d44ab40439286148c0bd403b9272000447f402593f200044a4401383ce2eca005c0250026000c00580bf04b60e5c00880db0006098c01d4041810e259201dc00b004a00044b2400b800600940058a9e804b000c0208043025200944b1804100060e5c01d4025808200440128a26808313840038004804b000c00e82d9011200142a387430ec629fc477883d071227e416a8131195a2f7c06b80f303720542002c025000a29cc00880db008211d44cc4041800a0094539804112ae000c05f839704b501060028025006b000453940258022036c00180350f12010402380d102da098c0124047806a004406d8475006a015c001801101b605b42a98789162e011a02bc003006a010e05f825b0022036c11780af072e02dc0b64041800200d601a801101b6000c021803512c6004406d800304ee0efc63440358022036c0018dfd0006007416c89391486004406d804103aa269402880f300aa32b402b80350381015e1f0833d108a02bc3348b51073e238c477884d15e220f404682df07ce002202ac00300220a4c06d4051800600440b680da8083000c00e82d90022036c0f58141015e38cc028816d016e0a5c02040518006007416c801101b638cc14980890e861d74057878f004620dc66680d700f62142023c003045e1d0c057898b023205ac482875f124616d430881a0804b07f439f4005800a04a200dc14f022603ea002c00302da006c00081eb000a000c6fe804700462a6c14b80410036000400281eb000637f402383bf004a0b62023c74300060efc16c8845000224e45218089015e349c3348b510632238c47487010b7238cc4268af1008e0a4c03180ef01be32b442087ab1396067c04f8692804b0e24063401b8006006c00e82d880471e24423401b800a09dc1c481fb072e01544a44005800a006c0028023004900265ef815d0011009600280031286269402b83bf04b60e2c4c5400580a2019400086f100ea000400180af03d6304c6fe8085004a001412780ec80cb04a400184750085015e01880558e52212a028c05102910106409863100822162028c1190de207043c78003065a0464099811501ea04e2025c1230a260f5c650404597fe01e42844007800e01140a480271c8901160228119000e000c05f80a71b21011600880db0006001c021c03103ea00ee1df82d88027004406d8013005a00ac6df402d953e00ae001800b8022098c06d400780460004005801114e6001c06d80030652148403282cf14fd001e0ea8939000e02bc2da8743000619a430a81a10539001e03a8003003a0b640ea833d0a8e036c19480af03821624320874b03fe303c03283cf113e23bc1ef883d000e06e2012c2610009008e00089a48017000c00e82d9001629cc53a87711331002e0088003003a0b6406d81410026002c0114013934a043c4d3400b8022000c00e82d9002603cc00880db0016000c194820f1ad237f2005c01101b6000c00580250c8637f2014cbdf0f920672012c01101b6000c194801d05b202bc5ec824f1b1e22fc41e8bdf0499004e06d800302d9002e131815a800f03cc1af4003800e000c00986048007002c0018605000d000e01580028017001c00880db0002002c3c4847501a22c5c0138de68017004406d80070c0a002c01386431a6a2ce4540400b80061c7c05786150b6a1a9c00582d880271d0c00180af0fe623ac40688e9165a238c5788ac3000e004406d866d0d4e16d430a871f102e33342558c6d009637bc66583211bf6173c18982c105b212044028027094611d2005cdef00860472003c025015e000c3368a431272004c3a187f311de23a44758829165a203400584e1000e0874186861b0052321c0d88e17058e328c2ec83db0d5601f41f74007801613840098743000602bc3f988e315e2004406d89a503aa1c84003803b0a4200b41d68cad07c2011453f403b8e86000c05787f311d22cb433686a70b6a185466684ab1996173c11283130861001e0ea800b00261d0c00180af0fe624e4521801101b619b4003802d075a32b45528573012e29fa016c013134a07540188743000602bc3f988ef107a004406d82d903de0cf4028400b80261d0c00180af004a1fcc475880d11d22cb4477882911c624e4521866d14e6002c10e830d0c3600a46608a350442321c0d882c707b6068c35582af103e20843d5886b011e11a40b1819b096d002e012801314e61d0c05789391486004406d89a503aa002c01d82d900aa01644b1802d08d501163a18bdb0efe15cc350830e805b039c2a98743000602bc3f988ef16fe238c42688e907c20114036805f044a10bc02b802c80b314840f5807500d20f7c44f8eb90c5901563908743000602bc3f988e315e216d466684ab165604f410a822506260a2a01dc33d01d5002e0ea89a514e6004c3a18003015e00943f988ed115223a401088ef0f8e24e4521866d000e29fc2908055001600ec4b140138022036c54f83c3002500ae06280ae8027004c01582d904ee07ec001830d015e30f41c4810513f100ae16c8013153e004406d8a7300560a3c0128a43127203cc05780030cda08741868047104a0b2c03e82c7146a124c427833f17be0a94155849f106620ec1f28acd0f7a1edc2a0889b072e145a015c00300260c34057821d0cda))) (q (q (ReplayFast.packedGroup 6 0xdc1d68cad0066009c01c801d002629cc5218939028200141a282550e461d1c2a68c0f07c2238c477883f109a2bc40528ca7105235f423c83a505be057409287e90fd61fb43d387bb031e086c51a4037800a00e400f801314e6153416c80f3006e26941c489f900820b54397813103ce32b45d98717176201340358153007a010c02a865d0c2601446048a9b0506343a01bc039003e004c53982d901e609dc016808103aa083c19e835f15620eda009c005011602ec26a89a505b21b8c71980410e5e04c45d88012806701d4029809e804300dc053804f0e121c3c38b869506c5007e53f8a9f0072002400f803312c60efc1b281d514e6003600280e70a2a153472f8d13108623bc47488a516fe00840ca809909de120c03e80a3001900ce01a84d500c202fc18480ff000600cc29581c908da125c044806e803f017c0048039075a24e4521896313f229cc65680e70a2a327c652884311c623bc45288f5109a2dfc1df81a50132120403e801e80bf002426a80bf061203fc001804f12c627e41c889a4809f00dc04a403980720004027405d8f121cfa027c03900b205b401c8057000a013c72f82e680b3015c540404b839a015c4cd403983a200e40dc82d90096010453f404b9c6606e4024c9a500ea00b453f83df015a0202020c72f02622fcc0388593015500fe01681c480730744004402f85b20e5c01840118e12002a004c00903ed002e3878717008202ca004c27702b100163028011000a0f0c37840058de20044005807b000a1b0c53f803f0bda0192002c011015e002c03d8005006209dc54d80c30141001654f86f10022002c0e880af001229cc68988e311d229fc0028af10042141c225826d12c6227c61b86f50095004601786f1001629fc0088356805f0b640058c71006100460988624801b12e41ce8048801700bc378800d0786002c0d98039011e07ac033400b805e003401c807f010a29fc29f800b017a112c03b80110e35003602c800d0d86023a006c6f100b200bc0068a9a80b30174378802f00be01644b1405f9272290c4fc805d0de20eb465683e10a42021401b8055077e07440048a73153e154c3a180870cba1d94471884d00be23bc5bf842701ce32940a2818880bb017471b400d801a29fa033c009010a023403a8c1307be046a006c07b00f20034061402f8de2019c1e180670de200bc53f803f010607ba047c00b14fd019e378808f153e29fc0048a730a8e27e460788e315e2021403d860b075a1a84033408f9c6e00245398a9f0a8e0214290805d075a00dc04381d100aa32b4047865d084e1d1c4b187650a2a039c47480211c3501760f7805d14fd002e01f800a811f02140478091006e098402a80af083d021e01b808681070174005403f810a01ec01f40118a1e034c09d400b8a7e021403d844b0c56020a004c0090002004408280098c0a00241b2800b18e20752012c00715350046004800b1c6600444d2400b8c0a04a400582d910b6021453f802500f60302001c425000501de03b800280bb017400140c582fe000a061c187000503066498002817f03c400140bb856e000a00bc017000502e63418002816f04d400140b582e2000a058c379000502be0cb8002815b3a7400140a7816a000a04fc181000501fe03f8002812f18e400140959012000a048c79d0005023e58e8002811b08fc001408b821a000a044c3150005021e0458002810b0bcc00140838b8e000a03dc503000501e6301800280df292c001406d8562000a034c2cd00050196175800280c702ec00140619c9e000a002c0051431015e65f800280ab17a400140518c66000a026c43f000501260028432808f179400140438bd6000a020c5c1000500ee3438002806f08f400140358876000a016c63b000500ae31b8002804b000c0e8834b03e232dc1d682471162060c09b849507ea0252005c00305b2002c15b8962802303dc001400b8282002627081610122000a003c04d000500162e58003800604a41318005148600044a78003017e096c05c8025008d0016001800b001229cc05f825b000a001c1cb8034801300ac094802d000200ec057800300120efc16c8011043e00dc05780c31a4e0102016c02d001200ec0018129077e0b64008839712c600140288d1311de20f4057821f0a9a1d0c0f9842714fe02bc0018129077e0b64008821f09aa0b5427e8cad01ae2f7a01dc6050012042401bc009000604a41df82d9004b0e5c008c00302520efc16c88450022014400280af0062046439480250d4e185401580370e86153468984ab01da19a447188eb11da012416b812715e220344548199022100de5d489a6804b1814018400980160014001800914e6001c4f680bf01f100260028057004a00dc02b82d900120e24094800304c602bc08c8615000a16d4008805100060e2c020803b0e86344c33481a08013015c16c83890252000c131805705b2014454f80af000a344c477883d0716238c578884d11da0cf42a6815f0e8600dc2da88d512720044005800300aa32b41f082df011a067459583a513661ab40ae87e10fc600243e6882f0fae1ec4077817702fa018418e84b30fa900de02b8005006e009601280a7018d00de02b82d907120e2c0218963006e2692021c0010085015e001801c808f000c05f825b13ca0cf40578845001628b420e8417148e) (ReplayFast.packedGroup 4 0x14400087910076024c318804102621a64206837b05ee1b9a005c473000a0144000803b0f2201d419980e50b11001e00383c30001001e53f800103de1cbc017838e800700040018a7f006a01fc26a8061017e1cbc2ad8565008a002c007871b00c600f46a740039c6e00d4000802d000629fc05c802d006a01842ad8565001e01ca001c07f0f2200ec14a804701920042000c001000600ac02e4003953e000c00980bb003a003400340138002000c004c2d914fe07ac3bb8e330091001e00280011536008c004800704d100260008039076a130c028848d013a149c60640038012000c1df800d800a397c0ea83ad02ce32b2001c0030012000415a802314fe001e02884c30a4a0fc4377801901c202da001c005003e000c1348001001200840368613000e025c01a80170a76157454d86a7001a19c40094017800a000400f80090036005c72f8024803f002401089a4800700140008097006a135403080bf018a14ec004830901fe000c0278027004a1a9c30c80b1001a004e144830d19a5003605a891e8003004c000800d00b2004a006c013005600e4019825b0482015c0b4801f14d22564006809a8067004c01980571c8500ce0258012803f01a401a802b045e01cc5d4848d1789004e53f8a9f003e00dc00989f90082079c02d4013803e)) (q (ReplayFast.packedGroup 2 0x79c6568bb301e62d6438c8bdf049e0d640e58832801b002c003800d14fd002e16c801505b229fc002800700ea00b413b800b0d4e27e40088a73000201fc0408049041e02b40dc869903ae04ac0798323007e054c014814309a6032c06680a88017001c005801480230014003808b0421003e1318000801b) (ReplayFast.packedGroup 1 0x4a4001800100562ce2001c0010786001c0048001078600140058031001a2a6c30c82d9000e000c539800f043229fc002804105aa04c439781b90d32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h94 h100 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z4055,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u28 Z1612 28),Z2638⟩,⟨⟨Z267,Z3694,Z267,Z267⟩,⟨(R u28 Z979 28),(R Z4145 u43 43),(R u28 Z979 28),(R u28 Z979 28)⟩,(R u37 Z1906 37),Z2783⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,Z1184,(R (R Z2169 u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z673 u30 30),Z3976,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1391 u92 92),Z2421,(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z880,Z4073,Z880,Z880⟩,(R u101 (R u65 Z1698 65) 101),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z337 7),Z3757,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨Z496,Z3921,Z496,Z496⟩,Z1209,(R u37 Z2291 37),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u7 Z725 7),Z3994,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1461,Z2476,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z4096,Z907,Z907⟩,Z1755,(R u100 Z2692 100)⟩,⟨⟨(R u1 Z396 1),Z3801,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1077,Z2052,(R Z2858 u127 127)⟩,⟨⟨Z546,Z3939,Z546,Z546⟩,(R u57 Z1244 57),Z2336,Z3105⟩,⟨⟨Z768,(R Z4014 u60 60),Z768,Z768⟩,(R u94 Z1538 94),(R u121 Z2519 121),Z3335⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3620,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z947,(R Z4126 u60 60),Z947,Z947⟩,(R (R u100 Z1869 100) u108 108),Z2755⟩,⟨⟨Z447,Z3868,Z447,Z447⟩,(R u7 Z1146 7),Z2117,Z2901⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,(R u94 Z1331 94),Z2368,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z797,Z4034,Z797,Z797⟩,(R u63 Z1566 63),Z2580,Z3393⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3477,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z851 65),Z4059,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u94 Z1636 94),Z2642⟩,⟨⟨(R u7 Z304 7),Z3703,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z993,(R Z4150 u60 60),Z993,Z993⟩,(R u37 Z1912 37),Z2791⟩,⟨⟨Z481,Z3901,Z481,Z481⟩,Z1193,(R Z2217 u108 108),(R u121 Z2936 121)⟩,⟨⟨(R Z678 u30 30),Z3981,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u28 Z1396 28),Z2435,Z3301⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z891,Z4077,Z891,Z891⟩,Z1729,Z2680⟩,⟨⟨(R u7 Z341 7),Z3762,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1030,(R u101 (R u71 Z1997 71) 101),Z2813⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,Z1219,(R u101 Z2307 101),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z739 71),Z3999,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1475 94),(R Z2483 u108 108),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3585,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z4100,Z911,Z911⟩,(R (R Z1787 u36 36) u43 43),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z415 65),Z3825,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1101 u30 30),Z2057,(R Z2880 u64 64)⟩,⟨⟨Z573,Z3943,Z573,Z573⟩,(R u57 Z1253 57),Z2342,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z772,Z4019,Z772,Z772⟩,(R u94 Z1542 94),(R u121 Z2532 121),Z3341⟩⟩,⟨⟨⟨Z181,Z3644,Z181,Z181⟩,⟨Z954,(R Z4132 u43 43),Z954,Z954⟩,(R u37 (R Z1888 u5 5) 37),Z2764⟩,⟨⟨Z454,Z3876,Z454,Z454⟩,(R u71 Z1161 71),(R Z2140 u58 58),Z2908⟩,⟨⟨(R Z625 u5 5),Z3961,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u28 Z1346 28),Z2377,Z3186⟩,⟨⟨Z802,Z4039,Z802,Z802⟩,(R u63 Z1572 63),(R Z2591 u122 122),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z865,Z4063,Z865,Z865⟩,(R u94 Z1648 94),Z2646⟩,⟨⟨(R u71 Z320 71),Z3710,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1002,(R Z4155 u60 60),Z1002,Z1002⟩,(R u101 Z1936 101),Z2796⟩,⟨⟨Z485,Z3905,Z485,Z485⟩,Z1197,(R Z2221 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z696,Z3985,Z696,Z696⟩,(R u28 Z1402 28),Z2444,Z3305⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R Z4087 u43 43),Z897,Z897⟩,(R Z1734 u36 36),Z2684⟩,⟨⟨(R u71 Z365 71),Z3778,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1054,Z2025,(R u63 Z2824 63)⟩,⟨⟨Z529,Z3929,Z529,Z529⟩,Z1225,(R u101 Z2316 101),(R Z3050 u127 127)⟩,⟨⟨(R u71 Z746 71),Z4004,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1529 94),(R Z2487 u108 108),Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z4118,Z921,Z921⟩,(R u100 Z1851 100),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z424 65),Z3829,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1111 94),(R u57 Z2074 57),(R Z2885 u64 64)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z3947,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u121 Z1271 121),Z2347,(R u121 Z3136 121)⟩,⟨⟨Z783,Z4025,Z783,Z783⟩,(R u94 Z1550 94),(R Z2563 u58 58),Z3372⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3663,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z964,Z4136,Z964,Z964⟩,(R u101 Z1892 101),Z2768⟩,⟨⟨Z458,Z3880,Z458,Z458⟩,(R u71 Z1169 71),Z2148,(R u57 Z2919 57)⟩,⟨⟨(R Z647 u69 69),Z3965,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1367,Z2381,(R u94 Z3200 94)⟩,⟨⟨Z808,Z4043,Z808,Z808⟩,Z1582,Z2600,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4069,Z875,Z875⟩,(R u37 (R u1 Z1672 1) 37),Z2654⟩,⟨⟨(R u71 Z330 71),Z3727,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1018 u92 92),Z4160,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u101 Z1940 101),Z2801⟩,⟨⟨Z489,Z3909,Z489,Z489⟩,Z1202,Z2276,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z713 7),Z3990,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u28 Z1411 28),(R Z2461 u64 64),Z3309⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,Z4092,Z903,Z903⟩,(R u100 Z1751 100),Z2688⟩,⟨⟨(R u71 Z369 71),Z3786,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1070 u69 69),(R Z2034 u36 36),Z2839⟩,⟨⟨Z538,(R Z3933 u60 60),Z538,Z538⟩,Z1232,Z2325,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z754,Z4010,Z754,Z754⟩,(R u94 Z1533 94),(R u57 Z2497 57),Z3331⟩⟩,⟨⟨⟨Z153,Z3615,Z153,Z153⟩,⟨Z935,Z4122,Z935,Z935⟩,(R (R u100 Z1865 100) u108 108),(R u101 Z2742 101)⟩,⟨⟨Z441,Z3839,Z441,Z441⟩,(R u7 Z1137 7),(R u121 Z2100 121),Z2889⟩,⟨⟨Z599,(R Z3952 u43 43),Z599,Z599⟩,(R u121 Z1279 121),Z2358,(R u121 Z3150 121)⟩,⟨⟨Z791,Z4029,Z791,Z791⟩,(R u63 Z1557 63),(R Z2567 u58 58),Z3385⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z971,(R Z4141 u43 43),Z971,Z971⟩,(R u101 Z1899 101),Z2772⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,(R u71 Z1175 71),(R (R Z2164 u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z654,(R Z3972 u43 43),Z654,Z654⟩,Z1387,(R Z2404 u43 43),(R u63 Z3229 63)⟩,⟨⟨(R u1 Z825 1),(R Z4047 u60 60),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1591,Z2619,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4056,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1630 u30 30) u64 64),Z2639⟩,⟨⟨(R Z269 u5 5),Z3696,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u28 Z981 28),Z4147,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u37 Z1907 37),Z2784⟩,⟨⟨Z478,Z3898,Z478,Z478⟩,Z1186,Z2211,(R u57 Z2928 57)⟩,⟨⟨Z674,(R Z3977 u60 60),Z674,Z674⟩,(R Z1392 u92 92),(R Z2432 u127 127),(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z4074,Z882,Z882⟩,(R u101 (R u65 Z1703 65) 101),Z2677⟩,⟨⟨(R u7 Z338 7),Z3758,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨Z514,Z3922,Z514,Z514⟩,Z1213,(R u37 Z2294 37),(R u57 Z3014 57)⟩,⟨⟨Z728,Z3995,Z728,Z728⟩,(R Z1469 u30 30),Z2477,Z3317⟩⟩,⟨⟨⟨Z87,Z3577,Z87,Z87⟩,⟨Z908,(R Z4097 u60 60),Z908,Z908⟩,Z1758,(R u100 Z2693 100)⟩,⟨⟨(R u1 Z398 1),Z3806,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1095,(R u100 Z2054 100),Z2859⟩,⟨⟨Z564,Z3940,Z564,Z564⟩,(R u57 Z1245 57),Z2339,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z769,Z4015,Z769,Z769⟩,(R u94 Z1539 94),(R u121 Z2523 121),Z3336⟩⟩,⟨⟨⟨Z178,Z3632,Z178,Z178⟩,⟨Z948,(R Z4127 u60 60),Z948,Z948⟩,(R (R u100 Z1870 100) u108 108),Z2758⟩,⟨⟨Z451,Z3873,Z451,Z451⟩,(R u7 Z1149 7),Z2119,Z2905⟩,⟨⟨Z612,(R Z3957 u60 60),Z612,Z612⟩,(R (R Z1338 u92 92) u122 122),Z2369,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z798,Z4035,Z798,Z798⟩,(R u63 Z1568 63),Z2583,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3483,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4060,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1642,Z2643⟩,⟨⟨(R u7 Z305 7),Z3706,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z997,Z4151,Z997,Z997⟩,(R u101 Z1932 101),Z2792⟩,⟨⟨Z482,Z3902,Z482,Z482⟩,Z1194,(R Z2218 u108 108),(R u121 Z2937 121)⟩,⟨⟨(R u94 Z684 94),Z3982,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u28 Z1397 28),Z2437,Z3302⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z892,Z4084,Z892,Z892⟩,Z1730,(R u100 Z2681 100)⟩,⟨⟨(R u7 Z343 7),Z3763,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),(R u63 Z2815 63)⟩,⟨⟨Z523,Z3926,Z523,Z523⟩,Z1220,(R u101 Z2310 101),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z740 71),Z4000,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1499,(R Z2484 u108 108),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3587,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z4115,Z913,Z913⟩,(R u100 Z1799 100),Z2722⟩,⟨⟨(R u65 Z418 65),Z3826,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1102 u30 30),Z2061,(R Z2881 u64 64)⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,(R u121 Z1265 121),Z2344,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z774,Z4021,Z774,Z774⟩,(R u94 Z1543 94),Z2541,Z3351⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3645,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z956,Z4133,Z956,Z956⟩,(R u101 Z1889 101),Z2765⟩,⟨⟨Z455,Z3877,Z455,Z455⟩,(R u71 Z1163 71),(R Z2141 u58 58),Z2909⟩,⟨⟨Z637,Z3962,Z637,Z637⟩,(R u28 Z1347 28),Z2378,Z3192⟩,⟨⟨Z803,Z4040,Z803,Z803⟩,Z1574,(R Z2592 u122 122),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4065,Z868,Z868⟩,Z1652,Z2647⟩,⟨⟨(R u71 Z321 71),Z3712,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1003,Z4156,Z1003,Z1003⟩,(R u101 Z1937 101),Z2797⟩,⟨⟨Z486,Z3906,Z486,Z486⟩,Z1198,Z2222,(R u121 Z2941 121)⟩,⟨⟨(R u94 Z697 94),Z3986,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u28 Z1405 28),(R Z2458 u64 64),Z3306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,(R Z4088 u43 43),Z899,Z899⟩,(R Z1735 u36 36),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z366 71),Z3780,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,Z2026,Z2829⟩,⟨⟨Z531,Z3930,Z531,Z531⟩,Z1226,(R u101 Z2317 101),Z3083⟩,⟨⟨(R u71 Z748 71),Z4007,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1530 94),Z2488,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z4119,Z924,Z924⟩,(R u100 Z1854 100),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u94 Z1117 94),(R Z2086 u43 43),Z2886⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3949,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u121 Z1274 121),Z2348,(R u121 Z3137 121)⟩,⟨⟨Z785,(R Z4026 u43 43),Z785,Z785⟩,(R u94 Z1551 94),Z2564,Z3378⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3665,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z966,(R Z4137 u60 60),Z966,Z966⟩,(R u101 Z1895 101),Z2769⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,(R u71 Z1171 71),Z2150,(R u57 Z2920 57)⟩,⟨⟨(R Z649 u69 69),Z3967,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1378,Z2382,(R u94 Z3204 94)⟩,⟨⟨Z811,Z4044,Z811,Z811⟩,Z1584,Z2615,Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4070,Z876,Z876⟩,(R u37 (R u1 Z1677 1) 37),Z2660⟩,⟨⟨(R u71 Z332 71),Z3732,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1019,(R Z4162 u60 60),Z1019,Z1019⟩,(R u101 Z1941 101),Z2803⟩,⟨⟨Z491,Z3910,Z491,Z491⟩,Z1203,(R u37 Z2278 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z714 7),(R Z3991 u43 43),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R u28 Z1418 28) u60 60),Z2469,Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z904,Z4093,Z904,Z904⟩,(R u100 Z1752 100),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z370 71),Z3787,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),(R u100 Z2048 100),(R Z2853 u127 127)⟩,⟨⟨Z540,(R Z3934 u60 60),Z540,Z540⟩,Z1235,Z2329,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z758,Z4011,Z758,Z758⟩,(R u94 Z1534 94),(R u57 Z2499 57),Z3332⟩⟩,⟨⟨⟨Z155,Z3616,Z155,Z155⟩,⟨Z938,Z4123,Z938,Z938⟩,(R (R u100 Z1866 100) u108 108),Z2748⟩,⟨⟨Z443,Z3854,Z443,Z443⟩,(R u7 Z1139 7),(R u121 Z2102 121),Z2898⟩,⟨⟨Z602,Z3953,Z602,Z602⟩,(R u121 Z1280 121),Z2361,(R Z3155 u127 127)⟩,⟨⟨Z794,Z4030,Z794,Z794⟩,(R u63 Z1560 63),Z2568,Z3386⟩⟩,⟨⟨⟨Z261,Z3689,Z261,Z261⟩,⟨(R u28 Z972 28),(R Z4142 u43 43),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u101 Z1901 101),Z2773⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,Z1177,(R (R Z2166 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z656,Z3973,Z656,Z656⟩,(R Z1388 u92 92),Z2409,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z828 1),Z4048,(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z1603 u127 127),Z2620,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4057 u43 43),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u94 Z1634 94),Z2640⟩,⟨⟨Z284,Z3699,Z284,Z284⟩,⟨(R u28 Z985 28),Z4148,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u37 Z1908 37),Z2786⟩,⟨⟨Z479,Z3899,Z479,Z479⟩,Z1189,Z2214,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z675 u30 30),Z3978,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1393,(R Z2433 u127 127),(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z4075,Z883,Z883⟩,(R u101 (R u65 Z1704 65) 101),Z2678⟩,⟨⟨(R u7 Z339 7),Z3759,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),(R u63 Z2808 63)⟩,⟨⟨(R Z515 u43 43),(R Z3923 u43 43),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1215,Z2299,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z733 71),(R Z3996 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1470 u30 30),Z2481,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3581,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4098 u60 60),Z909,Z909⟩,Z1763,Z2700⟩,⟨⟨(R u1 Z404 1),Z3820,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1097 u30 30),(R u100 Z2055 100),Z2869⟩,⟨⟨(R u28 Z565 28),Z3941,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u57 Z1248 57),Z2340,(R u57 Z3110 57)⟩,⟨⟨Z770,Z4017,Z770,Z770⟩,(R u94 Z1540 94),(R u121 Z2525 121),Z3337⟩⟩,⟨⟨⟨Z179,Z3635,Z179,Z179⟩,⟨Z950,Z4128,Z950,Z950⟩,(R u37 Z1875 37),Z2760⟩,⟨⟨Z452,Z3874,Z452,Z452⟩,Z1151,Z2126,Z2906⟩,⟨⟨(R Z620 u5 5),Z3958,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1341,Z2372,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z800,Z4036,Z800,Z800⟩,(R u63 Z1569 63),(R Z2588 u122 122),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3486,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4061,Z859,Z859⟩,(R u94 Z1646 94),Z2644⟩,⟨⟨(R u7 Z306 7),Z3707,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z999,Z4153,Z999,Z999⟩,(R u101 Z1933 101),Z2793⟩,⟨⟨Z483,Z3903,Z483,Z483⟩,Z1195,(R Z2219 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R u94 Z688 94),Z3983,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u28 Z1399 28),Z2440,Z3303⟩⟩,⟨⟨⟨Z61,Z3545,Z61,Z61⟩,⟨Z894,Z4085,Z894,Z894⟩,Z1731,Z2682⟩,⟨⟨(R u7 Z344 7),Z3775,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R u63 Z2817 63)⟩,⟨⟨Z525,Z3927,Z525,Z525⟩,Z1221,(R u101 Z2311 101),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z742 71),Z4001,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1527 94),Z2485,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3589,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z4116 u43 43),Z915,Z915⟩,Z1817,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z421 65),Z3827,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u94 Z1104 94),Z2064,(R Z2883 u64 64)⟩,⟨⟨(R Z593 u92 92),Z3945,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1268 121),Z2345,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z776,Z4023,Z776,Z776⟩,(R u94 Z1544 94),Z2553,Z3352⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3651,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z958,Z4134,Z958,Z958⟩,(R u101 Z1890 101),Z2766⟩,⟨⟨Z456,Z3878,Z456,Z456⟩,(R u71 Z1165 71),(R Z2142 u58 58),Z2910⟩,⟨⟨Z638,Z3963,Z638,Z638⟩,(R u28 Z1349 28),Z2379,(R u94 Z3193 94)⟩,⟨⟨Z804,Z4041,Z804,Z804⟩,Z1580,(R Z2593 u122 122),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z4066,Z871,Z871⟩,(R Z1657 u92 92),Z2648⟩,⟨⟨(R u71 Z327 71),Z3713,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1006,Z4158,Z1006,Z1006⟩,(R u101 Z1938 101),Z2798⟩,⟨⟨Z487,Z3907,Z487,Z487⟩,Z1200,Z2236,(R u121 Z2942 121)⟩,⟨⟨Z705,Z3988,Z705,Z705⟩,(R u28 Z1406 28),(R Z2459 u64 64),Z3307⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4090,Z901,Z901⟩,(R u100 Z1749 100),Z2686⟩,⟨⟨(R u71 Z367 71),Z3783,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1060,Z2031,Z2833⟩,⟨⟨Z532,Z3931,Z532,Z532⟩,Z1227,(R u101 Z2320 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u71 Z749 71),Z4008,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1531 94),(R u57 Z2490 57),Z3327⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z926,Z4120,Z926,Z926⟩,(R u100 Z1860 100),(R u101 Z2738 101)⟩,⟨⟨Z436,Z3833,Z436,Z436⟩,Z1129,(R u121 Z2093 121),Z2887⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z3950,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u121 Z1276 121),Z2349,(R u121 Z3138 121)⟩,⟨⟨Z787,Z4027,Z787,Z787⟩,(R u94 Z1552 94),(R Z2565 u58 58),Z3382⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3666,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z969,Z4138,Z969,Z969⟩,(R u101 Z1896 101),Z2770⟩,⟨⟨Z467,Z3882,Z467,Z467⟩,(R u71 Z1172 71),Z2152,(R u57 Z2921 57)⟩,⟨⟨Z652,Z3970,Z652,Z652⟩,Z1381,(R u63 Z2385 63),(R Z3205 u122 122)⟩,⟨⟨(R u1 Z814 1),Z4045,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1585,Z2616,Z3443⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z877,(R Z4071 u43 43),Z877,Z877⟩,(R u37 (R u1 Z1678 1) 37),Z2674⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3733,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1020 u92 92),Z4163,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1957,Z2804⟩,⟨⟨Z492,Z3914,Z492,Z492⟩,Z1204,(R u37 Z2281 37),Z2999⟩,⟨⟨(R u7 Z719 7),Z3992,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R u28 Z1420 28) u60 60),Z2471,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z905,Z4094,Z905,Z905⟩,(R u100 Z1753 100),(R u100 Z2690 100)⟩,⟨⟨Z386,Z3789,Z386,Z386⟩,(R Z1074 u69 69),(R u100 Z2049 100),(R Z2856 u127 127)⟩,⟨⟨Z541,Z3935,Z541,Z541⟩,(R u57 Z1239 57),Z2330,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z759,Z4012,Z759,Z759⟩,(R u94 Z1535 94),(R u57 Z2503 57),Z3333⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3618,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z944,Z4124,Z944,Z944⟩,(R u100 Z1867 100),Z2753⟩,⟨⟨Z444,Z3861,Z444,Z444⟩,(R u7 Z1143 7),(R u121 Z2106 121),Z2899⟩,⟨⟨Z605,Z3954,Z605,Z605⟩,Z1288,Z2366,Z3158⟩,⟨⟨Z795,(R Z4031 u60 60),Z795,Z795⟩,(R u63 Z1562 63),Z2574,Z3388⟩⟩,⟨⟨⟨Z264,Z3690,Z264,Z264⟩,⟨(R u28 Z975 28),(R Z4143 u43 43),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u101 (R Z1904 u69 69) 101),Z2780⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,Z1182,(R (R Z2167 u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z657,Z3974,Z657,Z657⟩,(R Z1389 u92 92),Z2412,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z833,Z4050,Z833,Z833⟩,Z1606,Z2630,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4058,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u94 Z1635 94),Z2641⟩,⟨⟨(R Z298 u69 69),Z3701,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z988 28),Z4149,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u37 Z1911 37),Z2790⟩,⟨⟨Z480,Z3900,Z480,Z480⟩,Z1191,Z2216,(R u121 Z2935 121)⟩,⟨⟨(R Z677 u30 30),Z3980,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u28 Z1395 28),(R Z2434 u127 127),(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R Z4076 u60 60),Z884,Z884⟩,Z1712,(R u100 Z2679 100)⟩,⟨⟨(R u7 Z340 7),Z3761,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R u63 Z2811 63)⟩,⟨⟨Z520,(R Z3924 u43 43),Z520,Z520⟩,Z1217,(R u101 Z2304 101),(R u121 Z3028 121)⟩,⟨⟨(R u71 Z736 71),Z3997,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1472 u30 30),(R Z2482 u108 108),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3583,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z4099,Z910,Z910⟩,Z1765,(R u37 Z2703 37)⟩,⟨⟨Z410,Z3823,Z410,Z410⟩,(R Z1098 u30 30),(R u100 Z2056 100),Z2875⟩,⟨⟨Z568,Z3942,Z568,Z568⟩,(R u57 Z1251 57),Z2341,(R u57 Z3112 57)⟩,⟨⟨Z771,Z4018,Z771,Z771⟩,(R u94 Z1541 94),(R u121 Z2529 121),Z3339⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3641,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z952,Z4129,Z952,Z952⟩,(R u37 Z1885 37),Z2762⟩,⟨⟨Z453,Z3875,Z453,Z453⟩,(R u71 Z1158 71),(R Z2138 u58 58),Z2907⟩,⟨⟨(R Z621 u5 5),Z3960,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1344 28),Z2374,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z801,Z4037,Z801,Z801⟩,(R u63 Z1571 63),(R Z2589 u122 122),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z4062 u60 60),Z864,Z864⟩,(R u94 Z1647 94),Z2645⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3708,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1000,Z4154,Z1000,Z1000⟩,(R u101 Z1934 101),Z2795⟩,⟨⟨Z484,Z3904,Z484,Z484⟩,Z1196,(R Z2220 u108 108),(R u121 Z2939 121)⟩,⟨⟨(R u94 Z694 94),Z3984,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u28 Z1400 28),Z2442,Z3304⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z4086,Z895,Z895⟩,Z1732,(R u100 Z2683 100)⟩,⟨⟨Z360,Z3776,Z360,Z360⟩,(R Z1049 u5 5),Z2011,(R u63 Z2821 63)⟩,⟨⟨Z526,Z3928,Z526,Z526⟩,Z1223,(R u101 Z2313 101),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z745 71),Z4002,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1528 94),(R Z2486 u108 108),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z4117 u43 43),Z917,Z917⟩,(R u100 Z1848 100),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z422 65),Z3828,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u94 Z1107 94),(R u57 Z2070 57),(R Z2884 u64 64)⟩,⟨⟨(R Z594 u108 108),Z3946,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u121 Z1270 121),Z2346,(R u57 Z3124 57)⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,(R u94 Z1545 94),(R Z2562 u58 58),Z3353⟩⟩,⟨⟨⟨Z184,Z3661,Z184,Z184⟩,⟨Z961,Z4135,Z961,Z961⟩,(R u101 Z1891 101),Z2767⟩,⟨⟨Z457,Z3879,Z457,Z457⟩,(R u71 Z1167 71),(R Z2143 u58 58),Z2911⟩,⟨⟨Z641,Z3964,Z641,Z641⟩,(R u28 Z1351 28),Z2380,(R u94 Z3194 94)⟩,⟨⟨Z806,(R Z4042 u43 43),Z806,Z806⟩,Z1581,Z2594,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4068,Z873,Z873⟩,(R u37 (R u1 Z1666 1) 37),Z2651⟩,⟨⟨(R u71 Z328 71),Z3725,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1017 u92 92),(R Z4159 u60 60),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u101 Z1939 101),Z2800⟩,⟨⟨Z488,Z3908,Z488,Z488⟩,Z1201,(R (R (R Z2248 u36 36) u43 43) u60 60),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z707 7),Z3989,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u28 Z1408 28),(R Z2460 u64 64),Z3308⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z902,Z4091,Z902,Z902⟩,(R u100 Z1750 100),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z368 71),Z3784,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,(R Z2033 u36 36),Z2836⟩,⟨⟨Z535,Z3932,Z535,Z535⟩,Z1228,(R u101 Z2322 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u71 Z751 71),(R Z4009 u43 43),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1532 94),(R u57 Z2493 57),Z3328⟩⟩,⟨⟨⟨Z152,Z3614,Z152,Z152⟩,⟨Z928,Z4121,Z928,Z928⟩,(R u100 Z1863 100),(R u101 Z2740 101)⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,(R u7 Z1135 7),(R u121 Z2096 121),Z2888⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z3951,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u121 Z1277 121),Z2356,(R u121 Z3149 121)⟩,⟨⟨Z790,Z4028,Z790,Z790⟩,Z1553,(R Z2566 u58 58),Z3384⟩⟩,⟨⟨⟨Z188,Z3668,Z188,Z188⟩,⟨Z970,(R Z4140 u43 43),Z970,Z970⟩,(R u101 Z1898 101),Z2771⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,(R u71 Z1174 71),Z2161,(R u57 Z2922 57)⟩,⟨⟨Z653,Z3971,Z653,Z653⟩,Z1385,(R u63 Z2392 63),(R u63 Z3225 63)⟩,⟨⟨(R u1 Z823 1),Z4046,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1590,Z2618,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3521,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,Z4072,Z879,Z879⟩,(R u101 (R u65 Z1692 65) 101),Z2675⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R Z1021 u92 92),(R Z4165 u60 60),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u37 (R u7 Z1962 7) 37),Z2805⟩,⟨⟨Z493,Z3920,Z493,Z493⟩,Z1205,(R u37 Z2285 37),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u7 Z720 7),Z3993,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1447,Z2475,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,Z4095,Z906,Z906⟩,(R u100 Z1754 100),Z2691⟩,⟨⟨Z387,Z3792,Z387,Z387⟩,Z1076,Z2051,(R Z2857 u127 127)⟩,⟨⟨Z545,Z3936,Z545,Z545⟩,(R u57 Z1242 57),Z2335,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z761,Z4013,Z761,Z761⟩,(R u94 Z1537 94),(R u121 Z2516 121),Z3334⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3619,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z945,Z4125,Z945,Z945⟩,(R (R u100 Z1868 100) u108 108),Z2754⟩,⟨⟨Z446,Z3866,Z446,Z446⟩,(R u7 Z1145 7),(R u121 Z2109 121),Z2900⟩,⟨⟨Z606,Z3955,Z606,Z606⟩,(R (R Z1313 u30 30) u58 58),Z2367,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z796,Z4032,Z796,Z796⟩,(R u63 Z1563 63),Z2577,Z3390⟩⟩,⟨⟨⟨Z265,Z3691,Z265,Z265⟩,⟨Z977,(R (R Z4144 u43 43) u60 60),Z977,Z977⟩,Z1905,Z2781⟩,⟨⟨Z476,Z3895,Z476,Z476⟩,Z1183,(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z661,Z3975,Z661,Z661⟩,(R Z1390 u92 92),Z2415,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u65 Z840 65),Z4054,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u28 Z1611 28),Z2633,Z3455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
