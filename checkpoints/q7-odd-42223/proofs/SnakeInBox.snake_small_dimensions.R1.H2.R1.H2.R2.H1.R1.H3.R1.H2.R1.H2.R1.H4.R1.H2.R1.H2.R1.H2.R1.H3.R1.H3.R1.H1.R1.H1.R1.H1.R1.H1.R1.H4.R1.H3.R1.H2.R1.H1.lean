import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2446910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1695830) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 114912455598217) (lf 8255266875)) (node (lf 95118293082253) (lf 129205167022243) (lf 1613973) (lf 3195197)) (node (lf 47830836387863) (lf 3691405347) (lf 8302034753247350751392) (lf 15033491552)) (node (lf 12819112095) (lf 69823216705591) (lf 59930565189677) (lf 11543429164))) (node (node (node (lf 9463472261) (lf 16107044950) (lf 9463472261) (lf 9463472261)) (lf 88859811084653856798556166) (lf 1679437) (lf 2072825)) (node (lf 1433735) (lf 1062944631225090188) (lf 66526963769417) (lf 3162443)) (node (lf 144128933447761928) (lf 34088551858214) (lf 129757943210180) (lf 102264782405656)) (node (lf 10805829785) (lf 105015911309487) (lf 139104396091597) (lf 126455917625396))) (node (node (node (lf 1368199) (lf 136354877866086) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 14832738445) (lf 3350935)) (node (lf 11879456909) (lf 16040452263) (lf 53332555816989) (lf 3309933)) (node (lf 10404369013426501148690) (lf 12416639145) (lf 1071984270166769830) (lf 102265050841116)) (node (lf 11476967587) (lf 55530505183301) (lf 69826438324327) (lf 16912924726))) (node (node (lf 92919001325701) (lf 8560118009301034123428) (lf 53331750395921) (lf 3227927)) (node (lf 10182728842672787832836) (lf 11879702697) (lf 69825498701855) (lf 11543085063)) (node (lf 990879889489084564) (lf 4228341787) (lf 9150666052579048063144) (lf 11274838056)) (node (lf 55528357404677) (lf 98531217821735768159698950) (lf 508967238280806448) (lf 704579)))) (node (node (node (node (lf 1335429) (lf 15435874383) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 69827243663423)) (node (lf 918828891648401540) (lf 3288703013) (lf 52232641372183) (lf 3326269)) (node (lf 47832446984211) (lf 3557187605) (lf 7181492323) (lf 15436144742)) (node (lf 12819095703) (lf 69823216672799) (lf 59930162339885) (lf 131952938975276))) (node (node (node (lf 10000375941) (lf 125359358771296) (lf 10000375941) (lf 10000375941)) (lf 127004935774371) (lf 5436448781) (lf 2040049)) (node (lf 927837191354318982) (lf 4228259887) (lf 15101272265) (lf 3293515)) (node (lf 396334361072533512) (lf 105015777091735) (lf 1062977070777794724) (lf 10201251864)) (node (lf 123705863938201) (lf 140200551833775) (lf 139104127590573) (lf 139650057355316))) (node (node (node (lf 22541666164741) (lf 16913399920) (lf 22541666164741) (lf 22541666164741)) (lf 26391030841352) (lf 663631) (lf 3326217)) (node (lf 11879587985) (lf 26941189365801) (lf 16980386013) (lf 3285391)) (node (lf 1286173) (lf 136901614297257) (lf 128108608659657) (lf 10469687324)) (node (lf 24741763391523) (lf 13758963909) (lf 132507192090855) (lf 12482895930))) (node (node (lf 110511187435657) (lf 8560118009301034107016) (lf 62128917192721) (lf 3178785)) (node (lf 99516071190661) (lf 11879686289) (lf 123160269275294) (lf 12214255623)) (node (lf 1302559) (lf 104466155389082) (lf 1925227) (lf 123156577386536)) (node (lf 99517145063587) (lf 1646665) (lf 16175145169) (lf 16643981379)))) (node (node (node (node (lf 872488965) (lf 16643981391) (lf 872488965) (lf 872488965)) (lf 30239321546787) (lf 745551) (lf 69827176415294)) (node (lf 647199) (lf 3984712917445207425036) (lf 423386749323493398) (lf 3178821)) (node (lf 100615985504407) (lf 12349513892) (lf 59380406698052) (lf 2064519)) (node (lf 53328528793625) (lf 12819325103) (lf 139104396091627) (lf 100067638165556))) (node (node (node (lf 13221666949) (lf 16913268832) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 7315628109) (lf 3162371)) (node (lf 2214731785) (lf 7449468967) (lf 16711884953) (lf 3178845)) (node (lf 6789122479188201341064) (lf 104465954168982) (lf 60480052543558) (lf 131951596797976)) (node (lf 15100813465) (lf 1515697) (lf 9298240007368015970476) (lf 12214460470))) (node (node (node (lf 40133852274697) (lf 17047715966) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402149) (lf 1712335) (lf 3211535)) (node (lf 1220629) (lf 62125695672361) (lf 16980353181) (lf 3187075)) (node (lf 6241361941) (lf 101716973658265) (lf 136904835915945) (lf 131951865233436)) (node (lf 55528894275619) (lf 125907571875973) (lf 8855513644349823500462) (lf 125356808634426))) (node (node (lf 7379382255801213173892) (lf 10994736881380318609451) (lf 8855446076609906966728) (lf 3309863)) (node (lf 10537312389) (lf 16174686377) (lf 53332690051105) (lf 1105987)) (node (lf 2080595991) (lf 3959791645) (lf 4501501009324950700074) (lf 136350717116456)) (node (lf 125906229436579) (lf 48933166948361) (lf 811059) (lf 13422477384)))) (node (node (node (node (lf 4630618117) (lf 17047347326) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 1695949) (lf 2089213)) (node (lf 1302673) (lf 130303739076749) (lf 53332287348761) (lf 3342661)) (node (lf 18143619768341) (lf 1499191) (lf 59380406452260) (lf 92369177608216)) (node (lf 53328528744465) (lf 12819292319) (lf 139104127639725) (lf 13893009460))) (node (node (node (lf 319495) (lf 136354743648356) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 15906513101) (lf 3252619)) (node (lf 5436088337) (lf 11745452199) (lf 6376104027) (lf 3277151)) (node (lf 7969822190145161576584) (lf 12416639157) (lf 128108608413863) (lf 92369446043676)) (node (lf 2617548835) (lf 565315) (lf 62129856929839) (lf 125356540198966))) (node (node (lf 79791760533807327459983364) (lf 128104447385737) (lf 1712209) (lf 3326223)) (node (lf 15944596496389) (lf 11216124826914795126800) (lf 69825498701915) (lf 10469212167)) (node (lf 86322065875085) (lf 16711622809) (lf 128108474212521) (lf 94569274638376)) (node (lf 29139809902597) (lf 1630279) (lf 62129856946225) (lf 16912957498))) (node (node (lf 42334217805837) (lf 129204227498147) (lf 1777861) (lf 3309867)) (node (lf 1237015) (lf 3959857203) (lf 436900847076180000) (lf 1695879)) (node (lf 6375858207) (lf 173726327210012) (lf 130857723322538) (lf 100067101294636)) (node (lf 99517145063557) (lf 396360752573218824) (lf 136904768684216) (lf 136352864600136))))) (node (node (node (node (node (lf 286725) (lf 15033172047) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 128106595131529) (lf 16980484317)) (node (lf 95118293049477) (lf 837765199746654370) (lf 14832836805) (lf 3244349)) (node (lf 47832447000599) (lf 3691405331) (lf 6913040483) (lf 15301640199)) (node (lf 10671579287) (lf 69823216705583) (lf 62129722662989) (lf 123156845821996))) (node (node (node (lf 10000343173) (lf 16643981398) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 5436448837) (lf 16980517089)) (node (lf 1433759) (lf 1062946280693858444) (lf 53332287234073) (lf 3195211)) (node (lf 396334361072549908) (lf 34088551858198) (lf 129757943210148) (lf 10201096216)) (node (lf 15100813471) (lf 140200551866551) (lf 139104396091565) (lf 131953475846196))) (node (node (node (lf 1630343) (lf 16913317990) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 15906480269) (lf 3178761)) (node (lf 10805715081) (lf 16040583343) (lf 53332555702301) (lf 3342701)) (node (lf 102815008792731) (lf 12416639129) (lf 130857387475110) (lf 10469531676)) (node (lf 11476983971) (lf 55530236715013) (lf 69826438291503) (lf 139650191573046))) (node (node (lf 110511187370117) (lf 8560081976655523119240) (lf 62128917192777) (lf 3277079)) (node (lf 86321931657349) (lf 16174686383) (lf 69825364451415) (lf 11543830572)) (node (lf 990879889489084556) (lf 4501284809600976371738) (lf 8855486620552901755048) (lf 109962437656616)) (node (lf 55528894275589) (lf 113263121064070) (lf 62129789599792) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 15436734566) (lf 1335431) (lf 1335431)) (lf 8412526037914533249156) (lf 8560262138234951729288) (lf 69826438225983)) (node (lf 918828892453707908) (lf 3288702989) (lf 51682952798278) (lf 3244351)) (node (lf 47832447049751) (lf 3557072917) (lf 6913024035) (lf 16107233392)) (node (lf 1318945) (lf 11732412989545260630046) (lf 13429734148749316948012) (lf 136350985551916))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 6241755205) (lf 2040033)) (node (lf 1187857) (lf 7449485359) (lf 15101272217) (lf 3342667)) (node (lf 88520954929301) (lf 105015642742935) (lf 1892455) (lf 123155503644696)) (node (lf 10805813393) (lf 1564857) (lf 130307497500845) (lf 102266795671606))) (node (node (node (lf 40133852209157) (lf 139654083887216) (lf 40133852209157) (lf 40133852209157)) (lf 26391030824968) (lf 647239) (lf 3178765)) (node (lf 14027202705) (lf 62125695688749) (lf 15101304989) (lf 3309935)) (node (lf 1946378261) (lf 12416622761) (lf 128108608659625) (lf 123155772080156)) (node (lf 29139809902627) (lf 125907840344261) (lf 132507192058031) (lf 13893058618))) (node (node (lf 110512261177481) (lf 1400875) (lf 101553310987325458780586000) (lf 3178789)) (node (lf 10268876933) (lf 16174686381) (lf 139652943691934) (lf 12214919222)) (node (lf 2214846487) (lf 12550750362) (lf 7449976939) (lf 125355600674856)) (node (lf 125905424130211) (lf 40136939708425) (lf 8892402629997261095088) (lf 2064451)))) (node (node (node (node (lf 1409359877) (lf 16644694136) (lf 1409359877) (lf 1409359877)) (lf 56627600613411) (lf 876623) (lf 69826371108926)) (node (lf 647215) (lf 97318390292621) (lf 1777753) (lf 3195205)) (node (lf 86871620378758) (lf 12349513876) (lf 59380406698020) (lf 17046683655)) (node (lf 18143888220177) (lf 12819325087) (lf 132507057873069) (lf 102266661453876))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 3984911095072614285324) (lf 3187075)) (node (lf 3288473609) (lf 7449600047) (lf 123709622395033) (lf 3195229)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 60480052543526) (lf 136349643374616)) (node (lf 15100813457) (lf 1515681) (lf 1957999) (lf 13893025846))) (node (node (lf 40134926016521) (lf 101716705222823) (lf 1695943) (lf 3244303)) (node (lf 15944596496403) (lf 62125695672337) (lf 139103053652125) (lf 3219847)) (node (lf 3394345040695296950284) (lf 136901614280857) (lf 128108608430249) (lf 136349911810076)) (node (lf 29140078370853) (lf 15369609413) (lf 9372026984762365821102) (lf 126456320278586))) (node (node (lf 7379454313395251101828) (lf 10994736881380318601250) (lf 8855378520966094717072) (lf 3326247)) (node (lf 12147990677) (lf 16174686353) (lf 53332689952801) (lf 13422362631)) (node (lf 6375596059) (lf 3557138461) (lf 16040960235) (lf 16912810024)) (node (lf 99517413531813) (lf 396360752573235268) (lf 8188084274) (lf 123158724870216)))) (node (node (node (node (lf 2483200005) (lf 15033172054) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 1925325) (lf 2089209)) (node (lf 1433745) (lf 792728653582860428) (lf 66526426882121) (lf 3211591)) (node (lf 13745439023113) (lf 34638307680295) (lf 130307766132933) (lf 94568200896536)) (node (lf 10625473221738958618640) (lf 17114325175) (lf 139104396091621) (lf 12080300084))) (node (node (node (lf 581639) (lf 16913301604) (lf 581639) (lf 581639)) (lf 1384489) (lf 15906480325) (lf 3285391)) (node (lf 5436219409) (lf 12819226795) (lf 8255152219) (lf 3318163)) (node (lf 7969822190145161560200) (lf 101717107974313) (lf 130857454854342) (lf 94568469331996)) (node (lf 6644080675) (lf 581699) (lf 69826572574823) (lf 126456051843126))) (node (node (lf 79791760605864921497911300) (lf 128104984289417) (lf 53331750395977) (lf 3178773)) (node (lf 29139004497941) (lf 97318524526761) (lf 53332690034719) (lf 10470088732)) (node (lf 121506572230797) (lf 136901614182553) (lf 132506789159081) (lf 98967321215016)) (node (lf 55528894308389) (lf 56630687899719) (lf 62129722499121) (lf 139650460008506))) (node (node (lf 9887797112474236461060) (lf 129205167038635) (lf 1777813) (lf 3178801)) (node (lf 30238247673875) (lf 3557187619) (lf 436900846807679008) (lf 704519)) (node (lf 3468267126628559306774) (lf 1564735) (lf 1941613) (lf 102266124582956)) (node (lf 125906229469349) (lf 128107132035271) (lf 8523833451) (lf 16913072200))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15034081376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 8560262142083443769540) (lf 16980476124)) (node (lf 112711552966797) (lf 1053937981860438178) (lf 14832672917) (lf 3277117)) (node (lf 30238650327059) (lf 3959840803) (lf 7181475939) (lf 15301927012)) (node (lf 12819095707) (lf 69823216705567) (lf 62129722662957) (lf 125355869110316))) (node (node (node (lf 11074084997) (lf 2064470) (lf 11074084997) (lf 11074084997)) (lf 96218610196643) (lf 6241787981) (lf 2072817)) (node (lf 1695903) (lf 1433647) (lf 66526963769369) (lf 3244363)) (node (lf 396330512580509704) (lf 30239925518358) (lf 127558718357668) (lf 109961363914776)) (node (lf 88521223381137) (lf 140200551866543) (lf 132507057627309) (lf 136351522422836))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 26391030841380) (lf 8707854109071898083468) (lf 3211529)) (node (lf 11879456905) (lf 8781505959783715651750) (lf 1567303803656044572) (lf 3211631)) (node (lf 10604478619) (lf 16711622839) (lf 132506789404901) (lf 109961632350236)) (node (lf 93469629776035) (lf 11953832472922519257092) (lf 110620845065368920025317422) (lf 12482797626))) (node (node (lf 110512261111941) (lf 8560118005452542083208) (lf 53331750363153) (lf 3326231)) (node (lf 99516339658901) (lf 11879686313) (lf 69825364418591) (lf 12080021511)) (node (lf 990878240020267148) (lf 12752216234) (lf 9150666052579047833768) (lf 13892911144)) (node (lf 88255274414894044026257412) (lf 1035941177416278150) (lf 62129655382064) (lf 15301640259)))) (node (node (node (node (lf 10872733828) (lf 16107044943) (lf 10872733828) (lf 10872733828)) (lf 8412526040113757855876) (lf 8560262142083443753096) (lf 69827176546398)) (node (lf 253969) (lf 7315267629) (lf 51682952798230) (lf 3277119)) (node (lf 84023517438318590189256710) (lf 29140413874196) (lf 1876069) (lf 16644104312)) (node (lf 18144022470681) (lf 11732696719070832476190) (lf 13429720636300764741676) (lf 16912842796))) (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 7315497029) (lf 1974497)) (node (lf 1140957193) (lf 4228243499) (lf 16711885001) (lf 3244369)) (node (lf 119307817394327) (lf 855785096552431766) (lf 61029808365639) (lf 125354526933016)) (node (lf 15100813469) (lf 1564849) (lf 139104127393965) (lf 12214362166))) (node (node (node (lf 40134925950981) (lf 16913465464) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 778319) (lf 3244301)) (node (lf 7674638256168252833928) (lf 62125695688745) (lf 16980353229) (lf 3342703)) (node (lf 2214830101) (lf 12416622745) (lf 132506789404841) (lf 125354795368476)) (node (lf 55528088969251) (lf 15369576645) (lf 140203773485287) (lf 12482953274))) (node (node (lf 110512261243017) (lf 58827831877675) (lf 132506252353737) (lf 3211559)) (node (lf 12147957909) (lf 132503030833297) (lf 1843297) (lf 12482723847)) (node (lf 4228128799) (lf 3959857197) (lf 7449960547) (lf 126455112319016)) (node (lf 99517413499043) (lf 44535120453641) (lf 1007715) (lf 17046683715)))) (node (node (node (node (lf 2483101701) (lf 2064463) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 876635) (lf 17114718399)) (node (lf 9961593105864873607174) (lf 130303739125925) (lf 53332287348809) (lf 3227973)) (node (lf 100066162565254) (lf 101167217803412) (lf 55531914428452) (lf 17046757502)) (node (lf 53328528777241) (lf 17114325179) (lf 139104127639781) (lf 12080144436))) (node (node (node (lf 73735) (lf 126459138850916) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 14027432133) (lf 3195139)) (node (lf 5435957257) (lf 11879702699) (lf 136903761928345) (lf 3244381)) (node (lf 7969822190145161576596) (lf 855785096552431766) (lf 56631426072614) (lf 16912678936)) (node (lf 8264866511433774596240) (lf 1450145) (lf 62129856929895) (lf 12214517814))) (node (node (lf 40134926082057) (lf 128104447402121) (lf 1827023) (lf 3260687)) (node (lf 29138736029715) (lf 62125695639569) (lf 1826911) (lf 10200743943)) (node (lf 88521223397525) (lf 12416524441) (lf 132506789388489) (lf 16912711708)) (node (lf 24741763391493) (lf 15369543813) (lf 1974385) (lf 131953878499386))) (node (node (lf 7379454317793297612932) (lf 102816082665643) (lf 8855446076609906966672) (lf 3195179)) (node (lf 12147925125) (lf 8855234388183685070992) (lf 53332555735073) (lf 13422878792)) (node (lf 4228112407) (lf 173726729928732) (lf 15906726059) (lf 139649252048936)) (node (lf 95119098552453) (lf 396356904081195016) (lf 2039929) (lf 125357748158536)))) (node (node (node (node (lf 4630683653) (lf 15301640278) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 1925327) (lf 2089201)) (node (lf 1695889) (lf 1062946280693907620) (lf 48934106505241) (lf 3227975)) (node (lf 18143619768329) (lf 34638307680279) (lf 130307766132901) (lf 98966247473176)) (node (lf 10625756950164884652048) (lf 17114325167) (lf 132507057823949) (lf 123157382692916))) (node (node (node (lf 1122439) (lf 139653278580836) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 13758931085) (lf 3293443)) (node (lf 2951695242168969035784) (lf 16040452267) (lf 549490837760466970) (lf 3195245)) (node (lf 1269787) (lf 101717107974297) (lf 130857454854310) (lf 98966515908636)) (node (lf 3615787041520735256611) (lf 811075) (lf 62129856897071) (lf 131953610063926))) (node (node (lf 84122371432581) (lf 128105521160329) (lf 62127843418185) (lf 3277077)) (node (lf 29138736029701) (lf 11879702701) (lf 69825498701911) (lf 11274616839)) (node (lf 720662262378037388) (lf 1531963) (lf 136904835670185) (lf 100066832859176)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 62129789829200) (lf 13422362691))) (node (node (lf 9887797121270329483268) (lf 102816082649251) (lf 1810629) (lf 3309873)) (node (lf 47830433718291) (lf 3557187603) (lf 436899747296051232) (lf 1106006)) (node (lf 10805829787) (lf 34638576148527) (lf 62129722712165) (lf 11543273516)) (node (lf 125905424130181) (lf 128107668906183) (lf 8523833435) (lf 139651399532616))))) (node (node (node (node (node (lf 1106053) (lf 15302516836) (lf 1106053) (lf 1106053)) (lf 8412526040113757855906) (lf 7969930299079227113608) (lf 2089087)) (node (lf 918820095555379332) (lf 1417261) (lf 120960776175764) (lf 3309885)) (node (lf 47830836371475) (lf 1482805) (lf 6778806307) (lf 15435874311)) (node (lf 14966579355) (lf 69823216672815) (lf 62129722466349) (lf 126455380754476))) (node (node (node (lf 13221568645) (lf 17046683734) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 7315529805) (lf 2072801)) (node (lf 1695919) (lf 3288719399) (lf 66526426767385) (lf 3260747)) (node (lf 396334361072549896) (lf 34088551759894) (lf 129757741613220) (lf 13892780056)) (node (lf 10805813401) (lf 140200551866527) (lf 139104127590605) (lf 16912908340))) (node (node (node (lf 22541129293829) (lf 136355548954736) (lf 22541129293829) (lf 22541129293829)) (lf 22542538801160) (lf 1695823) (lf 3227913)) (node (lf 14026940553) (lf 1450033) (lf 15101305037) (lf 3244399)) (node (lf 12483543195) (lf 101717107875993) (lf 136904835916005) (lf 13892812828)) (node (lf 1351717) (lf 11953940561512599404548) (lf 110621361574202983892762670) (lf 109963645616186))) (node (node (lf 92919001391241) (lf 8560118009301034123400) (lf 62127843385361) (lf 3277083)) (node (lf 10537345173) (lf 97318390276241) (lf 105785658223678075989245982) (lf 12080701492)) (node (lf 990879889489035404) (lf 12752216218) (lf 9150666052578913616040) (lf 11274993704)) (node (lf 95119098552483) (lf 126457663250566) (lf 16175194349) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 16107823216) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 647245) (lf 69827176546366)) (node (lf 647185) (lf 7315234853) (lf 48384350666774) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 101167217803412) (lf 59930162274341) (lf 2064391)) (node (lf 53328528793629) (lf 12819325111) (lf 132507057873125) (lf 139649520484396))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 5167947789) (lf 1144052860462170336)) (node (lf 5435957261) (lf 4228243495) (lf 14564270233) (lf 3342673)) (node (lf 119307280507017) (lf 104465954168998) (lf 61029808136231) (lf 126454038577176)) (node (lf 10805780625) (lf 1564833) (lf 8855504637150434525356) (lf 109963377180726))) (node (node (node (lf 22541666230281) (lf 139654620758136) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 909391) (lf 3162383)) (node (lf 1543675923) (lf 26941055115281) (lf 14832738461) (lf 3252619)) (node (lf 6241394717) (lf 16711622837) (lf 136904835915977) (lf 126454307012636)) (node (lf 55528357404707) (lf 13490495621) (lf 131407411994799) (lf 123157785346106))) (node (node (lf 6198790635083801870468) (lf 10994736874783114616866) (lf 123709085524113) (lf 3227943)) (node (lf 99516339626117) (lf 11879653521) (lf 53332690051153) (lf 12483354682)) (node (lf 6375612447) (lf 3959857181) (lf 8255299691) (lf 131952670539816)) (node (lf 125905692565667) (lf 44535120437257) (lf 1007667) (lf 13893173320)))) (node (node (node (node (lf 4630585349) (lf 2064591) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 12175328519692063703106) (lf 140203706269886)) (node (lf 1187975) (lf 130304007577741) (lf 66526963769431) (lf 3293509)) (node (lf 1253401) (lf 12148048020) (lf 486444291670442020) (lf 85772107743256)) (node (lf 53328528777233) (lf 12819292335) (lf 130307900350637) (lf 109963242962996))) (node (node (node (lf 188423) (lf 131956697071716) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 14832771277) (lf 3227907)) (node (lf 3288604689) (lf 12819243183) (lf 1117015867454455960) (lf 3244383)) (node (lf 7969822186296669536392) (lf 104465886920854) (lf 60480052314150) (lf 139648178307096)) (node (lf 1335331) (lf 104465954111648) (lf 69826572574827) (lf 123157516910646))) (node (node (lf 79790579942186610048679940) (lf 128104984289445) (lf 1958095) (lf 3293455)) (node (lf 29139004465171) (lf 11215841098488869093392) (lf 53332690034775) (lf 10201653272)) (node (lf 88521223397517) (lf 16711622825) (lf 136904835899593) (lf 139648446742556)) (node (lf 55528357437477) (lf 1026932878649892996) (lf 62129856946257) (lf 136351925076026))) (node (node (lf 1155085) (lf 102815948431523) (lf 1810649) (lf 3244331)) (node (lf 810733705035423876) (lf 3691421747) (lf 436900847076180048) (lf 1695751)) (node (lf 6375596055) (lf 173726729863196) (lf 16040943787) (lf 98967589650476)) (node (lf 125905692598437) (lf 396360752573235208) (lf 16712016089) (lf 131954818023496)))) (node (node (node (node (lf 4630814725) (lf 15435874390) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 15705161932) (lf 2089185)) (node (lf 1302663) (lf 1062946280693907596) (lf 66526426882073) (lf 3342663)) (node (lf 18143619751945) (lf 34638307581975) (lf 128108474179749) (lf 100065759117336)) (node (lf 10805829789) (lf 17114325151) (lf 132507057823917) (lf 125356405981236))) (node (node (node (lf 1237127) (lf 131956831289446) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 15906611405) (lf 3326211)) (node (lf 9731940489) (lf 12819226791) (lf 1810525) (lf 3244397)) (node (lf 10404368998033204142098) (lf 136901614297269) (lf 127558852591782) (lf 100066027552796)) (node (lf 11208532131) (lf 1613893) (lf 69826572574767) (lf 136351656640566))) (node (node (lf 92918464454789) (lf 6789194545579406164104) (lf 62128917192781) (lf 3211543)) (node (lf 29139004465157) (lf 132503030849709) (lf 53332690001951) (lf 11275395112)) (node (lf 8117288054694580748428) (lf 4228341803) (lf 9150666052579048063176) (lf 102265856147496)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 62129789829168) (lf 1695811))) (node (node (lf 86321394720901) (lf 129205167055019) (lf 1810581) (lf 3326257)) (node (lf 30238650343447) (lf 3959873587) (lf 15101305041) (lf 15033171975)) (node (lf 10805829783) (lf 34638576148511) (lf 62129722712109) (lf 13892943916)) (node (lf 99517413499013) (lf 128107132035269) (lf 8523833403) (lf 704591))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214e24b84a50e51 0x215640d849b0fe5 0x215e24b84a10fe1 0x135c27c485590aa) (w 0x130c27e48598982 0x16f4299485b88be 0x7e4006485d843a 0x21862f8832090bf)) (q (w 0x99a431c2190a66 0x217a432c54d045e 0x1b4433d485f83d2 0x190431f48678c9e) (w 0x1b3c352463f800a 0x21a600284170c6e 0x18da435c5a1083d 0x194231bc0050c72))) (q (q (w 0x1404a86350da6 0x21b60e182388c73 0x190604a86410cb1 0x20415146598d3e) (w 0x14cc2f8832490df 0x21ce079831690e3 0x16c32786d10c85 0x127c3f84875812a)) (q (w 0x7c4102800c90ef 0x21ee10c853290f3 0x181243ec5a7083d 0x22062d4887f89a2) (w 0x13e243ec59510f9 0x1374246488389ba 0x221e23e8526910b 0x149a444c02f0019)))) (q (q (q (w 0x3b4189488b87aa 0x223e2408526911b 0x1492448c4b10bf1 0x624089489388f2) (w 0x1a8a44ac32f0666 0x25420b86510da6 0x22662de85b5112f 0x51244dc3810c21)) (q (w 0x21e418b489d830e 0x1e9c31087a4913f 0x228e2ac85209143 0x1bbc00648a5879a) (w 0x22a61e68520914f 0x1564455c3cd0a49 0x22be0fb8524915b 0x3233ac6d30ce9))) (q (q (w 0x155c2fc46e38dc6 0x22ce373800c9163 0x22d617282f10f11 0x22c245bc70d0019) (w 0x164c20f48b1896a 0x22ee0f483109173 0x99a45ec2e10151 0xcb245fc2e10456)) (q (w 0x89c19948c1872e 0xadc0c080a89187 0x230611588c0918b 0x14521c9c3930151) (w 0xbdc18648c78a06 0xb6c11282629193 0x12b42fc422583ce 0x232e0f9831085b7))))) (q (q (q (q (w 0x9921adc35b1121 0x7b41884265845e 0x233e2d48522919b 0x7b418b48d18402) (w 0x2356464875c91a7 0xcc246bc22b0151 0x6fc13448d9871e 0x157416d48db84ce)) (q (w 0x23761e684868abb 0x237e25780e70265 0xe4a470c4dd0c21 0x125c3e643938722) (w 0x239626e879a91c7 0x2a2473c1e704bd 0x107a474c3a5074e 0x1814475c5990b5a))) (q (q (w 0xd92477c4d111db 0x1a8c20b48f18742 0x233e0fb88ce91e7 0x177247ac57b0c09) (w 0x9d447848f78b76 0x23e6076831691e3 0x239a47dc3810645 0x17bc30848e785ca)) (q (w 0x23fe281853291fb 0x174c16182bd06c9 0x154c1f149018ae6 0x11a42f2490387ce) (w 0x241e3698634920b 0x184a484c5030a25 0x105a485c5bb09ba 0x2a2319c6330d42)))) (q (q (q (w 0x1482179c2f305c6 0x7ac29146a18b1e 0x243e08880a8921b 0x24460fe83d50a49) (w 0x196a489c5491155 0x1407086310da2 0x1954364868c8cb7 0x81c004820c8d1b)) (q (w 0x8361c78366840f 0x91248ac219048d 0xe419249178432 0x40c4134919806e) (w 0x247610c83209237 0x243248fc46307ed 0x9ec150490d8a96 0x248e1e885249243))) (q (q (w 0x249602a84a70249 0xc82493c183028d 0x1a9a494c21506fa 0x92a31dc4170c76) (w 0xf4c29346a783aa 0x24b6113832e9257 0x148a497c44302cd 0x69c0b349318a96)) (q (w 0x24d602a81289267 0x1a9420b4937832a 0x24e623184fc8d4b 0xc5a49dc5450a45) (w 0x8bc197493d8402 0x25060c38146927f 0x14c24a1c0f30625 0x194404a49458a06)))))) (q (q (q (q (q (w 0x24de25189368ca3 0x2524a3c4a31271 0x2a2433c2d710ce 0x14d24a4c2e905ba) (w 0x6ac1c9494b87b6 0x253e0818322929b 0x9224a8c1db1079 0x76c4644953841e)) (q (w 0x3fc07d863892ab 0x254e022895292af 0x2566284850b10d1 0xfda4adc0d10251) (w 0x12a4243495d88ca 0xbdc192495f8996 0x258e25f88f492c3 0x92a4b2c20f066d))) (q (q (w 0x1aac20b496783b6 0x25a61a5830e8d57 0x21a4b5c4b7090d 0xd04460496d8882) (w 0x191e36786469183 0x4924b7c06d04cd 0xa9c2ef49718206 0x1a56367869492e7)) (q (w 0x18c636886310009 0x25d604081a502cd 0x99a4bbc4d70915 0x9dc0e2406b80d6) (w 0x79c13b829a92f3 0x25f62bb828492f7 0x1482377c6ef0151 0x118c2f2497f8aaa)))) (q (q (q (w 0x260e03380cc9303 0x1daa45ec2ef1179 0x2a24c2c1df03a6 0x235a4c3c399072e) (w 0x235e198832f0222 0x150622b84530a81 0x1f324c4c37b06c9 0x262e3e787db09ba)) (q (w 0x1e124c6c2f71239 0xb542f1498f83b6 0x1b2432a499188d2 0x1a3634680948cab) (w 0xb3416a86c9871a 0x3e402281329327 0x8642dd8536932b 0x26662dd87d2932f))) (q (q (w 0x19a632786d10cd1 0x2520cdc0950336 0x138c44b46698cd2 0x5141b344e589ca) (w 0x267613d83649337 0xcb2377c7cb0ddd 0xa7a4cfc03f0082 0x1b12220c43f0882)) (q (w 0x105c2e286a30da6 0x268613c81c48d47 0x2a24d1c27706c9 0x231216fc2ed05be) (w 0x9e414e40c98192 0x16dc16a889685db 0x97a462c5dd0bca 0x2ec43349a580be))))) (q (q (q (q (w 0x18d631a8004934f 0xe2a4d4c1030649 0x241c32f438b8d1a 0x195404a468d800a) (w 0x241e081848c8cab 0x25f24d5c5bb11fd 0xf403a497d857a 0x13a622a84e880eb)) (q (w 0x174a275c45509d5 0x10411c45d388ae 0x8d602082348473 0x8da2e8c4570ba1) (w 0xae443642378082 0x45601f811490db 0x11c2089c03f0225 0x114423a447188a2))) (q (q (w 0x11ce228847288eb 0x1ba038c03d00e1 0xf4039406f807a 0x43601b810c80e7) (w 0x11aa087c037021d 0xec1ee446b8892 0xf7e01d83de87bb 0x15a1f0c03b07c1)) (q (w 0xd402c4057806a 0x16e01a805a80b3 0xf1a1e2c3b90789 0x113427343c78772) (w 0x171e22785c689cf 0x8822e2c44f0b89 0xe410f42218072 0x88e01c8222843f)))) (q (q (q (w 0x23ea45fc341117d 0x166449048fb85fe 0x21d601a88749243 0x2562480c4571201) (w 0x113c3514959877a 0x255e01b89568d47 0x174a46bc34711ad 0x179e30a85730bce)) (q (w 0x252002c63d0009 0x193c04a46158ca6 0x25632b80948c7b 0x18f220bc6a9082d) (w 0x1b4c340463d8da2 0x194e36986928c9f 0x1af232bc6d30d65 0x1b4c31a46818da6))) (q (q (w 0x1a4e36988f28c6b 0x198234ec6cf0d39 0x1b3c33746618d9e 0x1a5e35d86968cdf) (w 0x252002c6bb0009 0x1aec20b40958d76 0x19263478648882f 0x19ca332c68f0cc9)) (q (w 0x1a3c33f46738d1e 0x1a2634786888cff 0xf7a1eec3bb07b9 0xeec1f043df8776) (w 0xf7622583dc87c3 0xf821efc44b07bd 0x1be400643e18896 0xf9622983e48d1f))))))) (q (q (q (q (q (q (w 0xf9a1f1c45307c5 0x10443643e788a6 0xb0e16185e68d53 0x322f3c6f10019) (w 0x1be420f46b38086 0x1af622989028d77 0x32367c6f50019 0x1c5400646d18dbe)) (q (w 0x1b7e382800c8da7 0x3236dc6db0019 0x1bf400646f18e12 0x21b6375800c8e0b) (w 0x3236bc6d70019 0x1c0400648f38e22 0x1c2e385800c8e03 0xa7a481c4a11271))) (q (q (w 0xb404348b99172 0x9dc34780a89273 0xbdc19049ad84ea 0x26c617b8322935f) (w 0x26ce39c81db0e99 0xda24dac1150261 0x26de1c980a90286 0x18fc4dcc5070be5)) (q (w 0x26da4ddc4d90d56 0x33216ec2dd05d2 0xbf431b49b780be 0x129c39449bd85f6) (w 0x21dc39249bf8936 0x129c38f4877937e 0x125c40049bf8f5e 0x206c24f872a9383)))) (q (q (q (w 0x11bc06649c390a6 0x271e4e08804938b 0x27261728355076d 0xedc4a481110661) (w 0xa6a4e5c38f0686 0x60c08a49cd8102 0x27461a78312939f 0x274e225865907c1)) (q (w 0x275610881c9048d 0x255c10a82c90491 0x276616885e493af 0x276e10a821112ad) (w 0x247e02a84a3123d 0xbfc47d89db0641 0x15ec2f249dd8702 0x1433c826e93bf))) (q (q (w 0x278e22f889693c3 0xc824f2c02b116d 0xb5412549e7842a 0x21ac3c449e9809e) (w 0x12412349eb8efe 0x48c027895693db 0x15412549ef8252 0x27ce0cc80bc93e3)) (q (w 0x27d602781990251 0x27de26c84e1112d 0x199c137813f06c5 0x4fe04a86550cf2) (w 0x14d2137c20f048d 0xf7a33cc2190a06 0x183a4fcc6150d3a 0xf641f949fb8b76))))) (q (q (q (q (w 0x27fe2db869293fb 0x2806232845b13ed 0x174a501c5b30bbd 0x281629d853f0582) (w 0x17e2503c5ff13f5 0x151c291433f867e 0x282e2ff88e09413 0x44a506c7b3083d)) (q (w 0x283e19783330312 0x344508c0f90249 0x71c10783150666 0x144a509c24b0492) (w 0x1e6420f4a1583ae 0x14ea50bc5a70b2a 0x49250cc3d90b66 0x263a50dc037006a))) (q (q (w 0x3e419b498f83a6 0x16543024a1d841e 0x914107853c943f 0x288e2dd85de9443) (w 0x28961e585490a41 0x18421e5c3cb12fd 0x15f42ef497f870a 0xeac19b4a278b6e)) (q (w 0x15f428285129453 0x28b62dd860c9457 0x23ca517c69f07c1 0x28c63c681ff03da) (w 0x1a92519c37b0c1d 0x7fc1874a358b06 0x28e62d48604946f 0x107a51dc5b30a79)))) (q (q (q (w 0x16fc3074a3d8eca 0x27fa1c1c5ff0706 0x27fe2f285df08be 0x28fe2ff84e112fd) (w 0x13c16a84690179 0x29061de85f2817b 0x18420cec6690339 0x25fa0b7c16d02de)) (q (w 0x43a334c5ff02ee 0x66405e468d8d1a 0x25fe30c87a8817b 0x1864521c6251095) (w 0x291e1638244948b 0x20a416882010f05 0x189c312882c9493 0x112422684fa9497))) (q (q (w 0xac42878244949b 0x293e16685e30bca 0x178a528c5a9106d 0x20ca529c449089e) (w 0x13e252ac6190c4e 0xce418944db89b6 0xdc01a812694af 0x296e285853494b3)) (q (w 0x1a9252ec055048d 0x18d431b86510b72 0x91400a82488b73 0x27fc234865094bf) (w 0x65c27e49ff8bca 0x18dc33b827294c3 0x19de0ba812284e7 0xce41884a638322)))))) (q (q (q (q (q (w 0x299e0e6851294cb 0x1942534c9bd0d49 0x5ea535c389070e 0x255c32884e10322) (w 0x166c3c24a6d94d6 0x168c5284a6f8f12 0x20dc403886a94a3 0x29c6407841e90d7)) (q (w 0x29c2539c59b0b4e 0x4a253ac5a30b5a 0x92a53bc04f0326 0x29cc4354a79859e) (w 0x29ee40b841e90d7 0xc8a53ec39b065d 0x88c1244a7f86fe 0x92c0dc82489503))) (q (q (w 0x1240ee824a9507 0x2a1e33581e4950b 0x2a2619089db0645 0x2a2e0e482110489) (w 0x261a353c0490d4d 0x1524291486f90de 0x299e2838a66951b 0x2a3e224844f0bb9)) (q (w 0x91a548c9190dd1 0x113427b4a938236 0x7c43714a958892 0xfd254bc2050402) (w 0x3fc09343f580aa 0x2dc0944a998322 0x19f633e82d89537 0x49a54ec3810c1d)))) (q (q (q (w 0x21bc1db410f821e 0x1a94283863690df 0x2a1e3188a86953f 0x29fe17f80ff14fd) (w 0x1442494c2ff1251 0xaac3514aa18a0a 0xac415582449547 0xc1618289b8954b)) (q (w 0x13e24dcc191024d 0x2852553c16b02ee 0xdf430a4aa98a0a 0x117c44c437d86fe) (w 0x22662f285df08d2 0x1bc2555c56d0be5 0x8d2556c74f01de 0x14fc29d8aaf8582))) (q (q (w 0x122c50c860c9563 0x2ace26e860c9433 0x191255ac103064d 0x16455bc3c50ca6) (w 0xfc61f88017094a 0xc0618083030c69 0x2ae60eb82d1122d 0x2aee08080fd0c71)) (q (w 0x243a554c5811551 0x261c19783310466 0x17bc307490f8686 0x12406c8128957b) (w 0x85c32c83dc81b3 0x1a9232cc5330a62 0xa1255fc3dd0d3a 0x78c1864ac18386))))) (q (q (q (q (w 0x2b0615c8ac09587 0x18d4562c69b07b9 0x7bc101800c958f 0x2b2e0ca81229593) (w 0xc92566c85d12ad 0xf6c2474acf8432 0x2b4e16889f095a3 0x1e4a56ac5d90a25)) (q (w 0x144c0e381db0622 0x2b6626e84f695af 0x242256dc4630bc5 0x36c49b4add83b6) (w 0x11e623c852095bf 0x2b8608184990919 0x18324f1c46913c5 0x3941894ae38bfa))) (q (q (w 0x2b9e2fe889695cb 0x27ec30985fb13ed 0x258c2f24ae98b76 0x28d2576c4f715d7) (w 0x23fc3e84a358afa 0x83c11781f70fa6 0x2b9a577c26704d2 0x192c03d4ae78bf6)) (q (w 0xf6c29b4af18c7a 0x2bd60e9824a95e7 0x14c257bc4d111e9 0x183257cc9fb0bda) (w 0x118c27d4afb93ee 0x2bfe0e3831695fb 0x1f62580c231066d 0x71c1884b038c42)))) (q (q (q (w 0x25162dd8944960b 0x119c583c3db07ed 0x83c29b4b0980a6 0x2c3623188f69617) (w 0x2c3e2df85b7112d 0x912588c46309ed 0x26f42f94b1383b6 0x2c5e0bf8330962b)) (q (w 0x17e258cc0f90665 0x62c1db4b1b8a8e 0x33c31a4b1d86f6 0x69c0738134963f) (w 0x2c8e4a287d49643 0x121a592c2191355 0xc041924b2781ce 0x2cae06986369653))) (q (q (w 0x2b42596c3010ca1 0xc4a597c103093a 0x8fc0924b3181a2 0x85410886389667) (w 0x2cd60cc81268c73 0x122a59bc09b00e1 0x2c427d4b3987b6 0x2d42f24b3b816a)) (q (w 0x5040a94b3d8166 0x54e2cf88a88283 0x1f5259fc19f0151 0x6ac59f4b418c4a) (w 0x16862d08604967f 0x76c28c4b4389a6 0x2d1e2a28520968b 0x1f5a5a4c1d10c6d)))))))) (q (q (q (q (q (q (q (w 0x18525a5cb0311c6 0x5e430a4b4d8cde 0xaa427e84f90176 0x4ec0bf8136969f) (w 0xd1c088813896a3 0x9961a3826496a7 0x1f625aac5850ef5 0x1a441e24b578c4e)) (q (w 0x17ca5adc63116b3 0xf1434886330bfa 0x12f43524b5d8a2a 0x17b428389bb0c6e) (w 0x52c06f830916ba 0x176457d4b5d81ae 0x5c12582d5059a 0xbec17e851516b6))) (q (q (w 0x2d7418685ef0be2 0x28ac30c87db0f92 0x160c3e286ed07d2 0x1f3c3ec86250faa) (w 0x216a57dc1db16ae 0xc340a68b5d11c6 0x28ac57d85130be2 0x186431287db0faa)) (q (w 0xfa437687c50f92 0x76c5ab87cf0fb2 0x2d6a471cb030fae 0x5441864afb885a) (w 0x144a5aec1db0be2 0x238c25f8b5d11ea 0x13da471c1db0fb2 0x13f25aec4c109b2)))) (q (q (q (w 0x29a25afc14d02a2 0x2b5c28a85830786 0xc343d585f10686 0x28ac5ae8b5f1192) (w 0x1f6c3ea84a108c6 0x189c30c86250f9e 0x76c37687c50f92 0x2c0c3eb88e30f8e)) (q (w 0x1452471c75f0fb2 0xbec17e851315f6 0xc3449b80d90be2 0x2d5c3e78195094a) (w 0x2c0c3eb86ed0f8a 0x1c8406d875f03b6 0x7d445348e391c6 0x14cc107825f11ce))) (q (q (w 0x44419a48e78b76 0xb844c380a9066b 0x17ca534c35505de 0x141454f4ad78bf6) (w 0x23b63e588ec953f 0x2bee3ec83730ef6 0x97c13485530d51 0x79c4534b61853a)) (q (w 0xb940368b6103ea 0x238c1aa83730ef6 0x2d863ec8afb0c06 0x118c4c5c98b09ed) (w 0x1f545b087c70942 0x2bec30c8625097e 0x2d5c3e78b030fae 0x262c3e74afb8fb2))))) (q (q (q (q (w 0x262c25f88ec9317 0x186431287d508c6 0x1f1c1b9877b0f9e 0x2d5c3e78b4b0fb2) (w 0x1f6430c87da91db 0xd5417288e69317 0x2bbc117899891cf 0x140c473499984ce)) (q (w 0x1f544cc85530fa6 0x23b4036898b0c4a 0xb943ec835515f6 0x239e47183730ef6) (w 0x5c17d82fd16b5 0x23b606d88c7061a 0x97a4c5c6190fb1 0x71c2998aef841e))) (q (q (w 0x1f4c28188ed0b76 0x1f5442d89990aa6 0x1bb43e283e90c4a 0x4a402282e50fb2) (w 0x1f3c252819501b6 0xd04473872116ae 0x1dec4c587db11c6 0x23b658187d706e6)) (q (w 0x2c8a4ccc22f0665 0x1f64463862507d6 0x23b43e3898b0fb6 0x4a41a089990fa6) (w 0x12940ca812301f2 0x1c8406d8b570f9e 0x238c58187d711ce 0x9a4312855e9317)))) (q (q (q (w 0x23b44cc898b038e 0xb943ec850d0682 0x3e447183730ef6 0x36c09480450246) (w 0x2d5c3e784a5032a 0x2c0c3eb88e70e42 0x23b656b86a491c7 0x262e26084d909f1)) (q (w 0x262c352850511d9 0x18dc3ed87d510b6 0x2b0c30c862503a2 0x1eac17b88c901f6) (w 0x654252812311c6 0x1f24473872101b6 0x2c0c3eb86ed0f8a 0x1bb63ec8b570f9e))) (q (q (w 0xc323e4c5f10a25 0xbf60ed82fd01aa 0xbf4186801d16b5 0x239e599832491c7) (w 0x1e6c38e8b2f0f2d 0xc424ccc7a10f22 0xafc0e24ad783e2 0x128c09442bb8576)) (q (w 0x204c43e42bf80aa 0x14c42f6860c90fb 0x3257dc3db09ba 0x1d1c20f4b238066) (w 0x7ac359853e9667 0x12d444a4b4b83fa 0x8bc29f804307c6 0xf9225ac5510bf2)))))) (q (q (q (q (q (w 0x8c419943e58a72 0x37402581288a73 0x39c25784868097 0x14f41fe8542912b) (w 0x2d5e0c1811287fb 0x18425b0c06d04d1 0x29ac3288b6389c2 0x2d9e310883096cb)) (q (w 0x2da631486211091 0x1b4a5b5cb3f076d 0x22aa5b6c1e903f2 0x16ec5594b6f83f6) (w 0x2a40c1820c96e3 0xcbc1158b6b05de 0x1e325b5c38f0662 0x2dd63d38b7386da))) (q (q (w 0xf4603283d10811 0x2dde1b38b570661 0x99a5bcc1f504d1 0x148a5bdc261004a) (w 0x3d40064b7d8af6 0xfc020833296ff 0x2e0e07a86d69703 0x2e160f481f911e5)) (q (w 0x9b62da826d0ae1 0x6261998189065d 0x21a25c3c4dd0915 0x252a5c4c3c10786) (w 0x119427d4b8b8a06 0x2e3e114853c971b 0x2bea5c8c0f50629 0x17c1344afb8b76)))) (q (q (q (w 0x1614484405f85de 0x1e6a5cac1df1727 0x137457e4b9795f6 0x2e6e07888b29733) (w 0xe8611583a1065d 0xf8a5cec38f065d 0xe3c5bb43e38086 0x2e7e2bd85dc96ef)) (q (w 0x14fa5d0cafb0ecd 0x12fc3024ba38a96 0x161416585de974b 0x137426c8abe974f) (w 0x2ea60fa89a4957f 0x26925d5cafb1045 0x16a415149a585de 0x2ebe1178ba2975b))) (q (q (w 0x2ec60f581fd116d 0xe441b581c10509 0x10d621a84729767 0x107a239cb970f2d) (w 0x78c28a4b979032 0x45409c4bb58786 0x1b4a5dbc09900ce 0x118c1f94bb983da)) (q (w 0x40c24c8aca9777 0x2efe4b087a8977b 0x452061c0c300e5 0x7e418a4bc196a2) (w 0x62c09a4bc381d2 0x2f1e13a8364978b 0x2cb602780491659 0x27125e4c1c3046d))))) (q (q (q (q (w 0x20c36949c58102 0x7bc1764bcb82ce 0x1f5e58187d685db 0x1af21f3c04307cd) (w 0x10f449c40438086 0xf9602083e48d7b 0x107a49cc813083d 0x1dfc20f4bcd8f96)) (q (w 0x29465288a6e979f 0x29d2537c59514e5 0x166c5a34a738b32 0x27ae53989ea94eb) (w 0xf2a4e9c03b13a5 0xd2425a43cb8b3a 0xf462ac83d08693 0xbb2173c2e71751))) (q (q (w 0x15645b742ed8b2e 0x2d1e2a58b4a896b 0x2daa5a5c3b916b5 0x113455f4b5b8682) (w 0x27de22689f6957f 0x1392531c4a514c5 0xdc55d44e5889a 0x18e601c86389577)) (q (w 0x2c3a224c44913c5 0xd2c46549e3889e 0x28062268a00961f 0x2cb25b5c3b91711) (w 0x29345a74b2d806a 0x16e622785b8969f 0x231244cca531131 0x11344dd48c5951e)))) (q (q (q (w 0x294e1dd8abe9377 0x26ea55fc04f1669 0x19c09849bb9482 0x164c53d4a4186aa) (w 0x83c51d45938b4a 0x25e60f389789477 0x28525b7c3430661 0x163c53d4b898a06)) (q (w 0x72c31b4ba98b3a 0x1540934bd183b2 0x2f560c2814697a7 0x1fe0d5807f02cd) (w 0x148a5ebc57506c9 0x18943e04bd98b1e 0xd94140886c97b7 0xe4413f836497bb))) (q (q (w 0x2f7e027812684ff 0x2f8630882b30c19 0x28325f1c1f1062d 0x7e44364bdd97ba) (w 0xe441b44be583d2 0x2fa61ca836497cf 0x2f740448099028d 0x58401582990886)) (q (w 0x18141d583b302ce 0x250c07987c109a2 0x18d433682228533 0x299c16683c317bb) (w 0x27c412389090a32 0xa6418b4beb80aa 0x21fc3e0429981e6 0x6644fb4bed8af6))))))) (q (q (q (q (q (q (w 0x175c2df84fd09ee 0xb5416689f697df 0x293c0c8861497e3 0x108c3db80bd09fa) (w 0x238c31b895f085e 0x34406e83bf0f5e 0xc345338b4517d6 0x1eb45f687c905fa)) (q (w 0x2f6c3de87b10dd2 0x1ec614c879103b6 0x2d145f5842b11c5 0x1eb43e482fd14ce) (w 0x76c5ed87bd0dd2 0xa663d882990f22 0xa642bd86050f81 0xc3214cc7b1097e))) (q (q (w 0x133450647b18f92 0x257e1c0832091c7 0x107a4aec05312b9 0x7b44394a4f8b56) (w 0xa7c2d288b897db 0xa7c21c84708b4b 0xebc1c98081019a 0x1d413b800b0c52)) (q (w 0x61405448b98012 0x1c4112836b17e7 0x2445c81e7139a 0x2fca038c2770016) (w 0x79c4e6836b0576 0xe4a112c2770016 0x150a15dc00b0102 0x27362b988b987c6)))) (q (q (q (w 0x23a445cc9011171 0x26c59f80cc91d3 0x273420f88e90872 0x169428e81bf0ac6) (w 0x89403a829f0536 0x9dc005800900e2 0xbdc4a740718576 0x8962cb8a4e80eb)) (q (w 0x1c228ec27706d5 0x1c613b800b05ba 0x23a60f785ab1255 0x1692038c0711345) (w 0x61415d800b05be 0xb7e13b836506d6 0x9dc00582dd12f5 0xca44e7492b8576))) (q (q (w 0x2a406281330276 0xca60c280c9056e 0x22e42b183590bf1 0x8940df83950962) (w 0x24ac194829f0536 0xd941b582bb05be 0x2c03880e70962 0x894150407184ee)) (q (w 0x18ac038432983de 0x25ec12981c480e3 0x94e13b855d03ce 0x158e240847d02cd) (w 0x2c45cc2dd0535 0x273613b83650576 0x1034203854f07cd 0x3140658563081b))))) (q (q (q (q (w 0x12b406482b70152 0xfec29e83e68193 0xfee17b8ace856f 0x211410c8103177d) (w 0x293e3e188270e6e 0x2124412890b1085 0x293e3b98a4f1062 0xdec4e788df072a)) (q (w 0x150c1c989c5071e 0x10e420f8573056e 0x2fb416f88ef081a 0xa7c4e681bf04a6) (w 0x2c1b581850192 0x9dc1b282bb0ac6 0xe4a15bc071095a 0x132c280440d818e))) (q (q (w 0xe4c0348a4e8ac7 0x13ac2b1837b071e 0xaec12982b7081a 0xd9416f836b030a) (w 0x2c5f688ef04ee 0xd941ca8071095a 0xb0c29e425384ee 0xebc12942b78a9e)) (q (w 0x614064829f056e 0x27340df82bb0016 0x9dc038836b06ca 0x326005894c80e3) (w 0x94e005827705b9 0x1efc4118b2f0e65 0x1ee215bc8410ff2 0x21dc464871f0532)))) (q (q (q (w 0x11bc4cc88d5056e 0x132c23d84eb0a02 0x132c0b380e701a2 0xe3c5f483930c5e) (w 0x94c14d85a5038e 0x9dc194807117da 0x14740c2892b0016 0x1c615d88ef0192)) (q (w 0xa6c2bd81c70a25 0x1c44d140c9853e 0xa66477877280e3 0x268a15bc22912f1) (w 0x6fc45c42bb8576 0xb0e15d800b04ee 0x18dc32a81051361 0x1a0c34287c10156))) (q (q (w 0x16fc1bb838f0726 0x17b4186860f003a 0x21440648b450be2 0x1e9c41d884917d2) (w 0x15ec38788150fd6 0x71c129829f0b4a 0x268c1bd82c3038a 0x23bc03882b70532)) (q (w 0xd740db814917da 0x9dc15d8329050e 0x3e44d840718016 0xd145ce40c98262) (w 0x94e59787f6820b 0x269a14cc2db07c5 0x184c2ef85dd02ee 0x1e6417b832310ba)))))) (q (q (q (q (q (w 0x5642bd85bb11a6 0x25ec14e88190f66 0xdac5f4837b071e 0x9dc0f389a305ca) (w 0x140c37b8447050e 0xaee1a588ba82b3 0x1dfa161c20f1739 0xaec3cc8159172a)) (q (w 0xb6e14488c882b3 0x1dfc044816701a2 0x177c4d1809d0832 0xecc26886050af6) (w 0x241a087b30756 0x98216fc2bb0f32 0xdec2ac83650386 0x117c2318ae90fde))) (q (q (w 0x177416382d30596 0x1f7c37b84470bbe 0x1dfc40281eb0b76 0x18142bd85a90c4e) (w 0xb7c26886191032 0x20642dd8159100e 0x257a0acc80b0c32 0x40c40042df85fe)) (q (w 0x147624f8800881b 0xc922b1c965048d 0xc422d2c30301f6 0x155445548b9869e) (w 0x115422b861691ab 0x24ae067832491df 0x17ca4a6c1db048d 0xd924afc5ff05f2)))) (q (q (q (w 0x83c2a14979871e 0x26660768a5692f7 0x269e0f681ff0d1d 0x13744708b1d09f1) (w 0x27361538246938b 0xe2a527c0f314ad 0x1232567c6f7088e 0x2efe26e8b1d863e)) (q (w 0xc04123801b0249 0xe1c1c48b65165a 0x111c1928327157e 0xa8a5f4c7df0dee) (w 0x2b925f9c1f50052 0x191c30a4bf5867a 0x13744004bf780b2 0x2fee4a7880097f3))) (q (q (w 0x59a5fec3471259 0x203a071c0e309a2 0x149a407c8170c4a 0x70c11a4bff890a) (w 0x300e28381bc9803 0x283a072c0e5061d 0x3a41874c05837e 0x30265598800980f)) (q (w 0x205a605c621102d 0x26e2606c57b0c0a 0x2d3411149b98202 0x30464cc8798981f) (w 0x114c22b81c30a85 0xbc4d682849827 0x10745328a570382 0x1be405380a5013a))))) (q (q (q (q (w 0x1ec260ac38f06ca 0x1a0c1bb4c1783b6 0x299c17e86371833 0x181451c857b100e) (w 0xa1c40b87df0dee 0x306e0a4881709a2 0x306c39381a701c5 0x5144d6800f0106)) (q (w 0xd7437c80a5013a 0x1e641c7836506ce 0xa42071c817182a 0x193403d86050af6) (w 0x35427d863708be 0x2b3c53184e10322 0x1f7c37b86a7009e 0x914157824b102e))) (q (q (w 0x302c40981d305a2 0x69c1db4a63901e 0x2ba260ec343159f 0x16ec10b85df0b0e) (w 0x13c5318c131016 0x20144e38c1d0e4e 0x5140a4862709a2 0x74c0db82450496)) (q (w 0x1dfc17a828505a2 0x9ac60a879901c6 0xe3c40c836706ca 0x27420e835d0c32) (w 0x1bdc22380a7014a 0x204c11d85d50fbe 0xc6440b880f1816 0x10bc05e861481c7)))) (q (q (q (w 0x299c5f58b4b0c6e 0xc3406e8c0d168a 0x28e440381db05fa 0x203c3ef86f7088e) (w 0x189c4028a3f09a2 0xbe41b68b330efe 0x205c20e841906de 0x38c3e583830632)) (q (w 0x28cc19842f5901e 0x48c42d80f913c6 0x1bdc51f81951316 0x28ce2ff880f0fbe) (w 0x28cc531c6271009 0x3445278b3314ee 0xbd43cc833914ae 0x1f2c20e84190a3a))) (q (q (w 0x205c30c881901c6 0x205a17acc0b1026 0x65c27d451d8c4e 0xdbc6084a3388d2) (w 0xbd439380e30f96 0x76c440880697d7 0xbe41b6877f061a 0x59a606cbf50f32)) (q (w 0xedc2688605052e 0x1dfc4008a0b06f6 0x1e64606836d01a2 0x189c0d3880517ea) (w 0x1c9c1a18beb1666 0x106430c881905ea 0x38c3e58817083a 0xa5e30c881881c7))))))))) (q (q (q (q (q (q (q (q (w 0x298a17ac619102d 0x17fc308880109ba 0x205c17a88190702 0x18e217ac0e30f66) (w 0x2fec17e804f0712 0x2c4c17b87df088e 0x2fae4aa89670026 0x2fac39389cf0261)) (q (w 0xec44b3804506ce 0x34416383ad076a 0x186440c880712aa 0x107420c82f5179a) (w 0x2fae07187b3102e 0xedc1b381a70289 0xebc0644bf5814a 0x2fd60688bf506f6))) (q (q (w 0x4ca606c0e3139d 0xecc1b38c0d095e 0x15042b38bf50756 0x245c10780451016) (w 0x8ec2ea8b1312ce 0x201c4aa80d103b6 0x107420c82f5179a 0x38c3d98c0b101e)) (q (w 0x18c4d64beb97d6 0x29404e81a70266 0x53427c409d8df2 0x27459986f982a2) (w 0x12bc40089c709ba 0x159c1b38365181a 0x189c40285d50a82 0x186440c895501a2)))) (q (q (q (w 0x1ecc6058813101e 0x2f344d18235100e 0x205c20e841905ea 0x27605380e30476) (w 0x13742f68ad50c25 0x2741bd880111c2 0x76c313880517d6 0x186440c8b251016)) (q (w 0x203c07187b3102e 0x306c599409d900e 0x27439380db01ba 0x106417a880712aa) (w 0x27607187b3083a 0x1dfc168897b1625 0x201c592880b013a 0x115c30c881908a6))) (q (q (w 0x205c07187b3101e 0x1fbc2318aec813b 0x20044e3854909ba 0x83c10c880b0a82) (w 0x206416881d3048a 0x38c3d9880f0c32 0x189c4028c0b1026 0x15024bdc817013a)) (q (w 0x2a342a481ef046a 0x2fe427b49ad814e 0x8ec4d687ef08c6 0x38c40786191032) (w 0x12fc2d48627100a 0x2744bd877f1472 0x17b4604409d902e 0x202c10c85bb0a66))))) (q (q (q (q (w 0x203c30c8819013a 0x189c40280e30f66 0x205c31389c7102e 0x223204ecc0b1026) (w 0x2704531497b869a 0x27061c08296935b 0x17bc18d831d17d1 0x38c3d9851d100a)) (q (w 0x20646058813135a 0x200218dc8170c32 0x1474402831f110a 0x20646058813135a) (w 0x38c40b87b30c32 0x26b42068324935b 0xc6e07187b30636 0x1c9c1a68ae50289))) (q (q (w 0x2941bd83670636 0x107420c82f5179a 0xd9a18dc09d0f32 0xc440a289a71766) (w 0x29420e834d15ca 0x17bc4708800934f 0xc6c4d3872717f6 0xbd45e686191032)) (q (w 0x2743cc851d100a 0x106440b80e30f66 0x18e4192409d883a 0x115c1ca861681c7) (w 0x107420c8bcd08aa 0x115c2a5853a85eb 0xc6e04e876508a6 0x3220cc09d0ec9)))) (q (q (q (w 0x106222ac31503d2 0xd041974457927e 0x1a3a4d6c4190ecb 0x20041ed87ef07a2) (w 0x201c20c845308a2 0x26b410788ff0a6e 0x115c40585bb125a 0x23bc40c84190682)) (q (w 0x270419043d1901e 0x2b02228c81705fe 0xbdc1b28799161e 0x1f2c4008103064a) (w 0x106420e872708a2 0x289a229c20f0f66 0x13ec234844910ce 0x271c3a384dd1316))) (q (q (w 0x201c0c581a7100a 0xc6c14389c90c4e 0x111c20e86a91582 0x106404e87df0dee) (w 0x1ecc1c38389101e 0x200440b86191032 0x269c3cc820f135e 0xf4422983650f66)) (q (w 0xaec5e1868e8637 0xc6c22887ca88a7 0xc6e1e887b3041e 0x114620c835508a5) (w 0x1dfc229c1a71391 0x10641b7836d0e8e 0x1c9a22bc4510f32 0xbfc4e0845717f6)))))) (q (q (q (q (q (w 0x115e1e887b3102e 0x1eca347c63f0d3d 0x2012206c727081a 0x200424f851d110a) (w 0xbd440c840d0e4e 0x1122206c3d108ae 0xe241c384fb0bf6 0x242c26e8ab31316)) (q (w 0x69c40289c70e8e 0x1bdc4e486270316 0x16ec40b84190fbe 0x5640a24747901e) (w 0x10744058747050a 0x27440780a7014a 0x201204ec8170832 0x2724313818b1732))) (q (q (w 0x304c3f782850936 0x200404e85410aa6 0x205c20c80a7083a 0x10341b38365101e) (w 0x115c3e582f51032 0x2761e887b30636 0x2daa052c68906ed 0x111c289851103a2)) (q (w 0x201c3f788f50dee 0x83c2a0854b0aa6 0x12fc2288799135e 0x112408184f70e4e) (w 0x16fc3d9810b0212 0x184c405838f091a 0x1f2c2f685fb0bfa 0x282c47084dd1216)))) (q (q (q (w 0x1f7c37b8805138e 0x2741bd88170832 0x276400851d101e 0xa5a053c46914c1) (w 0x178a04ec817013a 0x302c4094159816a 0x15441ad409d813a 0x13442668b32850b)) (q (w 0x1d542678a7a852f 0x13ea18dc29705eb 0x1e021adc4f9084a 0x1cfa1e8c81d0b52) (w 0x2122206c7c109a2 0x1066528878d0b3e 0x236220ec18b0245 0x133449c442581f2))) (q (q (w 0xa5c13d873a888f 0x16b45cb445189a2 0x115e26886050b32 0x59a20fc09d083d) (w 0x21414d8441005e 0x2a604e80a88883 0xbca1c9c09d0725 0x27446b42f3813a)) (q (w 0x150604e89868a3b 0xb72344c09d1395 0x2744a442dd813a 0x1c9e04e890e8def) (w 0x2d6a3a3c09d167d 0x274534477f813a 0x1c604e80708f33 0xca23d9c09d10dd))))) (q (q (q (q (w 0x2741124329813a 0x1f2e04e88ea844b 0x107a04ec09d1179 0x12e427347df87a6) (w 0x89429147ef89fa 0x26144c787589003 0x201e266841e900b 0x2bf2405c37b0659)) (q (w 0x5d4093480f82f2 0x16b42cc89389027 0xf3c24348178f16 0x21be1188a0e9033) (w 0x1d5245ec5ad083d 0x13345cb48d786de 0x23be5ab833691d7 0x107a485c7df0a49))) (q (q (w 0x243e45485950b4e 0x240a4a4c7cb0c09 0x16542934985897e 0x1dfc0208b9c930f) (w 0x10c29e477f8682 0x69409d40438a86 0x269e03480a8931f 0x4ea4c7c069131d)) (q (w 0x8c429f405d80ba 0x27062688b26935b 0x2a24e3c0690271 0x149a0d0c1af0342) (w 0x99a4e5c3d50406 0x1e62513c22f0f32 0x165c2934a51845e 0x298e01c8c0e94c3)))) (q (q (q (w 0x29a60f481f9116d 0x2a360f88205116d 0x27e256ac20f0489 0x65c5c6444b8896) (w 0x2b960ba848c93f3 0x1f42576c0cf0cb5 0x13744124b278dda 0x2d6e10288f2967f)) (q (w 0x12bc3f84b8d83e2 0xd9415c82369733 0x70c1b24237866e 0xf44d341c3866e) (w 0xdc01d8490934f 0x8de0e182369767 0x2f361dd8b870fc1 0x92a5c3c3db170d))) (q (q (w 0xae45e44be99676 0xd945f5c32f1793 0x19c0d2813097eb 0x2fe61a38330834b) (w 0x2fee0f481f90e01 0x1e3a604c4730f45 0x123a605c84b172a 0x125c2464c0d819e)) (q (w 0x2ec27d4c0f89ba 0x304e2168b4a9823 0x101260ac5551151 0x225a60dc3cd0aaa) (w 0x107a60fc35b10b2 0xf2e60a83cb0b1e 0x922487c549121d 0x2bec3a24c219676))))))) (q (q (q (q (q (q (w 0x122a611c74f0ea2 0x22da612c3db092a 0xf409b4c2781d6 0xf342ac840a9853) (w 0x992616c06d1857 0x996117854b168e 0x30be29985ed1459 0x4dc18a803f10bd)) (q (w 0x3b422a4c3181da 0x11566188061007a 0x7c43684c31868e 0x18242994c33840a) (w 0x2dc6084c358be6 0x14ec0df8aae9823 0x1a3c1ef4aaf8a7e 0xf5e01683d68d1f))) (q (q (w 0xc9a61bc5ed0a25 0xc4a61cc0370072 0x814378435386a6 0x7fc18b4c3b83e2) (w 0x30fe52f8058987b 0xc82620c0990111 0xa9c1558abd957a 0x311610c82de9887)) (q (w 0x2bb2623c21911fd 0x3a451b4aed8422 0x6160c28144946f 0x31264f18ae70c1d) (w 0x1d22617c5bb185d 0x11843204c4b91c2 0x11242e286a30d9a 0x1a8e3e5887e88c3)))) (q (q (q (w 0x6161b2818506d5 0x9ec30285ad1665 0x1812228c18508a2 0xd4a45ec807117a) (w 0x1254588435381da 0x79c436449589ba 0x11343094c4d83ea 0x6e4110444d889e)) (q (w 0x11561a884548373 0x1fea611cc230e91 0x152c2924c4f8aba 0xf9e29583e698a3) (w 0x314e0f3822904c5 0x2e5a57cc5bb15f1 0x14c31c4c558b22 0x3166351878e98af))) (q (q (w 0x1b4a62dc8791225 0x8141874c07980e 0x2b5c3698c5d81d2 0xc440748bb898bf) (w 0x10c428c4bb98626 0x13643084c618856 0x16b43024c638bfa 0x278c282857098cb)) (q (w 0xa722b8cae7112e 0x98a633c59904f6 0x2cec0934c69808a 0x1abe32486ae98d7) (w 0x2a22636c5a70c09 0x17bc5b24c6f8602 0x31be2268a8918de 0x23ca636c4d318d9))))) (q (q (q (q (w 0x148a638c75501de 0x28ec3074c7383e2 0x7b43684a3b85be 0x1b8a63ac75903fe) (w 0x31d40f981e903f2 0x30ce0fd8c3283e7 0x31d639c81f90db5 0x2e4a534ca690ee1)) (q (w 0x22241894c7783ae 0xef42984c798622 0x8143854c7b8776 0x7b445b4c7d83e2) (w 0xf642474c7f83fe 0x19c09d4c818a86 0x117622e84e49907 0x1442272c0550491))) (q (q (w 0x2a02642c3b9077a 0x169c5e74a819506 0x287650e81269507 0x4ca5e7c0e911e5) (w 0xc041914c8781f2 0x178c213846a9913 0xae46004c8b8bbe 0xf5e21e83d68573)) (q (w 0x164a21ec59b1751 0xd3407245938b46 0x1066286841881cb 0x54a2d1c1af1481) (w 0x152c45741538a8a 0x29061a88bc2915f 0x9b2225c03b0895 0x1c45e5426d8c02)))) (q (q (q (w 0x2a7e1de8a9e8c03 0x289a4f3c38713cd 0x113c2304a278682 0x11862db8bee889f) (w 0x307a226c44d1891 0x15fc1364a4d949a 0x26e624c89b884db 0x233a5d4c8bb18e9)) (q (w 0x23f419148cf8a96 0x2af20b8c17302e2 0xc8a0b9c5bf042a 0x2af60b5816f0bde) (w 0xc4c45d899f1111 0x1f9219dc33b0622 0x22261dc83bd0a2a 0x14d2339c6730d99))) (q (q (w 0xc52366c03b0072 0x1c5a4cfc0ed151a 0x5fc0894bc38d46 0x287c636841e8227) (w 0x176075805c9797 0x2c8a5f7c04d18ad 0x151449d8521135a 0x30062dd8530935b)) (q (w 0x242a40cc0eb1031 0x3d4385490b97b2 0x312607a86f0983f 0x23ca62bc0f50db5) (w 0x31c41894c7581ea 0x323e0788700991b 0x324601d803507ed 0x26aa649c0f102cd)))))) (q (q (q (q (q (w 0x40c4124c95841e 0x326626e8c24992f 0x1c0264dc5090a61 0x16742904c9d81ea) (w 0x327e07a88b68b3b 0x1cea650cac1066d 0xbfc4a7445188a2 0x329650f841e9947)) (q (w 0x1aca653c4d11795 0x944554ca983d6 0x102c20280c700de 0x1be2568557079a) (w 0x2b82205c87f0e95 0x126444148ab89ba 0x32ae13d81849107 0xc8c10e821b12ad))) (q (q (w 0x1c36b4cad8642 0x32c60388778995f 0x300a659ca9f0a29 0x15dc560427184e2) (w 0x1f8437d88969807 0x3be0778c3c996b 0x19da3ffc7ff1969 0x75c122467782da)) (q (w 0x15dc15e85d0996b 0x17464978604857b 0x2b02497cb6d0621 0x164441b4b6d97ae) (w 0x1eaa435ca6f10d6 0x1e22537c2f705f2 0x164653989eb0b22 0x2d224f5c2250a4d)))) (q (q (q (w 0x10f44244b4983c6 0x32e643e8838996f 0xeec1dc8bbb0fb9 0x16763ef859c9777) (w 0x20ba65dc4d50921 0x165c2914cbd8932 0x223e112888e997f 0xcba409c16d1025)) (q (w 0x5dc4d84cc18672 0x330e0df832e82ef 0x270c4118cbd0e65 0x51c0158c40997b) (w 0x30a2620c16102ce 0x2f0409b4c29807e 0x33160f98a649783 0x2b9a663c6210f15))) (q (q (w 0x332630686130552 0x332e2dd821910e1 0x112a65ac2d11969 0x3336246848b0216) (w 0x241a667c5d9122d 0x2d341104cd189ba 0x334e1408364969b 0x2f9a66ac3c9083d)) (q (w 0xa7a5f3c74704ea 0x2f5a66bc27b05ba 0x8844304cd98726 0x2bc432683890cde) (w 0x10bc2df80af00f6 0x1ee14885df0bca 0x25406783891361 0x2be33686710c6a))))) (q (q (q (q (w 0x26bc1928b1f14d5 0xb4c16580af0442 0x7417b837300f6 0x16d464d407b9192) (w 0xa463128730815f 0x2e0a217c0f302cd 0x137424845b595ae 0x1ab634a86ac8c9b)) (q (w 0x38a578c0f51879 0x1452071c2ff14fe 0xf7c2474b1f9826 0x84410c86350d36) (w 0x255406a80dd064a 0x2ef2609c103093e 0x14459a4c3d81b6 0x326e0e98244966b))) (q (q (w 0x92254ec5ff1539 0x33760298cdb85aa 0x337e2de82170a6d 0x19c20dcc23f0371) (w 0x8fe11183c50d2e 0x81e10381bf0085 0x32a246bc8d70f4d 0x22b42ac8c2d1222)) (q (w 0x3386081881c9953 0xc9419081750219 0x18d402683f6821b 0x257444b865108b6) (w 0xb3416a8654809b 0x7240ea886892bb 0xacc084804c8393 0x142c2848861064a)))) (q (q (q (w 0x25dc29b84df0be2 0x8641ed8c251296 0x133c1e48894809b 0x13f405d824a90c3) (w 0x27c2612c199009e 0x1a3a147c28d051e 0x1a3e246848b01fa 0x275a248c44b0921)) (q (w 0x39c0b349d793aa 0x339624b881e99c7 0x24b2673cbe702c5 0x20c6494ce98682) (w 0x7fc0f686f09927 0x1bc2675c3110f0e 0x301601780ed180a 0x295a61dcc3b0621))) (q (q (w 0x301619c8311180a 0xcee1b2833b17d5 0x2e9e2df8ba719d5 0xc4a5f5cc3b1069) (w 0x1f4a61dc6f101ea 0x7043a7836506e2 0x233418889430f0e 0x22343974c3b9876)) (q (w 0x210c313882a99db 0x33c6268874e99df 0x27fc16882d31699 0x141c07f861109b2) (w 0xc8c1908ba70bda 0x21142c287c90a26 0x1c1c3128619107e 0x30ec1bd88090fce)))))))) (q (q (q (q (q (q (q (w 0x33bc4218c050f76 0x33ac18881c719da 0x63409147c997d6 0x854594418d81fe) (w 0x123c1ef844b0d36 0x63449281250092 0x2f7a5a6c10314ee 0x189c4214ba78326)) (q (w 0x226e2ff889a97bf 0x1bc405480250199 0x2ab40a1815b062e 0x13dc0ca84590e9e) (w 0xa0430284bf09f2 0xd9c1b28bd704fe 0x1eec384889b0fa6 0xecc1d883ab180a))) (q (q (w 0x2f7c41584a51086 0xd3c420834d0e5e 0xe1c0b940258f92 0x178c2c3846082b7) (w 0x1e1c25f82d113fe 0xd945eb827b0c0a 0x56c22483ab1012 0x21041a6872f094a)) (q (w 0x1f241a5876d069e 0x13643838c050f76 0x1f9c4218625107e 0x20ac01284e10ad2) (w 0xb44353417397be 0x6540cc89dd027e 0x3ec1c085ff05fe 0xa0616f821111f6)))) (q (q (q (w 0x23143c381d718c1 0x287c2bd8599106a 0xa0427e84bf0c0a 0x56c22481730fa6) (w 0x20fc01284d909c2 0x1f9c38388430c4a 0x1eec1a5876d1012 0x2f7c41584a5180a)) (q (w 0xd34397834f1082 0x210a012c5690f92 0x9601288450c32 0x193c349898b06e9) (w 0x13d42db89dd16ca 0x17942ef846908be 0x1bc20b9c2d10d4e 0x1f241d589a301de))) (q (q (w 0x16dc05e813e81df 0x3ec10884d900ee 0xb7c44d842f0c1e 0xbfc53f838111f6) (w 0x1c1c3a780ef0fa6 0x21140ad83b31012 0x2f7c41588430c32 0xd2c3b6834d0e5e)) (q (w 0x1e1c60287bb0f92 0x226c27788c4827f 0x312418b442f94fe 0x268c302829508c3) (w 0x130421787d306ca 0x1e1c09f819510b6 0x20243f3870702e6 0x21140ad83070756))))) (q (q (q (q (w 0x20ac25288430c32 0x21041a6872f17be 0x1f241a5876d069e 0x4fe25f8c050f76) (w 0xd9414a89a308c1 0x29b20b9c7c90756 0xb4454585e508d2 0x36434981730f0e)) (q (w 0x1f9c383819510b6 0x20ac252815b1012 0x21041a6872f17be 0x1eec1a5876d069e) (w 0x18142fe85fb180a 0x1f4c1b3813d097e 0x1864422813f0bfe 0x5ce3e483ab1086))) (q (q (w 0x107c50a85a71069 0x5cc3a780ef0f0e 0x17b42ff86050fa6 0x1db401284bf027e) (w 0x186442287c90696 0x193c1ba413f9086 0x31bc27c8a6b032a 0x117c2db89dd13ee)) (q (w 0x1a9c2f285df08d2 0x20243f3870705a2 0x1864422815b060e 0x2f7c41584a51086) (w 0xd3c420834d0e5e 0x1eec3e4834b0eda 0x24f20b9c13f180a 0x28e410085a917fe)))) (q (q (q (w 0x11a42708571106a 0x216c4c584fd09f2 0x3bc135874f032a 0x20243f3870706ca) (w 0x1864422815b0756 0x2f7c41584a51086 0xd3c420834d0e5e 0x1eec3e4834b0eda)) (q (w 0x5cc3c3813f180a 0xa0422784fc81df 0x226c30784d90b6e 0x1f4c53f85ff0702) (w 0x1f9c383813f01de 0x1864422815b1012 0x2f7c41584a51086 0xd3c420834d0e5e))) (q (q (w 0x1eec3e4834b0eda 0x201c30240ef980a 0x210c077857b027f 0x7041b24025804a) (w 0x20fc312884281df 0xe3c60e4025804a 0xa061c78ce882e7 0x26ba14ac15517cd)) (q (w 0x2d24515442f8442 0x1b41aa826888c3 0x13d651c878689df 0x13d401283730f41) (w 0x30b227acbcb0e9e 0x4b44604571895e 0x13d4421412d8342 0x278c66485e289eb)))))) (q (q (q (q (q (w 0x130c27d89f9031e 0x118c5ae849509ba 0xdcc4a487868c9f 0x1bc642180250f42) (w 0x118630a8461112d 0x1c263788af70e9d 0x1e1c397c1df0f61 0x1d3c41a87090d46)) (q (w 0x943d084f50de2 0x1e84185876d9086 0x40c3dd47c9804a 0x33c560865b066e) (w 0x12341b28bd701f2 0x211447084dd06f6 0x1e1c1b687d30c32 0x141c43f86a3103e))) (q (q (w 0x1464289801d0bda 0x20d43f387070f92 0x1e8427a86f10e9e 0x13d6421876d004a) (w 0x339427a87091085 0xe3c5e4836489eb 0x188442046f1820a 0x179227ac84309ea)) (q (w 0x13d2383c46905aa 0x32ac20f470999e2 0xdcc1b787870fa6 0x943d087090292) (w 0x9642184f5099a 0x120e24184850275 0x13d634488f10341 0x44409889530659)))) (q (q (q (w 0xd0c1db82c70dee 0x1d3e2c2872e8e13 0xcba012c02519dd 0x19cc2e3476d9582) (w 0x1e1e0888b6e8ce7 0x1cc441082530f79 0x1e8625f88dc84a7 0x106020803f1451)) (q (w 0x2e023ddc5ad0d75 0x1bf2020c6eb0082 0x2c0038701092e 0x30a2375c7110c4e) (w 0x1c423e4c0ed069a 0x69c09947d38c32 0x248435d47e781ce 0x25c00384cd12da))) (q (q (w 0x18142cc87ba9013 0xdcc0e386e31012 0x10400580071192 0xecc09947bb8292) (w 0x1c443dd80d11852 0x226c377803d007e 0x27c04b80a10082 0x20243f386da9013)) (q (w 0x1b9c3e9871509ba 0x1c380803d007e 0xf63e486fd0016 0xfe07f81910245) (w 0x1c4430c88850e29 0x2c38ac0070e02 0x1bac37e81030dfa 0x104005803d195e))))) (q (q (q (q (w 0x1aec2cc8088807b 0x1bac38a46bb8886 0x10665780410206 0x31aa38ac0dd1585) (w 0x2c02047c98332 0x1f4e1a589428083 0x24523f3c20114c1 0x10437e480980aa)) (q (w 0x21fa40fc97b0083 0x69c2688ce30d76 0x291235dc097000e 0x1be45af84dd08c6) (w 0x1b6c1b786ef0f76 0x28404f80970d76 0x1bd400580070e02 0xf402086fd095e))) (q (q (w 0x1c44375881f0dce 0x9140598246807b 0xf431387108083 0x25e2958564807b) (w 0x9204fc5450049 0x14ac2af40a190ca 0x157e29585608a8b 0x9229dc53b0049)) (q (w 0x14f4012453f8a7e 0x150e2a180248a7b 0x1aa211cc52b0471 0x152401245618a56) (w 0x153e2a780248a93 0x922a9c5530049 0x152c01245518aa2 0x15362a680248a97)))) (q (q (q (w 0x922a3c5470049 0x173c012422f845e 0x17262e480248acb 0x922e6c5cd0049) (w 0x8c401245cb8b96 0x8a611480248463 0x92116c22d0049 0x244c01242338466)) (q (w 0x1aa648680248b9f 0x9235dca210049 0x289401246e79412 0x1bbe39380248dd7) (w 0x9237acab10049 0x2c6c01246fd9432 0x1c9e53a80248e23 0x923ddc93b0049))) (q (q (w 0x2814012481f9602 0xd261a480249057 0x9241acb470049 0xff4012483f9746) (w 0xade15b802487fb 0x2f220a9c1530049 0xa1401248418a56 0x210e4878024850b)) (q (w 0x92021c0430049 0x22bc0124845944e 0x221649f802490cb 0x92437c86f0049) (w 0x14e4012489b94a2 0x22be55780248a73 0x9211bc52b046d 0x14ac5fa426584ca))))))) (q (q (q (q (q (q (w 0x24362958c22918b 0x92487cc530049 0x316c012491398a2 0x233e46780249243) (w 0x9249dcbaf0049 0x2e3c012493f9902 0x26b64d6802492a7 0x924eeca3b0049)) (q (w 0x81c01249319262 0x81e29582bc804b 0x1bc215ec52b0675 0xf4386433b8a56) (w 0xf431088f2807b 0x34003c00b000e 0x3e44058af88017 0x177a006c3db15a2))) (q (q (w 0x36c565403d85a2 0x18a42fb882a8a57 0x13840b784f88de3 0x1c365ed87bc82df) (w 0x1cfa346c0370d19 0x492405c7ab1962 0x20ae53b805513ae 0x14924ebc3dd14b5)) (q (w 0x1c05449f98a8e 0xe4e00383928153 0x1472179c00705e5 0x1c2a0451d800e) (w 0x1a2600386888a83 0x1bda16ec00705b9 0x1c37746f7800e 0x28160038ac88ddf)))) (q (q (q (w 0x217a3a3c0070e8d 0x1c3cc485f800e 0x1ece00387b28f33 0x2dfa04ec0070139) (w 0x1c4224a09800e 0x68600381a0908b 0x227a44dc0071135 0x1c490489f800e)) (q (w 0x28660038c789243 0x2c8a4d6c0071359 0x1c43c4a21800e 0x28960038cd890f3) (w 0x339a513c00719ad 0x1c14a4a29800e 0x4b6003812c852b 0x1c2227ac00709e9))) (q (q (w 0x18644244007800e 0x28ee2d58a708e13 0x2892528c4cd14e1 0x22ac410407f80fe) (w 0x296e52589790f7a 0x77c4108c3711c1 0x29844bd87a294c3 0x16445258a5b0e62)) (q (w 0x2f5c1bd884910d6 0x296e425857b0aea 0x110c06889330ea1 0x77c2d788c906e6) (w 0x16462868591050e 0x25e41a184f50ed9 0x1e8c2c887bd071e 0x32822c8ca5112f6))))) (q (q (q (q (w 0xe3c106897916ae 0x208426e89070f7a 0x211c5258731094a 0x21ac2c88a730c42) (w 0x1c2442587d514b6 0x9dc03881848b23 0x296e2c888488edb 0x298612382890491)) (q (w 0x1c2a536c2ef1305 0x2cc5fb40e981d2 0x5d448b894d0552 0x86417b8325131a) (w 0x245e1b9874a8167 0x4440544a718f06 0x2ab61a3888494eb 0xedc1b381430139))) (q (q (w 0x23ec4d887cf06f6 0x2ac62dd8a9c955f 0x16ec1ed8b0b0019 0xeb419a809c9587) (w 0x2b2e1688c9a9593 0x2bde44280670a81 0x2842580c39306cd 0x8bc0508333008a)) (q (w 0x2c2e1f1853e9423 0x1f2c09f887f1955 0x21fc3a5836f0f9e 0x140c4af413f8f96) (w 0x4940c989568f97 0x25cc4d74b1b8252 0xcba4b9c3870b7e 0x20c2591c885192a)))) (q (q (q (w 0x7ac293413f827e 0x68409c4b478b4e 0x24ce073893296ff 0xdcc302874b0886) (w 0x2fc06389829703 0xe5c2a088db0342 0xd54113892d0f32 0x2e8e5c08782971f)) (q (w 0x2abc07380f90349 0x1f3c52a8a25034e 0xdcc1b686050e96 0x12bc65441a586aa) (w 0x29b42a0892c955f 0x2ebe1aa808b0e02 0x8bc4db802b1349 0x18644198ac30dde))) (q (q (w 0x1840988111013a 0x97a419c81b06aa 0x1dfc620812f0f32 0x1c045d788c3044e) (w 0xd5423d812d1066 0x21542ea84710fe6 0x2ebc09588c29067 0x121c4e080eb0e02)) (q (w 0x17541aa84711066 0x2e3c5ca85528257 0x32a440c88290e02 0x6943db812b095e) (w 0x1e0c5d1841f1496 0xe5c28e412b905e 0x14720d2c1a1035e 0x4ec1cbc0670a82)))))) (q (q (q (q (q (w 0xd5423b847f034a 0x215603381389067 0x245a4e0c5951149 0x1e0c0958b8f89a2) (w 0x77c2c285188257 0x16541b9840a9747 0xefc5d1840b9052 0x1f3a5d7c625105a)) (q (w 0x2ebc3c14bc986da 0x2e8c5254bdb8256 0xefc5ed87df1052 0x292a095c7830256) (w 0x1e0c41882191596 0xfac6064bdb827e 0x196c5d184930fe6 0x4c414813311be))) (q (q (w 0x92c5458595008a 0x206c0b0841f139e 0x13440d3887f1702 0x344525874b05a2) (w 0x1f8c3db88c906e6 0x1da40e981170dfe 0x1e0c4188b670256 0xb0c3e74b81827e)) (q (w 0x1e0c1a1836d1596 0x2f22095c12b0ed2 0x4ac52542c3871e 0x4fc4188b671702) (w 0x83c477820c8257 0xdb456587cf11df 0xcba161ca4b0586 0xe3c4bc887f16da)))) (q (q (q (w 0xd043c1836d0f9e 0x1e0c161876914e2 0x102e5ca840a8587 0x29c62ca854b0a41) (w 0x354283827300f5 0x1c5418689730a26 0x77c5d1858506da 0x102c5d78a711052)) (q (w 0x1bfc3f188030ad2 0x8ec3db82f70e56 0xfa42838b4a80f7 0x34406a896b0a26) (w 0x161446483bf003a 0x1cac37f81df1746 0x102e451896a84e7 0x169c2058c8f122d))) (q (q (w 0x9cc41483d3168e 0x1ec403841f0842 0x1ee3db8a551496 0x1bac4168ad30fe5) (w 0x1cac1e985a70e4e 0x25ac068895484e7 0xfa4609881a8817 0x1cac37f87e30816)) (q (w 0x20b2205c2f7105e 0x102c1df8ba30b42 0x201c20f82731052 0x1ec3b481d30f6e) (w 0x1086525883084e7 0x2e8c1df8b8f0815 0x1fca205c7830ed2 0x22a22d0c72b13e2))))) (q (q (q (q (w 0x16542d087278a92 0x1084168840b1052 0x1da40e98bdb04e6 0x4ac16187b700f6) (w 0x4fc3c18b671062 0x1c045fd8b9080f7 0x1ec3ce834b0576 0x4fe19e8c5c8257)) (q (w 0x206a139c59b0f75 0x1f3c17f8381129e 0x1edc52a83ab1346 0x327441888cd0672) (w 0x1ec3ce80ed0e56 0x332c5a6881a8587 0x1f8c401815b12ae 0xcf653b81b70dfe))) (q (q (w 0x71c4148b9310dd 0x3b419c8a6515ae 0x292c03d879d193a 0x102e16187831062) (w 0x34435389c30679 0x1cac64e80f30e96 0x295403d879d01da 0x1da44188a4b05a2)) (q (w 0x1edc16187830256 0x25ec3ce42c38816 0x25f42a1433d80f6 0x123c38083d903fe) (w 0xae40e0807b0f3a 0x40c47d87cf06ca 0x1edc2fa881b197a 0x1cac0958a5514ae)))) (q (q (q (w 0xc4c1d58317067a 0x1ec3ce82c31062 0x26ac5248244867b 0xcf410c8317038e) (w 0x295c3db8a551496 0x1e7409587690586 0x20ba03dc83100f6 0x224a03dc07b16ce)) (q (w 0x50c514412b90f2 0xb0e16e86f70526 0x15c216ec35512dd 0x153c2fc433d87ce) (w 0x154c03688448817 0x123e0d786ee8843 0x248a2a7c1af1905 0x81c30b45718ab2))) (q (q (w 0x16862a0832e840f 0x108c1e286ad08d5 0x1ab619c831488d7 0xa8613d85970541) (w 0x28237fc55b16c1 0xd3451b40a195ee 0x1cae1ec853e8e03 0x1d1a3a5c49d160d)) (q (w 0x19e23b4cc93178e 0x1e0e463891507d6 0x122a33bc67716c5 0xe044ee479d8896) (w 0x1f3e31088108f6f 0x24c2315c62b00f5 0x169c37547e383ee 0x12a6254807a8dd7)))))))))) (q (q (q (q (q (q (w 0x1ea313c62700f5 0x187c03d41ad835a 0x188e311807a8c3f 0x1ea264c4c900f5) (w 0x18b403d44ab8956 0x6a60d4807a8c5b 0x1ea265c4cb00f5 0x11b403d44c7898e)) (q (w 0x11be237807a88db 0x1ea27fc4ff00f5 0x6c403d44b38966 0x68e0d1807a8363) (w 0x1ea0d9c1b300f5 0x13b4274407b8a02 0x11c6276847089d3 0x12da23ac4ed08e9))) (q (q (w 0x13b40da44b789da 0x13b6276862e836b 0x29b2280c4af1031 0xd542a7462f835e) (w 0x6060c08b168a9f 0x2823f9c4a31669 0x5b455e40a186aa 0x20460b6819a9007)) (q (w 0x2a3a378c61b0de1 0x2036312880d11ea 0x2a523ffc4970ffd 0x1ffc313880d097e) (w 0x24c048808f0c4e 0x1f3c2098411081e 0xb2c2f1408f902a 0x118c1fc40918b7a)))) (q (q (q (w 0x3de0a480f68127 0x255a165c08f10e9 0x23c4ac440f811e 0x104e04789928823) (w 0x18523e7c08f13dd 0x23c3524615811e 0x1ffe04789da8d4b 0x25231ec08f0c79)) (q (w 0x23c3284095811e 0x195604786548ca3 0x1aaa320c08f0c81 0x23c34946ab811e) (w 0x18ee047863a8d27 0x105a319c08f0c65 0x23c44b4417811e 0x20560478a6a901b))) (q (q (w 0x67240cc08f1511 0x23c1be419d811e 0x206e04789fe86fb 0x2b3232cc08f0cb1) (w 0x23c55d4829811e 0x1b2604786c8905b 0x2ba231cc08f0c71 0x23c5b2482f811e)) (q (w 0x21160478b6a9063 0x219a43ac08f11d9 0x23c5964867811e 0x66e047819a9127) (w 0x2a7a1c5c08f0715 0x23c5734897811e 0x22a60478bee9147 0x32ca476c08f1959))))) (q (q (q (q (w 0x23c4344915811e 0x72604781c890d3 0x38a48bc08f1991 0x23c40840e3811e) (w 0x248e0478a349023 0x298a4a7c08f12b9 0x23c0264957811e 0x11860478460809b)) (q (w 0x193a415c08f1055 0x23c059464f811e 0x23e0478b1a8167 0x14ea4acc36f0e2d) (w 0x16143dc495d8b66 0x10a403e496b8ef2 0x194c1e240118022 0x10a607688d280fb))) (q (q (w 0x21b24b7cab700b5 0x16fc227497d8a02 0x13ec2ef8c370cee 0x137416881d71552) (w 0x186415d87c30eba 0x21b439f819510b2 0x1ba43d680f501e6 0x11a44f949938926)) (q (w 0x112c00b801905a6 0x19dc283848b0d1e 0x30dc289851917c2 0x25a43ae401989ba) (w 0x640e3867783ae 0x1ba43d686190f86 0x270e143896b0f72 0x220c4edc6190f85)))) (q (q (q (w 0x277625f840d032a 0x270a4f7c72f0f21 0x1ed44f783e91326 0x124c257871f0952) (w 0x1f043dc828712d6 0x1a5634a86a49327 0x13744ed49c3878a 0x1464283801d0d1e)) (q (w 0x25ac37487ad0a26 0x34457f87b9050e 0x1a3a4edc3e90f82 0x186428387c309ba) (w 0x1e440ef80dd0a26 0x12dc1f487c113b6 0x25ac2fa86e90f5a 0x45c24987b9050e))) (q (q (w 0x31b450f8a0c93b7 0x71c33b87b893e7 0x12dc4ed89928cef 0x45c2fa84870f6a) (w 0x24d406c8b589327 0xaec4c5875d0c66 0x3d430c886d0f86 0x1eb451589ef10b6)) (q (w 0x1ee4143896b094a 0x1ee428c80d1032a 0x21b24edc28712d6 0x1e443ae80f50576) (w 0x1ee44ed81df03ae 0x77c33b879093b7 0x27743da46778f72 0x242428c83bf1326)))))) (w 0x19dc3dc828712d6 0x4c9c9db0cef 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,57430728719236570228621353),(5,1327236),(6,3732416503301393303152128940499017),(8,9887819639268466335753),(12,778592301264874484244190552412629436460399637878567763974),(18,71939498793110549451530342),(30,508967238280519721),(31,3579064697305511960596),(32,22542538801169),(33,130853226463334),(37,3246955748884884955141),(38,2089328376143321511229624991162374),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(46,7969822190145161535621),(47,8560118005452407709829),(53,70125113957525223174881425),(55,9187509983536232071320),(56,102815948365981),(57,900812294115631236),(58,391847256133115929),(61,8191345279406278180960),(62,1769956439830863876),(63,71637525772776154986610821),(71,14622846728855223835016471802762297348),(72,508963388110790701),(73,4169401058205624729608),(74,1823983139865886726),(75,9150666052577034305639),(78,11879653534),(79,132506789388390),(80,8892154899028178575462),(82,224854020554780),(83,4169401060405654298641),(84,11678236816),(87,62129588461638),(89,17115859147380751025003334500870045700),(94,4169401032363879833612),(97,900812295256481924),(100,455610297135174820400791478325),(108,3246811622151735681029),(113,1338785127389888688170238537236484),(114,99516809453721),(116,8855252395983849562224),(119,104466155348131),(123,810731505810702365),(130,136901748514982),(134,84023517550922875531362322),(135,5638727773255976118991888419274760),(137,10805772439),(138,12215107735),(149,127558718529717),(150,977381735796056217),(159,1031424932129742981),(160,46857153055948558150017808277369405452),(169,1085493417767968870),(172,508967234253758473),(173,572019278774394921),(183,4686022487209253994527),(184,571991241227755547),(185,842273747444670617),(187,427876053152079903),(192,101167351996575),(194,12550750364),(196,101167352037535),(198,3246874671996763054100),(205,13903864545800483934175238),(206,29015916919841163728519174),(208,11678261401),(209,10805829728),(210,100616656658585),(212,88521223381088),(214,10805813344),(216,10805780576),(217,10805715040),(218,5940563246247708852321),(220,10847144907794593128457),(225,855786745819848854),(228,2150158270166174178968100162125830),(249,99516875636776),(259,9408920463560983011431),(262,12550856858),(271,10846928735012546469922),(272,10847144907794660253730),(273,10847144912193109418018),(274,15906676909),(276,92919941062758),(278,96218610196582),(279,100616656707686),(280,100616522457190),(281,100617059360870),(282,819750800968704162),(283,7010605021756537356391),(284,819750800901554279),(287,2068993968221652408009572623859716),(297,8855337975371818467431),(306,8449433037409784758374),(310,4169446102449913290797),(311,91811972677640),(312,49515893028487522547644576202355933219),(313,1139543212245155942),(319,15772115119),(320,102816619503779),(322,136900540309606),(327,490932494578032665),(328,139098422378520),(330,842268248879898773),(331,139103926198300),(332,136904768544952),(336,8671001141774105477260),(347,842268249416818790),(348,100067035119783),(349,12148088995),(350,7010605022307300057191),(351,3578997135614587117588),(353,990894734238392477),(357,21762362033678585266511876),(365,247727119852216340),(366,8560194570494699421849),(367,69822948237350),(371,6789181034780523896965),(374,1058471818326024355),(377,16174686366),(378,138554170384412),(382,454892702174224403),(384,14499438109751106387972),(386,67076987772963),(397,15705284636),(404,1031419433833488524),(410,7010591510957521100953),(413,1121499123834749031),(414,1031434826929086567),(415,1121523865061089461),(420,136901479964774),(425,16711590041),(429,436900846807654432),(446,14610105065593773359110),(449,69826572148783),(453,19042721724462630468452358),(457,12819325072),(459,100616656593033),(464,842274297670394025),(482,1459208065542299652),(483,1459221259950268420),(485,16175112393),(488,1139541004564217900),(491,125357748953229),(494,179226167279687),(495,179227241021511),(496,179227241136199),(497,1638599),(498,128106528039079),(499,1630311),(504,36573585112554985096347657),(506,3246955758233149841433),(509,463901001746030614),(510,1071976021816033382),(517,1121515067961442406),(518,121508249124892),(519,163424709612943488351884935172),(520,31133492715769044853112836),(521,311995044378870931555342336006),(523,1824016129241743426),(524,130307496738860),(526,725127920196173844),(527,1917132),(528,905324141758062694),(530,102816686727191),(532,99517413482649),(535,727939572995847766944275300386),(538,1080978822957408400),(542,16175177957),(544,61963942288379895728021637),(547,1139547060871864440),(548,2292174757820739162940200003551238),(549,3763460089245669244944),(550,21103786568222931218296436754846187526),(551,18445188629502782599727253331441336326),(552,1139513520531275804),(553,855779048298881177),(554,118759403888793),(555,1144053405184139390),(558,172882219891447854267765631997889447329798),(560,153824413177316021212194034775603890225158),(565,3542139693309100163076),(566,132505178546272),(567,114912455172192),(568,1080978823225868385),(569,60452932380617276169920564),(570,1080978823225409633),(572,129757943210201),(577,8154348190872022229128),(583,100616119722086),(584,2069038538899434124009431923605520),(586,4685981954812607651913),(596,14564270176),(597,14563876960),(601,119310501748832),(602,125907571744937),(603,1117012018022514785),(611,14832738400),(612,16980353120),(613,14832345184),(621,3579082731499056005151),(626,328789163828887577),(627,12913288357382577635358),(628,14966571105),(629,17047478430),(630,1144052860462170209),(631,8560194570494699405465),(634,102816619536537),(639,14832771168),(640,120959769190533),(654,855784545856987280),(661,3579064696205866115094),(668,828762947690086502),(669,130857454583910),(670,130857454321766),(671,127556637737062),(672,12819292304),(673,130855172620390),(674,9150666052578913615975),(675,136904835899494),(676,128108474212454),(677,128108473950310),(678,132506788896870),(679,972870438513442961),(680,136904835407974),(681,128106594902118),(686,136902688047273),(687,9150666052578913353831),(688,100067035111527),(689,7010586989207562256392),(690,131407411535974),(696,1031434826929176709),(712,1139542663025786938),(713,16175177901),(718,1085496168627871949),(720,101167352037520),(721,761192459732680849),(722,30239120105491),(730,8449437547606414893080),(732,153826074712310752356334116195437035700228),(738,13503521126143666995246),(739,13503584176538450182190),(740,132507192090726),(741,132507191599206),(742,140203773485158),(743,125907571605606),(744,9335043405925735178388),(745,1144046262788374702),(755,10872717379),(768,628940037776913478527738871934),(778,1783450743219552262),(783,2089056),(785,16980516960),(787,2072672),(789,2039904),(790,1974368),(791,936841641494454412),(792,14351864145614343290884),(793,1751958535203815490),(794,14499438098204019703812),(795,14647012050793696116740),(796,163424709428498568361369796612),(797,1806001730732261442),(798,1751925545827958790),(799,15089733908562725355524),(800,1841997538375368710),(803,3252489),(804,3350793),(806,4685909892270431715350),(807,2576145823432338784248462668177414),(808,1765436344710070278),(809,3219781),(810,1805968741356404742),(811,3219805),(812,2231320101671632279791634856673286),(813,163418362088262686699541282820),(816,3252503),(818,3350807),(820,69822948040727),(823,3252519),(825,10884146518071693852718),(826,3219755),(827,42041460206742506081264745522947006489),(828,463926291654434857),(830,14905473641656705450000),(831,3350833),(832,3219821),(836,842273747243368601),(838,212945636025510547506212257796),(839,16949563710664164343975340509948329988),(841,1769972933713297474),(842,1463728159052103746),(843,3318085),(846,3252551),(848,1085496718383685828),(849,16979959965),(850,1783483732595408962),(851,216197523877076997),(852,1062975417483550822),(853,1837526928123854914),(854,100617461989524),(855,2760969),(857,13355991172),(861,8781695070277611102244),(862,108312365498509),(868,38083487868848175575072774),(870,6913015815),(871,109962035494984),(872,92369849450536),(873,139648849444990),(875,89070643478552),(877,89070911914012),(879,125355198283876),(881,94568872706092),(883,1121526064956604518),(885,1139536613565079654),(886,837725059920863261),(887,100615582777446),(888,1121524964639948902),(890,8560181062994285052006),(891,11879686302),(892,436900846807261205),(894,70122383560138450300239959),(895,72845197051658138817953945),(896,99517413400709),(898,10872717398),(899,508966138030661649),(900,17114726512),(901,131952268050544),(902,12214730806),(904,1121522215793655910),(906,454892702778204165),(915,129757741654118),(917,127554489729095),(919,486444288650354708),(931,11678261405),(933,3800421136337113128968),(935,508962286787207188),(946,104465886945446),(948,8117423179177351422085),(950,12550774947),(959,102816619503773),(961,3800484182882397790244),(963,104465886863513),(972,824256049930616985),(974,252568181017997329590995107856),(976,1031443075413737565),(984,486444288650280980),(985,584363315882702822325299183773),(987,8559861274430962884663),(989,1085497267937640550),(996,3579091737044815364113),(997,572013784303362101),(999,14622846728855224093293410681459212292),(1001,12148088989),(1003,12483231802),(1007,15705350341),(1009,1062975417752035430),(1011,1058471819668267181),(1015,7099155351487940967603626408411166),(1017,436889297707253777),(1023,163424709428498565612926271492),(1024,127558718169252),(1025,69822679621663),(1026,1026915284315185189),(1027,16980459741),(1028,3800358072196287201305),(1029,6715348961458999623708),(1030,262470491963644309505084358662),(1031,34155733468820477449601055),(1032,19042278908019373257129990),(1033,396351403905458184),(1034,14462819345579271913478),(1035,1139547061072363564),(1036,163426825565241273669977767940),(1037,21103786612795120378584834491535310854),(1039,855784545454309478),(1044,18777434771307309832073100795773583364),(1045,14622988732959850749964353413442600964),(1046,215421515808933400127878594564),(1047,21103786600415719469222205375257903110),(1048,970583378695953333385852747782),(1049,121508317175961),(1050,1031417234541813862),(1055,1031433177661751398),(1056,94019519832167),(1057,139103590490214),(1058,262473817026188621641226010630),(1065,83571004678233),(1066,65288783422205408773849233),(1067,109959283744857),(1068,3579078226250094084125),(1069,4169401058205892870173),(1070,508963389318815791),(1071,12148088997),(1072,112713432015001),(1073,495452588020785193),(1074,1031432078418583654),(1075,14811038588914364519153670),(1076,262470491963644302907209203716),(1077,139104126632036),(1078,100066430844982),(1079,828762947690102886),(1080,495452587550883862),(1081,12148048029),(1082,119688342056245257128394802),(1083,109961364316249),(1084,15369412773),(1085,495452590436704297),(1086,1139547061073256568),(1087,16980476061),(1088,139103590260893),(1089,4685909894469454659609),(1090,855785096552456294),(1091,129757741818020),(1092,15301369892),(1093,129757741351045),(1094,12349513881),(1095,125905692557461),(1096,136904768422041),(1097,163424709797464981081071755273),(1098,990902432094724249),(1099,30529029805961730265759748),(1100,2292179711394543328832672076382214),(1101,824256049930510438),(1102,14966554779),(1103,15369412756),(1104,12080578612),(1105,314473947251642101741538902022),(1106,129757741654185),(1107,102265454100538),(1108,180759195041015678651917811721),(1109,572010484828921881),(1110,125907571646628),(1111,8560181062994285076582),(1112,1121522214787023001),(1113,98966919217204),(1114,97318121373740),(1115,136350314561656),(1116,16711590052),(1117,101167217844387),(1118,16980459693),(1119,1044935730609332360),(1120,100617059377302),(1121,828762948092846230),(1122,7010605022307299950695),(1123,56631627382820),(1124,30240126828564),(1125,101167217877161),(1126,101167217877155),(1127,1139536611417333862),(1128,1139538264442970285),(1129,99517413482644),(1130,132506520723620),(1131,138550545973307),(1132,102816686727318),(1133,8560118009301034098824),(1134,1031445275444060308),(1135,7416311779893550694536),(1136,572024229395619902),(1137,1139539363417735222),(1138,810717758425391156),(1139,217894071489105704831718440980),(1140,125907840114851),(1141,1144053409278304382),(1142,255035597656455968619560566788),(1143,855786745819758631),(1144,102816619552941),(1145,16912760964),(1146,16980344941),(1147,572019282331623504),(1148,12148048025),(1149,69822948237334),(1150,69825297104947),(1151,60480052568102),(1152,1144046262788399291),(1153,4464621025928092917792),(1154,508966138030718993),(1155,423386749323370521),(1156,59380540940324),(1157,132506722279588),(1158,72542928577138602074185756),(1159,70124191570778093102628966),(1160,127558718136453),(1161,1031432078150107238),(1162,250091091570799508456984330244),(1163,2576138394884965890809283632824326),(1164,3691397127),(1165,1143983578275848215),(1166,463904850171019305),(1167,4169401049959085973529),(1168,125907571744870),(1169,14610330273066020192322),(1170,4464440851152175808532),(1171,12483518615),(1172,32439284391977),(1173,247725469846380563),(1174,855785096552456355),(1175,1144015472569950334),(1176,1062975417483559014),(1177,120956816400524),(1178,3246955742287815188500),(1179,3578997135614385790996),(1180,136355146989688),(1181,1031433178601300070),(1182,125906229502100),(1183,8781397832704889380886),(1184,14966800539),(1185,12349513885),(1186,572019281996062790),(1187,4169401060404647690265),(1188,16980345005),(1189,463924643527991334),(1190,454892702174330888),(1191,14794797680813739851782),(1192,9371972879432282349605),(1193,1071984266005733478),(1194,454893802491289620),(1195,30829600855720030204313616),(1196,702645108713365528),(1197,671084725137514504),(1198,127556637286502),(1199,69825565515829),(1200,30240126844950),(1201,16979435613),(1202,104465886789671),(1203,454892702644117512),(1204,99517145055380),(1205,8412535047309321150518),(1206,995381289220677764),(1207,22972247214594934089785348),(1208,3247018800378709966856),(1209,4685981960857438298159),(1210,8117346601489669456017),(1211,436899197540294726),(1212,12550856874),(1213,1482905),(1214,8117472716023735197750),(1215,139100301541428),(1216,508966138030923824),(1217,62870636635070971071570060),(1218,8154005878263450771488),(1219,1139539913710534820),(1220,12550750271),(1221,4685909893919765954589),(1222,463904850171043881),(1223,65289410679056260041703569),(1224,508967237542289425),(1225,42041460206734345536762360362522877977),(1226,7969714099905477402633),(1227,4685981958109665878057),(1228,12282405017),(1229,104466155290780),(1230,129205368479917),(1231,9150616486041823158392),(1232,1058441031329284259),(1233,104466155413667),(1234,6789163018732612755589),(1235,905319193217540233),(1236,391843407506751513),(1237,572019281996062758),(1238,8892393618947433750630),(1239,34088551882790),(1240,34088551882774),(1241,8412471988114417819676),(1242,55617303037778584380014728),(1243,62870636635070970534658181),(1244,436896994691325960),(1245,172883715272957970601425144716768766377988),(1246,14647012061241271173124),(1247,7379517368187006689334),(1248,1139539913710575785),(1249,32039854976034099578814468),(1250,455615131879105472055818780759),(1251,65289410679057909309161617),(1252,855779048298905753),(1253,129757741424773),(1254,220702223016165384),(1255,12215083159),(1256,16711590036),(1257,3763523139640452431888),(1258,247722721268752392),(1259,12027741054104078958627),(1260,508966136889843753),(1263,130299711848496),(1264,2150098839976533167854894152990724),(1265,2576145827663652890332513010057222),(1266,1116983428169965688),(1267,571987392601645097),(1268,508929300297359377),(1269,125907236135076),(1270,184668477859241989),(1271,55012766106776451605176340),(1272,328789163828871193),(1273,9335083946570195116086),(1274,3579064689608527872017),(1275,2576128492272046993798200480104454),(1276,1121522214451314790),(1277,572024230469492798),(1278,896264709727658052),(1280,2576128492272047016320048250077190),(1281,131399223705648),(1282,15369347237),(1283,572019281995743291),(1284,12148031637),(1285,572010484828979259),(1287,101167352037528),(1288,4888516331729359854560098967035924),(1289,455617249491385008288717545480),(1290,486444291670253609),(1291,1139541013222031412),(1292,12349513890),(1293,48380189507591),(1294,57430728336364073327468552),(1295,139103993372892),(1296,13221798050),(1297,572019282331623472),(1298,130307900006544),(1299,8707921651519288746124),(1301,62129588445220),(1302,572024230469492830),(1303,224307217875015),(1304,138550613155884),(1305,4169401061505165926417),(1307,828761848849571973),(1308,139103590645933),(1309,8855504637150501380208),(1310,128656552034344),(1311,69825498406943),(1312,99517144965253),(1313,139654956302448),(1314,16979574896),(1315,97309530832932),(1318,1182071540700702368564615520339482680095801350),(1319,12282405021),(1320,1139542662825353328),(1321,38387305919409498479984711),(1322,16979574880),(1323,12282405012),(1324,48380659310599),(1325,131957301051450),(1326,328785315336847385),(1327,26391030841349),(1328,24741763399688),(1330,12282405028),(1331,59380406231075),(1332,1116992224464142376),(1335,102266795630643),(1337,139104127131760),(1338,824254399589310608),(1339,3246811620502199762961),(1340,202684525636100104),(1341,16913350860),(1342,140200082071718),(1343,32439284260889),(1344,88859811120687052333850632),(1345,9335119983066949713964),(1346,454889953395154949),(1347,2028404384168011847711556643110916),(1349,247724370804678691),(1350,1117018613817319544),(1352,12214222855),(1353,1512804170622910521365),(1355,125906229436460),(1356,3579064697305511960584),(1357,3246847647099859902472),(1358,69826370822199),(1360,59380809375812),(1361,277332120402588647808542720049),(1362,61026049794084),(1363,436899747295649815),(1364,58830650449961),(1365,67077659254834),(1366,855784545856987238),(1367,125907571646617),(1368,572019281995718711),(1369,572024230268117079),(1370,391847256132993049),(1372,4169428086949006385193),(1375,3579064689608527888401),(1376,128654404575399),(1377,455617247499249268558494621769),(1378,215510050996295),(1379,212947450041573385342862540804),(1380,6789226075175045611673),(1381,508935897971236902),(1383,855785096082595993),(1384,463919145969852438),(1385,4169292948172920094745),(1386,91812442480676),(1387,125906430894243),(1388,4685909894469522219088),(1389,508967237542551600),(1390,486445391383273513),(1391,3578997142212260896793),(1392,436900846740365337),(1393,69826371108955),(1394,423386749323436063),(1397,1139472834373484592),(1398,10967246599276628074597917686899982340),(1399,6789194545579271716903),(1400,12148121733),(1401,495452589698654246),(1402,238717171549937672),(1404,572019281995808830),(1405,4685981958111478079561),(1406,4169401061505166286880),(1408,12550619280),(1409,16711630906),(1410,12349513765),(1411,3800425643785501351944),(1412,34155954829757059216777233),(1413,127556771954790),(1414,4685981960860659884105),(1415,12148121769),(1416,4169401061505434845257),(1417,454892702644117542),(1418,119990389043694981643026436),(1420,101167352037399),(1422,3468384250457588424743),(1423,2211032740307306796879088460021764),(1424,972878685119127702),(1425,57430765657765659978637413),(1426,4685981958111746252841),(1427,1026922973514604573),(1428,118779396995073917778444292),(1429,982944339723124794798035222532),(1431,463918595274367001),(1432,12349513749),(1433,128656551936028),(1435,900816142943199364),(1436,463922444571959369),(1437,436900846807162889),(1438,62129654865929),(1439,138546988720223),(1440,139100704079930),(1441,139104395829405),(1442,486444289657053225),(1444,119989614136321549866778630),(1445,22972247214591635689095172),(1447,980477830959744093445263982598),(1448,7969822189595405746312),(1449,65288746528717261757423752),(1450,6862963476685583589434),(1451,10403119255),(1453,1135033012326801570),(1454,4685909893919766347805),(1455,436897547735506965),(1460,2039920),(1463,104465886814358),(1464,4686022496006085288023),(1465,138550008307765),(1466,138550546104379),(1467,102816686727320),(1468,70124486732196270763475077),(1469,8560118009301034123397),(1470,127558718095469),(1471,7969822197841742971016),(1473,815240603197677592),(1474,138550613188773),(1475,4685936918816065511497),(1476,486445391383207977),(1477,463926292795432998),(1478,138553834512549),(1480,101167217803397),(1482,508963389520125997),(1483,139653681873022),(1484,119307279974472),(1485,810737003905851444),(1486,102816686727334),(1487,130299712094288),(1488,50779570405772536815624232),(1489,508962287793905709),(1490,16980475997),(1491,3246811620502199779345),(1492,55617266184826682098384924),(1493,74958086829595815662329929),(1494,9335083922380335382668),(1496,1117018613012013176),(1497,51682952798215),(1498,454917443333562373),(1499,65288783480757152201777297),(1500,9371774751293301792894),(1501,900782054391349315),(1502,3579060193705750372372),(1503,38386973837479376142655527),(1504,7969822202239789465736),(1505,1139505823681314840),(1506,7969822186296669536289),(1509,139103590645917),(1510,69825498644547),(1511,1135006622772568213),(1512,119988322805682997972582406),(1513,3246955742287815188502),(1514,12819316891),(1515,130307900031163),(1516,1085496718383685796),(1518,2068969203979851894350259825983492),(1520,69827176415279),(1521,125906229420180),(1522,819754649326493750),(1524,29319919509883773121757201),(1526,99517413482653),(1528,21103786607843360405955800021114101766),(1529,8707655931444423991429),(1532,855784545856987286),(1534,855784545857069209),(1536,572019281996038214),(1537,131403183644839),(1539,76773578762589781089263742),(1540,72542928685224993131077684),(1541,76775644757372745231933493),(1543,572023679639805974),(1544,436900846807425041),(1546,132506990715081),(1547,486444288650321940),(1548,217707194974236),(1549,8892362086603887812806),(1551,1080963427244089456),(1552,29319919509883773121773585),(1554,29319845722903629657219089),(1555,1116981778298609784),(1557,8449581673792694198408),(1559,572019281996005414),(1560,972878136974057625),(1561,125906229436456),(1562,4685936919364143300646),(1563,67627213692964),(1564,4161200135),(1566,3579060193707361017881),(1567,653654103178505948025053118473),(1569,571991241227903023),(1570,572013781484757033),(1571,495452590638030889),(1573,5755956175226775519260),(1574,819750251279982646),(1575,1135044007644438600),(1578,9372085532657234575486),(1579,815240603466113052),(1580,1144053404110143532),(1582,1031425481885556869),(1583,9371977414926337777790),(1584,55531578957860),(1585,69825498669118),(1586,139102986543277),(1587,9335110950025614958756),(1588,8560081976655523119113),(1590,139103590523037),(1592,1135006622772535324),(1593,1062977070777671843),(1594,138550613131413),(1595,508963389520060457),(1597,7382818883),(1598,1080989816798355568),(1599,1116992225001382008),(1602,7248584771),(1603,7969714099905478328343),(1604,118779397026608461018873860),(1605,101553938307238249435103248),(1606,1135008273315151900),(1608,48383880929287),(1609,990887036516016261),(1611,138542156292119),(1612,572013784035156041),(1615,1116992224263053432),(1617,391847256401567769),(1618,139103590645964),(1619,16980418717),(1626,508962286250303526),(1627,138554371776624),(1628,1139547061072363620),(1629,1004351101254287382),(1631,1058473471150235812),(1632,104465887043750),(1633,855785096552423587),(1634,100617461006376),(1635,139099764621356),(1638,252568181017997329591599218704),(1639,34156250072246625629446180),(1640,4685909892270431592473),(1641,129205368479907),(1642,15705120965),(1645,508929300431511560),(1646,508946892819054609),(1647,508963387439702057),(1648,1026875694313054231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc06880f313dd 0x1ee44b589930e7e 0x2fc12f4677850e 0x1cfc20689f292d7) (w 0x10363c883730cee 0x264e5a18c5510fd 0xc524edca4510a1 0x28824eec0ed10f2)) (q (w 0x1a842c785790382 0x17122c7c5c917b2 0xb3c20745c98d8e 0x13944ea81d50592) (w 0xb3e10c80551012 0x1ac626286330d61 0x68e0d181b30151 0x11aa0d9c3e30a75))) (q (q (w 0x179459e801707de 0x75c168824b0a32 0x194c418446b8b0a 0x11a400b85ed078a) (w 0x285428c846308be 0x11ac0ad85e50496 0x194e16881d70b0a 0x171c1e286970d95)) (q (w 0x1464231845f002e 0x177c1258aa51552 0x75c2c2846b0bca 0x27be55c883185a2) (w 0x150a0c3c18709d1 0x2e1a4f9c20f07b2 0xe4c1b249ff8936 0xb54023824a941b)))) (q (q (q (w 0x27dc2c1881a808f 0x24ba40dc4e109b2 0x20d42e7492f8696 0x178c14685dc906b) (w 0x28d64758a389453 0xc92524cc3d104d 0x265617b894d132a 0x24f2525c04f19b5)) (q (w 0x181447587e7090a 0x7744f644858b52 0x1f9e5a5851483bb 0x85412282cd13b5) (w 0x27b62678b96927b 0x1d1c1c887690da5 0xe464f680710c02 0x9d421c80cd0151))) (q (q (w 0xbc22080230546 0x2140b181430da6 0xe4414a8b9700e2 0x2142066c9ed0586) (w 0x1b4c0418a270b32 0x1af2066c071019a 0xa8414e852705d2 0x4ea14ac27b0b2e)) (q (w 0x84431a42a18342 0xc04644832101f6 0x103c34e89d68587 0xe4608180ff0c2a) (w 0x11060ec80dd1191 0x18061a0822f1739 0x1af63c889430e7d 0x1da636d81ff1721))))) (q (q (q (q (w 0x312a35cc63b0d71 0x23343b449d78bfe 0x27b626e8c108ed3 0x1712513c4dd1842) (w 0x1a4c36384310bca 0xf7c27b869b0d3a 0x17f42fd848b089e 0x2f34470861313da)) (q (w 0x23604684dd092e 0x1ac205cc0b909ed 0x2cec0cb83f90856 0x113c27b84fb011a) (w 0xc84158848b0a5e 0x17ec246810b11fa 0x17f461c8bcd0c26 0x23626e849711c2))) (q (q (w 0x22a402b80030441 0x190c338842b07f2 0x18f404a8ccd1146 0x14bc22784f7011a) (w 0x17ec190848b0562 0x23f408581090bfa 0x2f3424688e10c26 0x22ac26e84971872)) (q (w 0x2365c283108007 0x3d436b82bb0e31 0x7a4005442b81da 0x1b4257813a889f) (w 0x190e31287a28a5f 0xd2c18988bb1411 0x11dc5e284f89153 0x273c30284bf08fe)))) (q (q (q (w 0xd54312836714b6 0x298e26e84970522 0x2d0453186250edd 0x123418f8c2e94c7) (w 0x137424b8a6314d7 0xc64001838106f6 0x137424b8a6a94c7 0x14b45594a6b8006)) (q (w 0x14b626e848b0bda 0x30d418ec31d0919 0x298c536c2190a5a 0x241c00184dd092e) (w 0x241a531c4dd092e 0x2fa2538c4dd092e 0x2a2626e849713da 0x2a3e0018497177d))) (q (q (w 0x228c3498aab122d 0x13ec0cd8b5d0986 0x2ecc5e683ed09ee 0x333426e848b09ba) (w 0x20545478247048a 0x298c1c383891512 0xc18e8bb314e2 0x18d2547c49709ba)) (q (w 0x90c16c81d513aa 0xe1c26e8ccc85b3 0x66c26188a293ab 0x6ec27b84fb0be6) (w 0x297c124863507da 0x122c084831f05b2 0x18f433d89d5091a 0x2f341c38389102a)))))) (q (q (q (q (q (w 0x6ee26e831d1766 0x6ec16ccb1d144d 0x13745388a630006 0x2bf20ddca8f092e) (w 0x2ecc5e6864f0336 0x130c0cd467b89ba 0x278c224835b09ee 0x19ec66649d58b6e)) (q (w 0x6ec16c8a8f89ba 0xc1c3838909ba 0x6ee24b8a7114c6 0x13e216cc6f91191) (w 0x7f42b840b98172 0x2e42348aea8ae3 0xe2426e8a8f13da 0x29c45318003070e))) (q (q (w 0x296c30249ed892e 0x2a3e31284bf14e3 0x2acc451845b1999 0x181452885690b8a) (w 0x2e404a86cb14b6 0x2f343128a8f09ee 0xe1c1c484dd1766 0xc1c08a6313da)) (q (w 0x10fc20f49ed892e 0x2e4588844a887f 0x29b2531c4dd0916 0x29b600184dd092e) (w 0x1e9a2f5c09f0bd5 0x241c39a4a8f93da 0x27b42fa84ec920f 0xd345674a958c0e)))) (q (q (q (w 0x50c1798907153f 0x125c3ec875506ce 0xe044f6837b09ba 0xbc41db4ab78006) (w 0x2a5655b8a949573 0x1cd255bcba90621 0xc4c06880ed126e 0x2a544f6808d0ee6)) (q (w 0x40c0ca8bd29577 0xd341a587350ee6 0x2aec54a89ed092e 0x2af64bd87349577) (w 0x3440768bbd0e69 0x29b43e48490959b 0xd2c39a87730206 0x125c5668313069a))) (q (q (w 0xc1c3838909ba 0x12465478abb13da 0xf7c3e4c69d0d49 0x2a54547456d8ada) (w 0x137448344918922 0x15b2483c49713da 0x15b630485f30a5a 0x1dcc304c3551571)) (q (w 0xdec5358a6d1092 0x1a6c2fd869294d7 0x15b62b683df1566 0x1dca54ac5d509d9) (w 0x2a544248609144e 0x2e40cd84f8944f 0x333457e85c49577 0x131445184151566))))) (q (q (q (q (w 0x66c32b86cb06b6 0xe1c55d8815012a 0x289a2e2c4dd0712 0x2c7424b86070bea) (w 0x27b43f5837b0b8a 0xbdc54881170292 0x137400184910632 0x241a2e2c907092e)) (q (w 0x195e4f6800314d6 0x74c41d84190f75 0x2124304877303b6 0x1d5416c8a95038e) (w 0x181c2fa86570b8a 0x124424b837b09ba 0x17164f68003120e 0x11a44ea88a31565))) (q (q (w 0x8b4130465789ba 0x275617183550a9a 0x74c41d84190bd5 0x172c4ea877303b6) (w 0x106642482e3038e 0xf6c4a5831f0c99 0x1dcc1aa86ff0ff6 0xb8c20c8a6d0a5a)) (q (w 0xb640e386571092 0x13ec3aa84c108b2 0x69c0d084f906b6 0xe1c1c484dd0316) (w 0xbdc24b8a910fd6 0x241c08b84910632 0xb8e2e289ed0006 0x1d521adc5a71665)))) (q (q (q (w 0x189a20cc2e30c4e 0x1da439d452d85c6 0x172e271848c8b8b 0x582052c0a50d55) (w 0x18c09945eb97aa 0xf3c005465781d6 0x1da611780428dff 0x174620f84d30ba1)) (q (w 0x149a4a5c1eb1159 0x132430249d5940a 0x4cc1a18114944f 0x10d404c80c70276) (w 0x16cc02140c7890e 0xe6c42585ff0c1e 0x18043ea8aad06f6 0x10d644d80a1045e))) (q (q (w 0x174c20d84710955 0xac4db813b0ed2 0x284210800b005e 0x1bbc0d7809b1136) (w 0x10861a38aad0736 0x183c61b85ff16a9 0x20ce41986048ed3 0x10d441d876910a1)) (q (w 0x15cc41982650c02 0x79c01285b30ba6 0x2ab41bd839b0842 0x9940e3889b0142) (w 0x28642f86ef0136 0x284132c0670ddd 0x284132825e8143 0x2861a3822f1136))))))) (q (q (q (q (q (q (w 0x1b4a132c0eb11e5 0x108638286cf13fe 0x208441389ab1039 0x260c0148420886b) (w 0x89c19585e90262 0x1504033825f04d2 0xd1c17886090c3a 0x108625780a1025a)) (q (w 0x26dc23884390a4d 0x4c400580310052 0x9a4113832b0a8a 0xedc2a0806704be) (w 0x12bc2fa812d068e 0x1472014c4210142 0x12ac01482ef075a 0x44404e83b68053))) (q (q (w 0xc6096834717f2 0xcac2fb8c270b45 0x19c12f8269044e 0xd1c0188541075a) (w 0xe5c12f40298052 0x4d2018c3470f32 0x6841a3854f14ea 0xeb60758704825b)) (q (w 0x4b411380eb0015 0xa6018822b0052 0x313a018c49b15a1 0x137461740eb95f6) (w 0x11c648687568843 0x93c03385410659 0x309a127c029068e 0x68412781311186)))) (q (q (q (w 0x4e425883471182 0xd1c46081a1049e 0x22dc0f585448273 0x39c1b98752849f) (w 0x22dc3d281e70f16 0xa4017823b14d2 0x14761a3813b0c52 0x235a2f4c3471121)) (q (w 0xbc22787d70c42 0x94408280e70052 0xa41a3813b0bd2 0x22dc12788da820b) (w 0xfa4050851d020a 0xbc09c8111013a 0x41601483470276 0x412127c541076d))) (q (q (w 0x12c4082c397034a 0x12ac1ed864c889f 0x4e407c84931046 0x147622781050142) (w 0x15145bd820f1715 0xd1c28e884f0c3a 0x44404e83e90142 0xa45d888391046)) (q (w 0x213a28ec44f0272 0x236c2a2861d0c9a 0x2ec4255851d116e 0x4bc227882307b6) (w 0x44404e81050926 0x2841a3813901f2 0xa2082c3e90052 0x4c2097c38f01de))))) (q (q (q (q (w 0x4e61a388c10342 0xbc25783a10259 0xa41a3812f116e 0x14ba096c1050ff2) (w 0x4143fc8347034a 0x79c1b6878a825f 0x29a43d2812f184e 0x4b43eb823b0052)) (q (w 0x4be1a3855c825b 0x1fea0d2c8c116fd 0x4b4097844f8c42 0x18943fd4105820a) (w 0x28408285f50a8a 0x4be01481eb025b 0x4bc36781fd0259 0x12ac09d412d8052))) (q (q (w 0x1894412412f8362 0x7f42a289ff0a3b 0x28408285f50052 0x151430e85d513b6) (w 0x17d4050802903fa 0xd1c017812f020a 0x2822f4c12d0052 0x15122fbc10513fe)) (q (w 0x17d405081eb0c5a 0x1c2a3ccc029020a 0x17dc3cc862d001a 0x94408283470936) (w 0x1512006c0a10052 0x3438281eb0a3a 0x4b408285f50052 0x276a006c5e90142)))) (q (q (q (w 0x1514096c5d50c3a 0x2842fa802903d6 0x18644794799820a 0x17a400687990da6) (w 0x101c21b8474801b 0x12bc280812f0a9e 0x4be1f38033005e 0x120c03d861f09d5)) (q (w 0x10de1a381b116a6 0x39c045862f049d 0x2aca045c3470a5e 0x20743e8824f8bfe) (w 0x16cc1b288c7107a 0x6bc0d08541058a 0x28401481c70116 0x22c1cd892c8117))) (q (q (w 0xf240e081e7086e 0x95c1df8a2107fe 0x12bc2ac802904a2 0xd1c53e408b868e) (w 0x6961a381a484af 0x101c1a3846f0b41 0xffe05083e7095e 0x10de2a0892d0015)) (q (w 0x242441e88f7106d 0x20dc50387d088df 0x16ec3b44475907a 0x13ae1b787508907) (w 0x1e3a2d0c7a30faa 0x11d42d085850906 0x2ff41bd838f08de 0xa40e380a103ce)))))) (q (q (q (q (q (w 0x11be2a780e71862 0x11bc3828c0f0da5 0x3e41ff8257086e 0x22c2038459034a) (w 0x15641f3812f095e 0xd1c128800d0ab6 0x3605081050052 0x236a045c3990669)) (q (w 0xa41a381bf1592 0x99c19583b68143 0xbc09c8111013a 0x68401483470016) (w 0x3600680a1117e 0x32014cc0b0f51 0x1845bc400d872e 0xd9c44e820680c3))) (q (q (w 0x2bba050c3a306ca 0x7b4005412f838e 0xf8c2a1413983fe 0x4160828770834b) (w 0xd04103c22f141d 0x1aa128c771020a 0xd041cc8541013a 0x8bc2a9888500d7)) (q (w 0xd040c442578682 0x213c57d86268313 0x211c411884d0c32 0x99e128877105e2) (w 0x6263b881890139 0x2e5441c8571116d 0x89c1268a650f4a 0xb94423878b0312)))) (q (q (q (w 0x1fe4128877105e2 0x281c427418984ce 0x1f5c423837b0736 0x25ac5d64227871e) (w 0x13b40d1426783ee 0x2bec3fc432b876e 0x44c19843359046 0x89c1a3c3b70227)) (q (w 0x41412881890682 0x189442641058ee2 0x327c4b44105820a 0x1dc41a588bb14d2) (w 0x89e663878c8313 0x1b8a128c5951505 0x151c290439781ea 0x10de256840a87ff))) (q (q (w 0xc5a237c0d50c71 0x1bfc24344759412 0x9be0e3826e8907 0x8ba2a7c25110fd) (w 0x1e322adc20f11fe 0xd0c5ab45718c32 0x1686560832f066e 0x1e122f4c3cd012d)) (q (w 0x1c6a317c3411646 0x13745b784f9032a 0x266c3c08183092e 0x1cec11384bf0992) (w 0x2f5c2d04183841a 0x8341b281830c0a 0x132639d836f0ef6 0x2f84067882d0cb5))))) (q (q (q (q (w 0x1e0426e8a89091a 0x34400e84870926 0x17c42f683bf061a 0x15ec2898a670a32) (w 0x524268887f0c4e 0x18bc3ac88050992 0x89c3be86e10f0a 0x1812246c5710f1e)) (q (w 0xdbc3bd818304a2 0x1e3c246854f0e76 0x8bc3b241838ae2 0x123605d886684a3) (w 0x26b20c1c1830f19 0x109c1fc44c987c6 0x18943c4454f885a 0x1aa0c1c1830f1a))) (q (q (w 0x1e02035c22f0aa6 0xdec5b9862711c2 0x1e3c1c7877b0bfe 0x21ba0c1c5710306) (w 0x1e34312878913f6 0xce44468a57072e 0xe3c3bd85ff06f6 0x60c3bb839b0f1e)) (q (w 0x29940df83968ae3 0x33040c1877714ae 0x60e0c187770ae2 0x20620bfc17f0151) (w 0x42c19241bf902a 0xb5411e8651021a 0x71c52e43978cbe 0x177c24685dc8ae3)))) (q (q (q (w 0x1686181892a891b 0x6e009801b048d 0x1de2317c2af0441 0x89c3c081830a5a) (w 0x2a8428185c68307 0x18643c742278a22 0x25742ee41838306 0x185228dc57b0a36)) (q (w 0x21d20dcc1b90cde 0x64426d465f912e 0x1b862bb854289b7 0x14ba371c37b00e9) (w 0x4a21a8c0ed06a2 0x1bfe1e2801d002e 0x3fc0b884e102f5 0x1cee61f82488e37))) (q (q (w 0x19d431a8b4904e1 0x26bc0ba86510c2a 0x2aaa138c2f712c2 0x18d40df456f8ade) (w 0x65c0c78866837f 0x65e25b8486831f 0xd3407680690541 0xa8606c87ce80d3)) (q (w 0x73419280410721 0xb0c31a83010566 0x19e42d283dd0d36 0xc92161c219188e) (w 0x240a180cab5063a 0xe2438d431d832a 0x8b416e43918322 0x6c16a827085bb)))))))) (q (q (q (q (q (q (q (w 0x25a2138cb130b42 0x139a0f9c23b03e6 0xc7457e84c10cbe 0x1adc0ca82f710b6) (w 0x60e0c1878c89cf 0x1eda233c4670bc9 0x77c28c465f8bfe 0x21fc2bd872e8ceb)) (q (w 0x2f2c41c467981a2 0x103438f471b89a2 0x1dd414087da881b 0x2c3411881a48eb3) (w 0x16cc16d840d0eb2 0xfa42f285dd05a2 0x1c6c23180d1060e 0x21fc2bd86250b22))) (q (q (w 0x189c0c1867906da 0x3c400580e70c32 0x9fc0a345918c42 0x59c0b2819f0e8e) (w 0x9fe1f484d107ae 0x1d7c3ae8ab10ee9 0x19e60c1846313b2 0x150c33c836d14b5)) (q (w 0x28c1a18355046a 0x840a389270262 0x15ec0c1800900fe 0x860d381610ae6) (w 0x5cc66983ab1369 0x26406080bf028e 0x584010800b0112 0xf8c25b8933034e)))) (q (q (q (w 0x13442d7827f090e 0xfa431286210c32 0x121c49984b68043 0x306268843b0886) (w 0x1eaa098c4d11949 0x1f5c3e687db05c6 0x3040988020846b 0x164443f83e90c42)) (q (w 0x6ec41040218c4e 0x211c3b78a4f0f7a 0x29143d187d30f46 0x2a3c3cd40c18c4a) (w 0x10e11480428377 0x13440218b9b032d 0xefc14485188087 0x17742f285b30086))) (q (q (w 0x1ea43cf8585161a 0x118c30c83e90fa6 0x75c56940438182 0x1c743cf875b032f) (w 0x1794168876684ff 0x71c569443b88c6 0x10ec2c283170ed6 0x1c6221dc6770922)) (q (w 0x1b54396871f0ca6 0x75c4f8443b8876 0x1ccc0cb88388923 0x293c079843b0312) (w 0x27bc33b427f84fe 0x1ea441e8737149e 0x10c13f884f0eea 0x1cca021c6190182))))) (q (q (q (q (w 0x10a060c4a30942 0x843138183194e 0x1e442fb85668087 0x1e6c2b982e30a76) (w 0x21fc3d487a51812 0x189430c897b0ba2 0xfa41f180e7034e 0x843108043194e)) (q (w 0x8bc58c40218c4e 0x1e42021cac3181e 0xfbc2f0427f8376 0x259c33a86bb0b66) (w 0xb442c28b950ace 0xfbe0eb83e90baa 0x161c5298ae30d49 0xe24417443b8afe))) (q (q (w 0x177c05d845f0c82 0x1a7c34e843b11ee 0x8fa05dc5bb07ba 0x17942df845f002e) (w 0x259c5338b450bbe 0x1614329846b196a 0x263c044443b85a2 0x24cc25788610a02)) (q (w 0x39c26880210ff2 0xd3457087328947 0x1efc41184dd1286 0x18645278627109e) (w 0x32e225bc6210f4a 0x21fc3128847172a 0x5844e788de8b23 0x14041a18089017e)))) (q (q (q (w 0x128c49981a710c2 0x843fc84d101ce 0x22ac3df40898c42 0x16bc2ba89790947) (w 0x1864427862710fe 0x128e1c784a28bc3 0x17de1e483fd090d 0x34419b88c90f7d)) (q (w 0x240456085f716ae 0x106c251836506ce 0xdb43eb85e110fe 0x189442784d11046) (w 0x77c39986270c32 0x164465381831072 0x12dc31087f90112 0x296a044c0210306))) (q (q (w 0x128e1b687d1172a 0x128c3cd8b710f45 0x1f443a787d4896f 0xe3c5ab81c28b23) (w 0x20746688677041a 0x296c397872d107a 0xdb42c8887f0af6 0x1d6a0e1c8530c32)) (q (w 0x6443781d70682 0x25fc54785850f22 0x1e7c3d187950dca 0x2c0e1879b0e3a) (w 0x214c06880f301e2 0x2b041fe40198c4a 0x5940a3890106ca 0x21fc0cf83af0886)))))) (q (q (q (q (q (w 0x1bac00c84870ba2 0xf24430841b09a2 0x60c31286270c32 0x25fc54787908033) (w 0x241c3dc41c38f36 0x70c5ca883d103a 0x5940a3835d14b6 0xebc22189430226)) (q (w 0x21fc636819f0766 0x186420d84d10ba2 0x9f425141658c4a 0xedc0e281c30e8e) (w 0x95412c825d125a 0x1014203855f04b6 0x11ec43f8c6d0872 0x3cc1f386250bea))) (q (q (w 0x189c0b280f10016 0x288a12ac8610792 0x2e5441e876b05a2 0x2e243ad42598306) (w 0x15ec52d82590f3e 0xd7443f828118da 0x164212cc6190306 0x93a12dc79318da)) (q (w 0x1e8c4bf824f8b76 0x207212ec36d0f36 0xdec5ca883d0006 0x296c12a81c3081a) (w 0x96c43f825918da 0x3cc078800b04ba 0x189400c816501a2 0x218431386190306)))) (q (q (q (w 0x1c7a001c0890042 0x1ef44a18677069a 0x241c3944019949e 0x1dd212ac73702cb) (w 0x194a12cc83d13de 0xb8c40e87670df6 0xb8c410425984b2 0x6412c8a4504b7)) (q (w 0x329c30c86250fa6 0x95212ec0890306 0x15d444a83650dc6 0x21fc33a85af077e) (w 0x20f42c2836d046a 0x60c17181c3148a 0xc64312861909a2 0x1fc4a9800a8503))) (q (q (w 0x8d443f85af1202 0x23242a980d106da 0x207412c81df172a 0xc6431284d10386) (w 0x97430c80030502 0xa0441081830112 0x224312825d0006 0x21fa03fc0030262)) (q (w 0x1e8c1b6823594b6 0xdb439787d084b3 0x940e2428181a2 0x17fc0c184b70462) (w 0x25e4140897f0f26 0x16bc2b985750016 0x1894078887f0af6 0x39c12c840d0306))))) (q (q (q (q (w 0x960c181310c4a 0x241212cc6770e3d 0x28b4225828185a6 0x13742458a3f0706) (w 0x1e4c3cd85ff092e 0xdb43af43c992fe 0xff4107822f196a 0xefc44a848704b2)) (q (w 0x9662688675172a 0xf2412c836d0fa1 0xeac257898e84b3 0xd9451286770e3e) (w 0x15cc2bd825912f2 0x1e8a12cc87f0aea 0x16bc12c8a5b06da 0x1fc098802510fe))) (q (q (w 0x22401081830c4a 0xe313825d0006 0x1dfc3d782e30fe1 0x10ec3b1836d0f8e) (w 0x77c2c286f31212 0x18643fe86250fee 0x1f4c3298762804b 0x1fdc01287970032)) (q (w 0x18643fe86f30c4a 0xc3138ca70fea 0xe04480210306 0x71200cc65313dd) (w 0xf8c04b82310dc2 0x1f7c1e683d50016 0x8643c85230a4e 0x9609a80c3026d)))) (q (q (q (w 0x1fe14682891211 0x2b8a044c4b909f5 0x22427e40c389b2 0x16042c486928113) (w 0xee434a83c68263 0x966312883a826f 0x1dfc1db817d0289 0xb941a0838f041a)) (q (w 0xa6014883c828b 0x10843a883730f45 0x10d40a281830052 0x180415e86250c4e) (w 0xcbc107877f0c32 0x3022014c341071e 0x1ff212ec62506e6 0x97439b8a45063a))) (q (q (w 0x287c25f88a508e2 0x5140c18ac10b2a 0x1dfc082832f0052 0x189431082bd12f2) (w 0x3411d838f0c02 0xa631383410c32 0x1ea4014836f0fb5 0xa0a2c619125e)) (q (w 0x23d4484425d88ae 0xc2c44084d1107a 0x51412e87568513 0xdbc59341458c32) (w 0x16ec559874884bb 0xf261bd89d6857b 0x17fc1e482bd04a1 0xf2630c86270eae))))))) (q (q (q (q (q (q (w 0x1cfc1fec4190e91 0x1d5a1e4c3c9080b 0x1d541e4840d8c32 0x106631087548793) (w 0xf243aa86210ea5 0x10e611d8ab68793 0x1f2221dc2990a7d 0x298c1ef84c30982)) (q (w 0x16dc2df85bb0916 0x240c3f844438c16 0x18843d344579042 0x11ee455862a88e3) (w 0x2b42175c2eb0305 0x142c20744a38206 0x12de10c887b10e2 0xe2440a86391651))) (q (q (w 0x15d62b9853a8973 0x2e65f080b90ca1 0x11c43d2849f0f35 0x184c0b689168b03) (w 0x17645f882d515fa 0x1541fc850f13e2 0x143e2c1857d08c6 0x184c2f7856d0915)) (q (w 0x15b626e8ab30186 0x9b22c8c4df15c9 0x7dc0c1426d8a12 0x2da407588508b5f) (w 0x2092075c62b0c36 0x31dc41d447b88f6 0x17e42058b690aae 0x12b423d87c1068a)))) (q (q (q (w 0x267a205c7730ff6 0x10fc46e447b869a 0x155e0f78182887f 0x60a2e8c20f1615) (w 0x14b4522415382a6 0x31f4074830e8a5b 0x5ea074c34d15ae 0xe2455381711006)) (q (w 0xb45d6417189c2 0x337a016c2030a4e 0x196428489f714a6 0x11a422f84dd09c2) (w 0x2b120bdc5bb08c6 0x228c29886930b22 0x183410b85ed0bf6 0x30c0bd8c2f0c26))) (q (q (w 0x16ec231846908be 0x179415585dc8a63 0x167e2cf81828557 0x8bc49d883507c5) (w 0x17de51c81828bc3 0x60a33bc8cd0305 0x267445e46798d46 0x2c8a351c1830d2b)) (q (w 0x219c40d46e18682 0x184430780ab0b6e 0xdb4370837b0a82 0x1b543918a3f0706) (w 0x1cdc2ff86270476 0xa4401487210c32 0x8ec2158a568dc3 0x201c13c86d68857))))) (q (q (q (q (w 0xb9451c888b053a 0x25620fbc1f70b52 0x1b8439681f70006 0xa4390842b0e3a) (w 0x8de5ab823683ef 0x125456584bf0bed 0xce419b871d041e 0x8343948b7716ae)) (q (w 0x189c1488719071e 0x10ae0fb86190e6e 0x60c2d4887f12b1 0xce4370c71d06da) (w 0x16d62da8a568dc7 0x10ac39086e30dc2 0x1b861b78bc28857 0x295c19c88cd1705))) (q (q (w 0x1bae370871d0dc7 0x1c5a379c58513b1 0x1bac0c1800306e2 0x118c37986a28dd7) (w 0x1bac390838f0522 0x189c392842b0e5a 0x1a52215c1f70e32 0x1b843904695871e)) (q (w 0x1a56371871d0d2a 0x1834470816f0885 0x1ca442984dd186e 0x1cdc31287310b0a) (w 0xfa431387230c32 0x1c5c21584bf03ae 0x60c0fb87190006 0x164422146e18d2a)))) (q (q (q (w 0x206c39488530c22 0xfa436a87230b7e 0x110c30c87368887 0x1bcc2ef85ed08d2) (w 0x1c5c2158a2b142a 0xb4431381d70006 0x1a540c181f70e32 0x1b8430282910af6)) (q (w 0xa4619c85b483ef 0x60c14883730e39 0x1cb434a80030e2e 0x27344b341f783ee) (w 0xa4632280590ca2 0x1cca215c3710305 0x1c7a221c1f70c42 0x189c303844304aa))) (q (q (w 0x177c23482d68b6b 0x1a7433f89230bba 0x30c1ee80bb0d3e 0x140c2dd894510ba) (w 0x1cdc2da87328177 0x60a16bc6190c42 0x186412a45b585a2 0x168432d42558c4e)) (q (w 0x95439a45a18036 0x139452f8ac684ab 0x311c67088708cff 0x190400d89f48d2b) (w 0x1b8634d869f0c6a 0x1a5612a82190d29 0x2092371c8010305 0x25433e46eb8c4e)))))) (q (q (q (q (q (w 0x19ac18581e48cfb 0x2dc49a801b0c62 0x2024167867d03cb 0xaa407f80370432) (w 0x12400d8a9a8c63 0x1a6c34f86350c82 0xaa407f863107ba 0x18c610c80370cfe)) (q (w 0x19ae10c810310e1 0x794049801f096d 0x15434a850d0c62 0x1b841ee82cf1012) (w 0x142c431867f0552 0x169401b80ff10f6 0x19ac37584a50a6e 0x864438825518f6))) (q (q (w 0x20f44f6881c803f 0x1a043224093988e 0x2d4213873b0b1a 0x2b6c12485df0bc6) (w 0x24e30c809283cb 0x39454f81c7148d 0x311c049883a81cb 0x16a42da85de8127)) (q (w 0x70c3d342558af6 0xb400542cf8632 0xb616382d10306 0x178c0e38531180d) (w 0x1894074802d048a 0xb61a68ad718f6 0xb42cd825501d1 0x3174479402d8c32)))) (q (q (q (w 0xb3c1a68ad7005a 0x8644388037003e 0xaa41cb402d8126 0xb8c41241e583ca) (w 0xe5e30e8851059f 0x91402082a90cf9 0xe5e3128396896f 0x16a429185e90a4d)) (q (w 0x1c24425459b9092 0x8ec2fa859a8b6b 0x18d40f2459b8306 0x311c63d801f022e) (w 0x218c10c8871006e 0x21ec284850b0be2 0x192439d41e583b2 0x178c1ee84690d3e))) (q (q (w 0x153c2c645e995b6 0x1b0c1ee84630bba 0xb5412186410d3e 0x79408485e90552) (w 0x14dc623801f022e 0x8644388175006e 0x79643d850910c6 0x118c04b8b7d0bb9)) (q (w 0x190434f83dd07d2 0x17d42f482a905aa 0x53c0cd454f8476 0x23220a7c4f709f6) (w 0x12f4260837903b2 0x18dc00d814f0892 0x104c30a868506c2 0x53e15482d5129e))))) (q (q (q (q (w 0x91452f81e5150d 0xb8c0848489029e 0x7c08b859b0a9e 0xdc29b8c4718f6) (w 0x218c10c887102ea 0x21ec284850b0bda 0x53a0f2c3970126 0xdc17181090912)) (q (w 0x2324459414f82ea 0x198c0a7810d019e 0x80c12284b7129e 0x7940e3820103de) (w 0x31ec00f81170306 0x21c40ba80370a6e 0x17b42f888630432 0x24c43d85090a16))) (q (q (w 0x24c0e9879a8127 0x53e0e3801f11f2 0x18d43228b3b00b1 0x53c02681090912) (w 0x31ec00f811703aa 0x142c43880370a6e 0x8640498a6110f6 0x1b241b6802c80b3)) (q (w 0x24c4388175006e 0x16412282a90082 0xdd2016c8630432 0xfac16d84330986) (w 0xf7435580cf1402 0x30c622860d021a 0x1a1434f802d05c6 0xa2c32a86410cc6)))) (q (q (q (w 0x91402082a9051a 0x45c0498a6100b2 0xdc29b8c7b003e 0x218c10c887102ea) (w 0x21ec28485ed0be2 0x1663f784fa805b 0x2082049c34d13b9 0x23240e388d50a9e)) (q (w 0x20743f880930f36 0x218c0ba803b188e 0x1a7c332810d019e 0x45c250853707ba) (w 0x125c43d85f1003e 0xb610c8871005a 0x2ca01dc9eb0305 0x189a00dc1db0036))) (q (q (w 0x306c41d4093805a 0x1fec259846d188e 0x24c412884915e6 0xf9c016801f0432) (w 0x27542cb8a3a8127 0x43616a81588167 0x53e41283d1144d 0x265c1fd8489185d)) (q (w 0x187c1a688510f4e 0xdec10c83b70c4e 0xb440a782c710c6 0xb40d88c470126) (w 0x1abc6454159803e 0x4342f183ed0e76 0x45c10c81590a6e 0x7e049802d003e))))))))) (q (q (q (q (q (q (q (q (w 0x86400f81590491 0x187c3138850803f 0x24e10c82df005b 0x4361dd83bd0a69) (w 0x40c0acc6191049 0x79610c82ff064a 0x66c05880b70491 0x79430c87348163)) (q (w 0xbfc48d8324816f 0x86416f80b70e6e 0x6dc2d08954816f 0x324c44086d3107a) (w 0x69c0a4811709a2 0x264c4258acb0306 0xc6454880e50f52 0x247405b810d06f6))) (q (q (w 0x86416f885105fe 0xb7c4bd87a883cb 0x7943ab836f0432 0x79605b821905be) (w 0xd3451b842911e5 0x18643d3842b03df 0x8060f280b706de 0x2d3a0acc49702b1)) (q (w 0x26545e8883b0f42 0x12bc17f83191522 0x11412482470f4e 0x2c408680f911be) (w 0xc64548837f022e 0xdec07281a71252 0xbfc1928109123a 0x2c641280e70432)))) (q (q (q (w 0x2c43fd804d1049 0xbfc18c8a910eaa 0x8040ac8219021a 0x186404980b703ca) (w 0x160438e404d83ca 0x2c616b87348127 0x273c08a80991601 0x3962dd801e816f)) (q (w 0x1ed2086c29b0305 0x6c4aa4159892e 0x6e17b89190432 0x26ba0bbc17902ed) (w 0x1bb20f2c2b10566 0x1b42a2420186de 0x10d2130c25f04c2 0xd542868261041e))) (q (q (w 0x79c005428b8c32 0x60c312828b03ea 0x2832145c5f506e6 0x1384224429b84fa) (w 0x238c27c84fd0ad2 0x1eb4374897d097e 0x1ebc32787b48563 0x5644c582b10567)) (q (w 0x1ef43e187bf0e7e 0x189400686e90f5a 0x62c31386210c32 0x6bc14d82a5034e) (w 0x9d40c142b18342 0x278c16282d304eb 0x17742f2822d0b66 0x216c27d84e1161a))))) (q (q (q (q (w 0x1f843f884631316 0x107a116c6050af6 0x5c43ee84490ad2 0x12fc266890309fa) (w 0xb8c152898b045a 0x171a116c2e30e92 0x20343628b3d160e 0x17742b785dd0d26)) (q (w 0x12fc302857b104e 0x2bf4481808902ee 0x1d5c3fe885b08c6 0x2464152822d0fda) (w 0x14b4410422d85ee 0x1864312822d054b 0xed40d3818b0c4e 0x215c15881a1075e))) (q (q (w 0x27b4410422d8c4e 0x211c00682b18f7a 0x212430c884b16d2 0x1e8a162c8490c4e) (w 0xa9442442db8fa6 0xd043de8b69108e 0x59c040854085bf 0xd860c188b5076e)) (q (w 0x1d1c09180f91181 0x29cc3d943758316 0xb7c0e3830b06ea 0xdb445a8183094a) (w 0x1cc45b488471092 0xebc0894375858a 0x344268836106f3 0xb7c1b68375061a)))) (q (q (q (w 0xac417c82c51092 0x211c384884b1092 0x189c424823516d2 0x1e8a11ac2db1092) (w 0xdc41b781831196 0xd2c3ea82350ea2 0x1f5411a84ea8563 0x8d415887a2846b)) (q (w 0x2da41528846846b 0x212411a80290f7a 0xa961c788c4846b 0x60a158c04f14f1) (w 0x80c0c142c585d2 0x7fe0ff81828407 0x60a0f6c1ed0305 0x7d40c141e783ce))) (q (q (w 0xb6e2d4818283eb 0x60a151c2a30305 0x16b40c1429d853a 0xba62d5818285bf) (w 0x60a042c0850305 0xa1c141429f853e 0x82614382088507 0x60a172c2e50305)) (q (w 0x20c0c1427784ee 0xd862cb81828107 0x16c21b8c5990305 0x9e40c14375850e) (w 0x9ee13d818284f3 0x60a149c2930305 0x234c0c140818102 0xe5e478818286ff)))))) (q (q (q (q (q (w 0x60a1dac9750305 0x1a240c143d1933a 0x104e37b818287d7 0x60a214c9c90305) (w 0x28140c1442b91a2 0xca61948182886b 0x60a236c8e90305 0x268c0c142e785ce)) (q (w 0xbb617681828913 0x60a259cbed0305 0x164c0c14225844a 0x13ae5f98182896f) (w 0x60a038c0710305 0x31340c1450998ce 0x14d646781828a5b 0x300a2a7cc7f0305))) (q (q (w 0x32fc0c1456f850e 0x16364d081828b03 0x60a229c4530305 0x1c0c145939292) (w 0x165e6498182800f 0x60a27ac4f50305 0xadc0c145999102 0x166e4878182856f)) (q (w 0x60a2d0c88f0305 0x1f8c0c145a990ca 0x16b63b681828b57 0x60a2d8caf10305) (w 0x12140c145e98e02 0x18764e58182890b 0x60a30fca350305 0xa540c146319772)))) (q (q (q (w 0x19266328182852b 0x2dd232acb0f0305 0x3340c14663850e 0xa261448182819b) (w 0xa332cbad0305 0x99c0c14003850e 0x186030818284cf 0x60a09cc1390305)) (q (w 0x7bc0c140b38166 0x2c0ff83168307 0x16b400541ef86fe 0x4e423a42878b62) (w 0x209459787fa88eb 0x19fe0768b828cd7 0x1cd223ac4b308e9 0xdc420f44b38cd6))) (q (q (w 0x7bc23f85928cd7 0x1a260ca88828d0b 0x1dba34ac1391171 0x2afc07146ab846a) (w 0xd4e1a984708d5f 0x2142361c16b0339 0x4e418846c58c4a 0x3d40f686d28dc3)) (q (w 0x48a37bca5714ca 0x1c0607e86fb81a6 0x772384c1f10da5 0x7ba0eec2c30432) (w 0x81438442c381a2 0xbc41a08a108e13 0xee2ab803a8e37 0xe2a390cc110cf9))))) (q (q (q (q (w 0x1cbe63184d917c2 0x1b9a39dc48f07d5 0x15d638886f10aea 0x22ba3a3c9e30ad9) (w 0x204c406474f87c6 0x9042be8583105e 0x85c2f188f705aa 0x16ec4d585310186)) (q (w 0x7c66789088483 0x162c20b86c08eb3 0xe3c4c6873e882f 0x26244d746c186f6) (w 0x1d4a3afc20f0ac2 0x29923b2c41907fa 0x247c0cd476990f2 0xab4138476d93a6))) (q (q (w 0x141c10889af037a 0x1d5a138c1db05ee 0x6c41f542ad87fa 0x1dbe156873e87fb) (w 0x7ba113c3c5044d 0x167c3dd477781da 0x118c25083f88ef3 0x1146228874087f3)) (q (w 0x13e421184d71385 0x26c03444d789fa 0x8642a4853c80d3 0x2b5c62b477b841e) (w 0xa723beca570672 0x1dfe13b8a0d058a 0xc6c30e82ed0db5 0xbb63aa82db0bee)))) (q (q (q (w 0x25b436d82790651 0xc6c30e82ed058a 0x9e63aa82db0bee 0xbb651384631451) (w 0x1cf41b689790e81 0x1ce400f873f0efa 0x10643a989c10e4e 0x16542bc85b304f2)) (q (w 0x18943a843298eaa 0x16cc194874505da 0x1d542ca82790af2 0xca6312875485db) (w 0x1d5c25f84950e91 0x16545138619143e 0x1b6e19487510eaa 0x266a3b2c7650e7d))) (q (q (w 0x30c360844902d2 0xdb42dd87410bc6 0x1df430c873d0eae 0x91410b877b0e7e) (w 0x261c39c81c705a2 0x1d141e689c10e4e 0x15dc19487510db6 0x15a42ca8a2705da)) (q (w 0x9e43aa87430db2 0xa5c1ad860484f3 0x146a13cc2790eaa 0x215214bc3bf13fa) (w 0x10e2176c4ab06aa 0xce4202435b8696 0x219c2f244058b8a 0x117c113443992e6))))))) (q (q (q (q (q (q (w 0x12342f286910d96 0x256433863d012a 0x177c15382a9135d 0x18643aa422783ca) (w 0xaa63b28757054f 0xb9411580a10655 0xd040148b95065e 0x1d3420c82a90c02)) (q (w 0x1d4413c83c90e82 0xe3c3b740a18652 0x10643a980a1072a 0xca43a883c90e82) (w 0x13b407c82ec8143 0xe541c983af1362 0xec428442a986f6 0x1d4c15382ac85db))) (q (q (w 0x19ec3a242a78832 0x1d2424984af0156 0xca43a884870dde 0x125c4e242ad822e) (w 0x12fc3778749058a 0xd0c20c8753055a 0x1d2424b8a62855b 0x10643a983290ea2)) (q (w 0xefc5a2857b174a 0x28fc2ff8739055a 0x18643ab83830c4e 0xc3406883290ea2) (w 0x1cfc27a874105f2 0x26cc3a68755054e 0x17fc15e82790142 0x18643a087570c4e)))) (q (q (q (w 0x1cfc194875109ea 0x18da153c755054e 0x28fc38a8615060a 0x13745f082fd05f2) (w 0x1d543a186d908a2 0x26cc54482a70e2e 0x9e43a680a10e72 0x1d1a156c4190ea6)) (q (w 0x303c2c1850f0202 0x2a2415685fd186e 0x1c5c25282411366 0x1d4413c874d054e) (w 0x1d4c05087390652 0x1d2436c87430832 0x1d5431386190eae 0x24fc0838b4a854f))) (q (q (w 0x1d2422f895707e2 0x1bcc59e85b30b7e 0x189c3ab803d0ca6 0x1d5400b83ef0c32) (w 0x259c107867514ce 0xb4465a8585172a 0x1b640508739054e 0x9e43a683290ea2)) (q (w 0x283a050c4190ea6 0x83c39f8339111a 0xd6c39c8cb50ca6 0x1d44050873d0db2) (w 0x101413c874d0652 0x28439e84190ea6 0x1f62050c755081a 0x41e39a88251946))))) (q (q (q (q (w 0x2aa453386730445 0x16140eb8cb5154a 0x161416889090bbe 0x1884428422383ae) (w 0x11d40504279909e 0xab61a68630854f 0x1b4a0d6c1ad0141 0xaf6188867703fe)) (q (w 0x16c41d584890da5 0x2e9c07142bd857a 0x209c06c81030e02 0x1fb431384a5032a) (w 0xab439b892f0eea 0x1f0c15e87db10a2 0x38e15386f704f2 0x1dd438980191095))) (q (q (w 0x1b144258223125e 0x20f4071892f0eea 0x71c43980a081c7 0xab616189368447) (w 0x287c30285a7172d 0x1c244c342bd81c6 0x38c1e682bd11d6 0x17942b58136857b)) (q (w 0x118c56d83f90982 0xaf43fe80551206 0x284353819510b6 0x14342428ca705a2) (w 0x212c31384a501c6 0x24bc3ba87370d8a 0xd3462f413784f2 0x282071c13701c6)))) (q (q (q (w 0x38c42840f381e6 0x12940ca86fe81c7 0x160c34c862715be 0xbec28985150c7e) (w 0x76c17e830d0be2 0x1ea406d87ed0e26 0x187c41e413781c6 0x1b4c0078137057b)) (q (w 0xe3c39b83d10912 0xdbc1b987db09ea 0x1f0c42880e30f52 0x4de04f858e801f) (w 0x9e4428800f1485 0xed42a08006801f 0x1b4a194c1a701ce 0xc341448b57103e))) (q (q (w 0x20f404081db0a82 0xbe42cc816702c2 0x38c3d480cd0fb6 0x2542195c4d10b2e) (w 0x1ea4068830d0bee 0xecc1bc435b81c6 0xca41ad832b06f3 0xc06687db05f2)) (q (w 0x214407187a909a2 0x3e00780a10f86 0x282148c6350521 0x252c00543298996) (w 0x1f0a195c5591222 0x21440078775028a 0x8bc2a8843a801f 0xadc03086d2828b)))))) (q (q (q (q (q (w 0x18617283550aa6 0x38c3d483190ebd 0x135a1adc061001e 0x54406f814d092e) (w 0x71c1868a2b118e 0x184145835b04c2 0x3c17b87ed07d2 0x189417283550a1a)) (q (w 0x1f6c42885f5148a 0x18607187a906de 0x23244d78067025d 0xedc5af837b0726) (w 0x1ff411684a108c6 0x1ea41b787db00c2 0xb941aa800f01c6 0x17aa030c851148a))) (q (q (w 0x39c0d38453019a 0x214403080a109a2 0xdcc00180a080c3 0x38c3d480610007) (w 0x99c4b6406190a2 0xa8c14e888b0ac2 0x16641aa82e50bee 0xc6429a82db0b5e)) (q (w 0x3c030883d10a2 0x32603380c880c3 0x38c3d4800300c1 0x1c4050406190a2) (w 0x2144030862680e3 0x1f6c21a829480c3 0x17dc05088eb06de 0x38c3d480030b32)))) (q (q (q (w 0x216c434412f90a2 0xf7c413849712ee 0x9c4481863f0d3e 0x5440a680df01ae) (w 0x23243f6871306de 0x76c0078a2b0eb2 0x282116c0e30f52 0x295411682718cf2)) (q (w 0x20f442886251096 0xc0308775025e 0x18607187a910a2 0x1b1c30a85c71321) (w 0x20f42cc8850825f 0x38c3d481db03a6 0x3343ed422d8142 0x2064428837d0006))) (q (q (w 0x1c4c050822d184a 0x110425282f70fda 0x1cdc00780e30f52 0x1c4c31b8a4900c2) (w 0x38c3d484410fda 0x3360308737001e 0x8444648a9312c1 0x239c186422d8396)) (q (w 0xa2e17b80d501f6 0x20f40e985f710a1 0x1ea417b8955061a 0x1ea214ac00f01c6) (w 0x4ba16dc0e30616 0x24f4515837714fe 0xc2cc8289107a 0x36c05082db10a2))))) (q (q (q (q (w 0x18dc25f8683052a 0x1104116828b019a 0x129442587ed0e26 0x3c07187a90d8a) (w 0x3162066c0610e6e 0x36c05088510006 0x38c3d480610e6e 0x2544338980825f)) (q (w 0x66459e8128812b 0x1c5411380950513 0x166443f883d0af6 0x2144066803f0e26) (w 0x1294362884b025e 0x3c17b80610e6e 0x49204ac0e30f52 0x11a402d428b8596))) (q (q (w 0x1adc273864500b2 0xfc0e88b490c6a 0x5429580fb187a 0xc3425281950252) (w 0x142415e801585ee 0x2841b787db05ca 0x1dd43f68713012a 0x214418681c7019a)) (q (w 0x1cdc362884b025e 0x1ea400782f700c2 0x1ea4428800301c6 0x3e428862701c6) (w 0x9e2030c2df0cd5 0x39c050400f801e 0x57c0b98926812b 0x26406280bf022a)))) (q (q (q (w 0x9c448840300e6 0x39c0d38b210276 0x9e073848706b2 0xa141ac80eb1049) (w 0x2da2039c6210ee6 0x17fc5164099964a 0x209426e833b0fae 0x3c31087c10c56)) (q (w 0x264039823b0bea 0x2665b4800f00e6 0x10da05fc9cf06d5 0x26604c844f06b2) (w 0x18843fd88b11075 0x209204cc09906b2 0x20ec38880c595f6 0xd64314800f1092))) (q (q (w 0x188404c84b10c56 0x9d40d08134819b 0x25540688185016e 0x1cec3e040e38632) (w 0x209457d837301c6 0xd643148849019a 0x1cc00786210c56 0x33605080990962)) (q (w 0xc1c06688d70fad 0x2092066c6210bea 0x12c401384bf092a 0x18ac06686291092) (w 0x8ec00780990c42 0x3143fd402780e6 0x9e013835280e7 0x28204ccba10ec5)))))))) (q (q (q (q (q (q (w 0x200c57e40c58352 0x2f842e440cd82ee 0x39e171876681c7 0x1dca034c0690ddd) (w 0x18a435540eb8c42 0x1e9c57a8772822b 0xcc4119817e825f 0x3d4382415f865e)) (q (w 0x5fe08b887682e7 0x123c1a1805d0ddd 0x1ee4171881c830b 0x1a625780688353) (w 0x209413cc2e30f81 0xa564358cb6850b 0x187215cc2b90af1 0x10d42e742bd86c2))) (q (q (w 0xb6e20587348597 0xcee26e84990df9 0x10221a9ca4f0141 0x59c050435b87ce) (w 0x22dc0318bc082cf 0xdae31c824480c7 0x1021d9c1f912d1 0xe34364868b17a2)) (q (w 0x3c021881c8083 0x1cb425383410c32 0x7a436f40438fea 0x9e30d802683d3) (w 0xe3601a8039048d 0xed621184270a31 0x71c121895b062d 0xf2613d85788487)))) (q (q (q (w 0x1ba21f7c50b0a65 0xde01b803912c2 0x19221f8c41b0b39 0x6dc0054403899a) (w 0x178c23187fa880b 0x127c08183008813 0x4605680108603 0xa6a045c3430115)) (q (w 0x1a542a740ad8136 0xa562868294881b 0x24d220cc4af0cad 0x5c4b7441b894e) (w 0x10ee2ab86e2884f 0x270a228c5470ae9 0x155c3bf44538772 0xfe252803e88eb))) (q (q (w 0x99a0e1c1c31141 0x30e4644426785ca 0x123e24d8ac2890b 0x1962249c3871885) (w 0x2ecc34744b18d9a 0x129e253850e8997 0x135a05cc16f0171 0x1db40ce44d78772)) (q (w 0xaa601382a8833b 0x3a273c61b001d 0xe8c007450b8c32 0xe6e1cd800e8747) (w 0x3a1cac395001d 0xe7400743a98752 0xe7e1cf800e873b 0x3a1d3c3a7001d))))) (q (q (q (q (w 0x173400743a5874a 0x3e30b800e8a1f 0x13b228cc6070ba5 0x55c05044ed8c0e) (w 0x50e0a180a082af 0x282269c4d30141 0x21405044cf899e 0x134626880a0810b)) (q (w 0x2820d3c1a70141 0x55405041ab8356 0x3c607880a082ab 0x282041c0830141) (w 0x67c05040818102 0x5860b080a0833f 0x2820b1c1630141 0x52404340a182ba))) (q (q (w 0x5260a481b4810f 0xb0428c857318e5 0x18a429f853b0dea 0x214151415d8a8e) (w 0xa8e28781a4836b 0xb0617c81db0619 0xd9a28dc3a3001d 0x61e1d1851b030e)) (q (w 0x121a24ec49d12e1 0x153e04a853f8652 0xfe20d9c5730365 0xda22bac01d0026) (w 0x59a149c1630526 0x2040b145778102 0x2860a380a082c7 0x130c03c83c10865)))) (q (q (q (w 0xe7405440798b12 0x7c3e04147873e 0x7c51e44338ee6 0xf5e1eb81668b1f) (w 0x1812143c2870fb1 0x287452e459789a2 0x9ec20f459980aa 0x17161b88a268b3b)) (q (w 0x171e3d582e30f99 0x153a2e4c0f9181d 0x17c45da43d787ae 0x6c415483b68b9b) (w 0x174e41282e30c5a 0x17ae3ec86010f81 0x23ca2fbc2f905ee 0x59c303c0710106))) (q (q (w 0x1f6417285d28c2f 0x1f041aa836f06e6 0xb3c25545d3801a 0xdec19180f9026a) (w 0x232406882f706aa 0x58230cc00d0f82 0x13b43ec81430652 0xedc304836d013a)) (q (w 0x174c0d386190852 0xd543e088c901a2 0x31d22e9c5f5001a 0x1d43e046099176) (w 0xeda30cc37b071e 0x10741db461b8362 0x186c39a8103093e 0x1f0441280d1109a)))))) (q (q (q (q (q (w 0xedc31581a30742 0x23cc13e8368883b 0x28c0a480f102aa 0xc1c07b409b8136) (w 0xedc04d80a9033e 0x13b400a883a8147 0x152c424884d02ab 0x97c2b0854d0aa2)) (q (w 0x28c017802304d2 0x6040be87c106d2 0x1fac38780a9033e 0x26c39a80d10476) (w 0x5544244023876e 0xc6411c854d0a96 0x17d411d87eb0e1e 0x28c08987c08147))) (q (q (w 0x26e04d873501a2 0x139c2ae80730aa1 0x269404d884d16d2 0x6ac004802f00be) (w 0xc1c01181ab01ee 0xa6c0d04023876e 0x10740118265035e 0xdcc1724023876e)) (q (w 0x182404a87a70046 0x12fc26a8aba8047 0xdcc0a18161001e 0x128420485b303ca) (w 0x212429784ed0ff6 0x27417881a102d2 0x45c16382e505c2 0xc4c3d387c10e1e)))) (q (q (q (w 0x9c426800d0046 0x17e16e81a08047 0x20ec3b9832b0ff5 0x14ac21287d88137) (w 0x341a0873506de 0x3de13a83648147 0x13b41ca83b70342 0xd542ea85f505ca)) (q (w 0x2262089c7a706e6 0x203410d83ef0ad6 0x14442e882910ce 0x4a41b980fb0822) (w 0xfc26184c10096 0xc740ca80db0a56 0xdbc3ec404b8942 0x12c39a811302ab))) (q (q (w 0x1fec11d87eb0e1e 0x128405187a70f82 0xc3a025c7a70ff6 0x15cc37841139462) (w 0x26643d341698a76 0x9c426417d86da 0x6bc16283b68473 0x9961cd83430dde)) (q (w 0x23cc078831b02cd 0x2041cd83d100e2 0x143c15c854284d3 0xa6e02a83f884fb) (w 0x2afa03cc45b00f1 0x13e215cc773192e 0x125c56c42c5832a 0xa74015808685bb))))) (q (q (q (q (w 0x50c1b342e1853e 0x3de1d280f685e3 0x1b7a178c3a705e1 0xcba0f6c1ff03da) (w 0x7e40f441ff8752 0x7e607a83b283d3 0xc4a18ec6211075 0x6ac054432b805e)) (q (w 0x2c040a180a886cf 0x133c0428166874b 0xea62d886de874f 0x203443480fb157d) (w 0x1076249867c8823 0x822212c97b0e59 0x85c417432b8656 0xcb429c837b0736))) (q (q (w 0x3e43ff87b9065b 0xcac18980d10246 0x36412282b1041e 0x25ec39684a5032a) (w 0x71c0f4876b05a2 0x20dc3f287030622 0xcae261831d1072 0x116e40e82e30a15)) (q (w 0x1ee441d831d1072 0x2ef440e449f8672 0xcae24f832a8983 0xf42dc84df1039) (w 0x1f9438188690afe 0x133c42c881c899f 0x65427c885b014e 0x3ec37d44cf894a)))) (q (q (q (w 0xb4406c8a8b099e 0x1ee43b584a5032a 0xd3419c834b0e5a 0xcac41b831d1072) (w 0x133c06987ce89ab 0xb443f28a8b042a 0x133e0ca84a501b2 0x48c36f80f90659)) (q (w 0x1ee452b80d1005e 0x216c122820f099e 0x1c0c2528195184a 0x71c18e88390fca) (w 0xc440f4876b05a2 0xcac41b84d5084a 0x19dc36f41e984b2 0x91212cc34d0bd2))) (q (q (w 0xb3410a80fb150e 0xdfc06882a10246 0xea406c8307036e 0x1f943818a650f72) (w 0x9643968195094a 0x7a441b86550ed6 0x7a40f6831d1072 0xc4a0f4c83b0c4a)) (q (w 0x189c0f480f3093e 0xb7c0da41e99076 0x20e422d8626836b 0xdec00341ed8c42) (w 0x1f4440e80951416 0x3427a81a70ed6 0x1ee4313850b0e5a 0x25983da)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16978976813),(2,14942159955973048942596),(3,57430728660685926445711401),(5,1327236),(6,12282306713),(7,130856783429758),(8,1207009233309114377),(10,11510674742889784902822207281020213181020966649862),(12,4169419054460313083910),(13,31133566421669003875655704),(15,544996034964021289),(16,74962256316237807839781032),(17,623979210676174396651887337569),(18,534850550051423518200377278596),(19,2039961),(20,139100771770537),(22,1032288),(24,544992185599729686),(27,12214247431),(29,125907236053036),(30,508967238280519721),(31,4464548945240216772628),(32,171513280337053633236068994391518920982534),(33,42041460251318927367523148084277968993),(35,508929300297293829),(37,5111662450543832526097577895796765),(38,544992183720534057),(43,9740061028098951421956),(44,866596112242148767599620784158),(45,9740205152083120300036),(46,7969822190145161535621),(47,70125113921492577328242790),(48,16980484140),(49,5030572432557897206616118776725624),(52,905324142563369062),(53,905328540744228966),(55,9187509983536232071320),(56,102815276302364),(57,9298059802901660622945),(58,391847256133115929),(60,3726679194389281349661),(61,8191345279406278180960),(62,1769956439830863876),(63,56631627227181),(64,79724055724060),(65,77524495597596),(66,112709404557340),(67,918813498284212253),(68,436899197540237344),(69,100616455315609),(70,138550814613673),(71,14622846728855223835016471802762297348),(72,508963388110790701),(73,98966247776308),(74,10268876828),(75,9150666052577034305639),(76,60452489658759507140681768),(77,138545176576040),(78,11879653534),(79,132506789388390),(80,6862909458231684333596),(81,76169078905214284947955741),(82,32039854976030800305553436),(83,4169401060405654298641),(84,11678236816),(86,12550791331),(87,62129588461638),(88,1245208),(89,1080989817804554284),(91,12550848663),(92,970583378695953354829417086982),(93,172882219830615483759781057263057492049926),(94,4169401032363879833612),(95,102816552403095),(96,1116976276981882953),(97,69826371133531),(98,88520954478620),(99,594277717746996138682736648340),(100,3732381839167863971423395856703541),(102,314470925711955410301290455071),(108,3246811622151735681029),(113,980486899010303960369809113182),(114,4686017992406457573417),(115,6198678032446048886824),(116,1080989816798257264),(117,16711483432),(119,104466155348131),(120,10000310300),(121,12147925020),(123,102816082280492),(130,136351723749416),(131,1135009370879803447),(134,792727003912568876),(135,5638727773255976118991888419274760),(137,1135008273315037228),(138,16711024680),(149,127558718529717),(150,1974398),(151,9297969753444739031048),(152,14499631789826468495405),(155,132506923606118),(156,12148056108),(159,1031424932129742981),(160,46857153055948558150017808277369405452),(161,102815008776220),(162,1121497474567315558),(163,12818972798),(164,5940563244048148340765),(167,54982024544300),(169,1085493417767387180),(170,138550947782685),(171,88521089064988),(172,819721659145199670),(173,572019278774394921),(174,616563357873022722258257305702),(175,7010591510957185433702),(176,990879889287708700),(177,8117288053044708474908),(178,5608382222087343235096),(179,990879888884989980),(180,9187546029376956579942),(183,4686022487209253994527),(184,4685909894469521956895),(185,99516675170390),(187,52230493741087),(189,2576145825246059591096928267739142),(190,1135007721679446061),(191,109959283679257),(192,101167351996575),(193,138550613057580),(194,972878135094714470),(195,1071959527933329505),(196,136351589531688),(198,3246874671996763054100),(199,240175178659952687695150686214),(203,4169419064355917733913),(205,13903864545800483934175238),(206,153824579249678422226763875296338637881350),(207,10805829660),(208,11678261401),(209,11678261344),(210,130855306838118),(211,10805780508),(212,8412535022570846322785),(213,10805714972),(214,10805313564),(216,10805780576),(217,1067482319873966182),(218,9334975835988673527836),(220,252553672100155831744236429318),(221,6641399890215078125620),(223,172874409642458299592860310575022950367236),(225,1139510773363253300),(228,2150158270166174178968100162125830),(238,2089338279058619450611052665053190),(242,61026586763311),(243,92919806844972),(244,15302303844),(246,139103522553911),(247,12147916844),(249,99517144924204),(250,92919806599212),(251,1139511321240215576),(252,12148088965),(255,828762948495523966),(256,102261359812637),(257,125905155432492),(259,828762948092756070),(260,8412471993069535789101),(262,12550856858),(271,10846928735012546469922),(272,10847144907794660253730),(273,12147007516),(274,15906676780),(275,508966135212187695),(276,92919941062758),(278,247727119315263513),(279,100616656707686),(280,100616522457190),(281,100617059360870),(282,16107511920),(283,57430876338229554359500903),(284,16912687224),(287,2068993968221652408009572623859716),(288,21103786600416929169904152490723713030),(289,54707140185217867249352729),(295,4685981958111478079547),(296,104465886945382),(297,8855337975371818467431),(298,9335119980310385508393),(299,110513200898150),(300,9335079376990607999000),(301,8855009179061231296567),(302,125356808249373),(304,41210936212193543456770558058296451175),(306,824242852904878124),(307,76473007528166305584783404),(308,623978303834127629104200384540),(310,508965588677648429),(311,91820294217736),(312,16978903068),(313,1139543212245155942),(314,102816082649132),(315,102815814148140),(316,9297978738108904775767),(317,129205167022124),(318,71335294218790557849731174),(319,6715425560590312808500),(320,508966138030694417),(321,837765199679471661),(322,1135007170179309665),(323,138550612279340),(324,34156139337730739493044241),(325,14622968401028111501580779956870447108),(327,490932494578032665),(328,9226532002321823607861620923891650213041787682820),(329,544751048161878524514095431708),(330,15906676848),(331,586852796892969315702892265545),(332,136904768544952),(333,36574175444392491486617625),(334,1062946280492531756),(335,1062946280492335148),(337,1058455874735947878),(338,842274297670336615),(339,12147064860),(340,623994322396507038506008633397),(341,62129655382063),(342,54707472334699234614026265),(344,202684525636165649),(345,33234391607641687138567741359675121670),(347,842266049990410284),(348,76168525178627950473584657),(349,12148088995),(350,129207985283116),(351,3578997135614587117588),(352,454896001514545172),(353,12147064853),(354,3579091739248066535449),(357,125907571097644),(359,1134976933206695991),(363,16979787800),(364,29319919509887622217760797),(365,76171513870958654168563757),(366,4686017983609626615888),(368,71334150421572197374328861),(369,572023679639806007),(370,11879653420),(371,6789163018731337588780),(372,130307497500716),(373,16174686252),(374,9335110950026218864684),(376,102815008538652),(377,16174686366),(378,138554170384412),(382,454892702174224403),(384,4464535452035131424793),(386,67076987772963),(397,15705284636),(404,14831845404),(410,74960780085759623610294369),(413,70122383560138450501558297),(414,1031434826929086567),(415,1121523865061089461),(419,855785096552513688),(420,136901479964774),(424,905323042246492313),(425,12282404892),(429,8560226109437798056039),(432,130307900350508),(435,95668317437980),(437,1338775221753954270346432236093444),(440,139104127639596),(442,9298240007368015970349),(444,12282241176),(446,14610105065593773359110),(449,69826572148783),(453,19042721724462630468452358),(454,2751758343),(456,572010482681241625),(457,12819325072),(458,12819325054),(459,102816619552812),(461,12819292286),(462,12819226750),(463,12819095678),(464,842274297670394025),(465,105015911309438),(466,102816015319068),(467,923325894473646108),(470,89070710726742),(473,99517144924293),(474,55530773651492),(482,1459208065542299652),(483,1459221259950268420),(484,1071986469458370604),(485,16175112393),(488,129205368479788),(491,4624934148539240101460451114352668),(494,179226167279687),(495,179227241021511),(496,179227241136199),(497,1638599),(498,128106528039079),(499,1630311),(501,842273746370895916),(503,60480052052003),(504,132506722279629),(506,3246955758233149841433),(508,4464621025926817808392),(509,463901001746030614),(510,842273745900666924),(511,1121526064956866662),(513,16980221996),(514,1081379),(516,9298059795204877852720),(517,76171513870944906582007833),(518,99516876259372),(519,163424709612943488351884935172),(520,79327478218552407731730939966573168577264676769939460),(521,11879563308),(523,33853944816848729199362092),(524,905311496300576901),(525,4464440851152645595156),(526,314470621930798348122330365958),(527,1917132),(528,4685981958111478079526),(531,2804229396312858165257),(532,855776848671612972),(533,1139538264442970156),(535,727939572995847766944275300386),(537,9297978760648893251687),(538,15369281580),(539,136902688047206),(540,172882219931975525601450706233691924987910),(541,127558718087212),(542,16175177957),(543,8744810659159710703764),(544,247727119315181573),(545,139100503080984),(547,1139547060871864440),(548,2292174757820739162940200003551238),(549,3763460089245669244944),(550,21103786568222931218296436754846187526),(551,16711745608),(552,9187509981886025072742),(553,3911115109379162546180),(554,118759403888793),(555,72542928419496121703514144),(558,172882219891447854267765631997889447329798),(560,153824413177316021212194034775603890225158),(563,508966136420106257),(565,508962289672888361),(566,125907840032812),(567,10967246628987793886212243917952385028),(568,16711581748),(569,60452932380617276169920564),(570,1062975418691510316),(572,129757943210201),(573,1117018613817221240),(577,990910678767517844),(578,14499438113599665651716),(580,104466155331628),(582,279807698323239254125569097734),(583,455617247499285302854078357577),(584,3726571092053426774041),(585,69822679752751),(586,4685981954812607651913),(590,3210062261836507676680),(593,3800425643785031442457),(595,172883549261455172962130883881838143807494),(596,14564270176),(597,14563876960),(600,272377942098587924779252301840),(601,1135017067461533751),(602,125907571744937),(603,16175177772),(604,21102833228116449685305636521641033732),(608,68912461503728007239639060),(611,14832738400),(612,8892393618947567968358),(613,2069038538899434124020427308343300),(616,16980353052),(617,139103053651996),(619,2150175606163239298657937596350468),(621,3579082731499055996953),(626,328789163828887577),(627,2039934),(628,14966571105),(629,8707655929244058427436),(630,1135043461646377057),(631,8560194570494699405465),(634,102816619372588),(639,14832771168),(640,120959769190533),(644,9335110950025614884908),(645,2072702),(647,131407411134566),(652,1080995317913337983),(653,1071978769655718014),(654,1974358),(661,3579064696205866115094),(662,819748051987382316),(663,7416419872882147139732),(664,2576145825246059559571730876145670),(666,1139536611148349484),(668,828762947690086502),(669,130857454583910),(670,130857454321766),(671,972885281584447516),(672,12819292304),(673,130855172620390),(674,9150666052578913615975),(675,136904835899494),(676,128108474212454),(677,128108473950310),(679,972885281919991836),(681,128106594902118),(683,125905155678252),(685,824251651749429349),(686,136902688047273),(687,9150666052578913353831),(688,100067035111527),(689,7010586989207562256392),(690,131407411535974),(694,2576138397303592392389723393949762),(695,131403116503085),(696,743134073442320409),(698,4464621025926817423365),(699,8117288049746173591580),(704,1058473471150161964),(710,1058437182904361004),(711,70729687475709145451913271),(712,436897548205547551),(713,16980344876),(715,16980475932),(716,470472526531647616034493693977),(717,70124191552760394246045740),(718,112162736791596),(719,132507057823788),(720,125905088454700),(721,761192459732680849),(722,30239120105491),(724,1031432078149599276),(725,1062975417483051052),(726,12550692908),(727,125905424130092),(730,16107159664),(738,139103992283180),(739,6863008520379243962426),(740,680113370842275927),(741,572007186361409558),(742,454903698096021509),(743,125907571605606),(744,127556771430439),(745,76168562324339121931591716),(752,125906363687014),(755,10872717379),(756,99516071059500),(757,1135000021675491382),(763,1135000021675450419),(768,102816619503718),(771,1135009919897272348),(772,1135008273315209365),(778,1783450743219552262),(779,76170444045375171390177308),(780,9298019303488617881625),(782,129757741097004),(785,16980516960),(787,2072672),(789,2039904),(790,1974368),(791,10847144917140509089826),(793,1751958535203815490),(794,14499438098204019703812),(795,14647012050793696116740),(796,163424709428498568361369796612),(797,1806001730732261442),(798,1751925545827958790),(799,15089733908562725355524),(800,1841997538375368710),(801,139100301426740),(803,3252489),(806,4685909892270431715350),(807,2576145823432338784248462668177414),(808,1765436344710070278),(809,38387564191818936610004998),(810,12148088876),(813,163418362088262686699541282820),(815,1044904939383906359),(816,3252503),(817,138550545178669),(818,9335083922379731206188),(820,69822948040727),(821,139104127385644),(823,3252519),(827,101167217795116),(831,99516675170328),(832,3219821),(834,16980025388),(836,4685909894469454635033),(838,212945636025510547506212257796),(841,1769972933713297474),(842,16711589932),(843,3318085),(846,3252551),(848,1085496718383685828),(849,139100973129772),(850,1783483732595408962),(852,1062975417483550822),(853,16107044904),(854,100617461989524),(855,16118674464363145176791989469168418820),(856,3911128627874894463004),(857,13355991172),(860,1580821749363736642),(861,8781695070277611102244),(862,828762390618603548),(865,29015916919840063881347078),(868,38083487868848175575072774),(870,6913015815),(871,109962035494984),(872,92369849450536),(875,89070643478552),(879,125355198283876),(880,12349513772),(883,1121526064956604518),(885,786518),(886,837725059920863261),(887,100615582777446),(888,1121524964639948902),(889,508962288599146537),(890,8560181062994285052006),(892,436900846807261205),(896,3247018787734594723859),(898,10872717398),(899,508966138030661649),(901,131952268050544),(902,12214730806),(906,454892702778204165),(909,72844532901276803496353812),(912,2271870064389612059857854522441734),(915,129757741654118),(917,127554489729095),(919,2576168106353156470943016139489286),(925,842273745900716076),(933,3800421136337113128968),(935,8560190070193539817574),(940,36574175471429481541214244),(948,15369429173),(955,12147957804),(956,1085493415284359212),(961,3800484182882397790244),(963,104465886863513),(974,252568181017997329590995107856),(984,486444288650280980),(996,1472735358306844738),(997,572013784303362101),(1003,12483231802),(1007,15705350341),(1011,2048766029188765713325400594104324),(1017,436889297707253777),(1029,6715348961458999623708),(1030,262470491963644309505084358662),(1031,34155733468820477449601055),(1032,19042278908019373257129990),(1033,396351403905458184),(1034,14462819345579271913478),(1035,1139547061072363564),(1039,855784545454309478),(1045,14622988732959850749964353413442600964),(1046,215421515808933400127878594564),(1047,21103786600415719469222205375257903110),(1048,4649088469414571253801),(1055,1031433177661751398),(1056,94019519832167),(1057,139103590490214),(1058,262473817026188621641226010630),(1065,83571004678233),(1068,3579078226250094084125),(1069,4169401058205892870173),(1070,508963389318815791),(1071,12148088997),(1076,262470491963644302907209203716),(1078,100066430844982),(1079,828762947690102886),(1083,109961364316249),(1084,15369412773),(1086,1139547061073256568),(1089,4685909894469454659609),(1091,129757741818020),(1092,15301369892),(1093,129757741351045),(1097,163424709797464981081071755273),(1099,30529029805961730265759748),(1103,15369412756),(1104,12080578612),(1107,102265454100538),(1108,1482921),(1109,572010484828921881),(1110,125907571646628),(1111,8560181062994285076582),(1113,98966919217204),(1115,136350314561656),(1117,101167217844387),(1122,7010605022307299950695),(1123,56631627382820),(1124,30240126828564),(1132,102816686727318),(1134,1031445275444060308),(1136,572024229395619902),(1137,1139539363417735222),(1138,810717758425391156),(1142,255035597656455968619560566788),(1143,855786745819758631),(1145,16912760964),(1149,69822948237334),(1150,69825297104947),(1153,4464621025928092917792),(1156,59380540940324),(1157,132506722279588),(1160,127558718136453),(1161,1031432078150107238),(1162,250091091570799508456984330244),(1163,2576138394884965890809283632824326),(1164,3691397127),(1167,4169401049959085973529),(1168,125907571744870),(1169,14610330273066020192322),(1170,4464440851152175808532),(1176,1062975417483559014),(1179,3578997135614385790996),(1180,136355146989688),(1184,14966800539),(1186,572019281996062790),(1187,4169401060404647690265),(1189,125907571646627),(1190,454892702174330888),(1191,14794797680813739851782),(1193,1071984266005733478),(1194,454893802491289620),(1195,30829600855720030204313616),(1199,69825565515829),(1200,30240126844950),(1201,16979435613),(1202,104465886789671),(1203,454892702644117512),(1212,12550856874),(1213,1482905),(1218,8154005878263450771488),(1221,4685909893919765954589),(1222,463904850171043881),(1226,4381396661448205424659760448610342),(1228,12282405017),(1235,905319193217540233),(1236,391843407506751513),(1237,572019281996062758),(1238,8892393618947433750630),(1239,34088551882790),(1240,34088551882774),(1244,436896994691325960),(1245,172883715272957970601425144716768766377988),(1246,14647012061241271173124),(1247,7379517368187006689334),(1250,455615131879105472055818780759),(1251,65289410679057909309161617),(1255,12215083159),(1256,16711590036),(1257,3763523139640452431888),(1260,508966136889843753),(1263,130299711848496),(1264,2150098839976533167854894152990724),(1265,2576145827663652890332513010057222),(1266,1116983428169965688),(1267,571987392601645097),(1268,508929300297359377),(1271,4649088468861728432169),(1272,328789163828871193),(1273,130848729391143),(1274,3579064689608527872017),(1275,2576128492272046993798200480104454),(1276,1121522214451314790),(1277,572024230469492798),(1279,4686017986908497043529),(1281,131399223705648),(1283,572019281995743291),(1286,12550750352),(1289,455617249491385008288717545480),(1290,486444291670253609),(1291,1139541013222031412),(1292,12349513890),(1293,48380189507591),(1295,139103993372892),(1296,13221798050),(1299,16980476000),(1301,62129588445220),(1302,572024230469492830),(1303,224307217875015),(1304,138550613155884),(1305,4169401061505165926417),(1310,128656552034344),(1311,69825498406943),(1312,99517144965253),(1317,508929300431577105),(1318,1182071540700702368564615520339482680095801350),(1320,1139542662825353328),(1323,12282405012),(1324,48380659310599),(1325,131957301051450),(1326,328785315336847385),(1330,12282405028),(1331,59380406231075),(1335,102266795630643),(1336,1139542661884936250),(1339,3246811620502199762961),(1341,16913350860),(1344,88859811120687052333850632),(1346,454889953395154949),(1348,38387859321727309370916881),(1350,1117018613817319544),(1355,125906229436460),(1356,3579064697305511960584),(1358,69826370822199),(1360,59380809375812),(1361,277332120402588647808542720049),(1362,61026049794084),(1363,436899747295649815),(1364,58830650449961),(1367,125907571646617),(1368,572019281995718711),(1369,572024230268117079),(1372,1085471976150343840),(1374,16912916504),(1375,3579064689608527888401),(1377,455617247499249268558494621769),(1381,508935897971236902),(1384,463919145969852438),(1385,4169292948172920094745),(1386,91812442480676),(1387,125906430894243),(1390,486445391383273513),(1391,3578997142212260896793),(1398,10967246599276628074597917686899982340),(1404,572019281995808830),(1405,4685981958111478079561),(1406,4169401061505166286880),(1409,16711630906),(1410,12349513765),(1412,34155954829757059216777233),(1414,4685981960860659884105),(1417,454892702644117542),(1418,119990389043694981643026436),(1423,2211032740307306796879088460021764),(1426,4685981958111746252841),(1429,982944339723124794798035222532),(1431,463918595274367001),(1432,12349513749),(1435,900816142943199364),(1436,463922444571959369),(1438,62129654865929),(1439,138546988720223),(1442,486444289657053225),(1444,119989614136321549866778630),(1445,22972247214591635689095172),(1448,7969822189595405746312),(1451,10403119255),(1453,1135033012326801570),(1454,4685909893919766347805),(1455,436897547735506965),(1460,2039920),(1476,486445391383207977),(1478,138553834512549),(1480,101167217803397),(1482,508963389520125997),(1484,119307279974472),(1486,102816686727334),(1487,130299712094288),(1489,508962287793905709),(1490,16980475997),(1493,74958086829595815662329929),(1496,1117018613012013176),(1498,454917443333562373),(1499,65288783480757152201777297),(1501,900782054391349315),(1510,69825498644547),(1511,1135006622772568213),(1518,2068969203979851894350259825983492),(1520,69827176415279),(1521,125906229420180),(1522,819754649326493750),(1528,21103786607843360405955800021114101766),(1536,572019281996038214),(1543,572023679639805974),(1546,132506990715081),(1547,486444288650321940),(1548,217707194974236),(1549,8892362086603887812806),(1551,1080963427244089456),(1554,29319845722903629657219089),(1555,1116981778298609784),(1557,8449581673792694198408),(1561,125906229436456),(1563,67627213692964),(1566,3579060193707361017881),(1584,55531578957860),(1585,69825498669118),(1588,8560081976655523119113),(1592,1135006622772535324),(1593,1062977070777671843),(1595,508963389520060457),(1597,7382818883),(1602,7248584771),(1603,7969714099905478328343),(1606,1135008273315151900),(1608,48383880929287),(1611,138542156292119),(1612,572013784035156041),(1615,1116992224263053432),(1629,1004351101254287382),(1632,104465887043750),(1633,855785096552423587),(1634,100617461006376),(1642,15705120965),(1646,508946892819054609),(1647,508963387439702057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c0da802f02cd 0x1b7c20f80810356 0x1c413d83a50826 0x8344bc83970286) (w 0x189a0dac1ed0f72 0x20e431288370086 0x10e0f687b90c42 0x1ae1bd8a0700d5)) (q (w 0x2f430a84050c6d 0x1c0c0b380770106 0x1f441c18a3f0fca 0x189c2858837036a) (w 0x354068862509a2 0x7a43cf825901ba 0x45c0f687b906f2 0x10b4586407784b2))) (q (q (w 0xafc41683c7033a 0x190434c89250536 0x193205ec4a513ea 0x1a7c1ef881d01fa) (w 0x27d430a86370c82 0x7640e580bd094a 0xe0c03b82f9061a 0x1e7c0da87d1147e)) (q (w 0x188441c825903d2 0x142c3138625106e 0x14da07ec7030fca 0x14c41ee85e3047a) (w 0x2f407e824f0b76 0x7640e586410d3e 0x1c0c03b830d13ea 0x28fc17c84a50fca)))) (q (q (q (w 0x20dc0da87d10706 0x189c28582590c4a 0x188441c81e90f3e 0x10c035834680ef) (w 0x1dc3b582e50682 0x96408b81b50fa2 0x1ee431288370a16 0x7a43cf800303da)) (q (w 0x189c27a81a88087 0x1de31088390a16 0x1e7c03b836f0fa1 0x1de396804303d2) (w 0x7a43cf80db0981 0x1ee42ce8978817b 0xdbc3e88403017a 0x10c03b81e90f3e))) (q (q (w 0x1e7c02183730c4e 0x20c005404383d2 0xf5a03bc1670b5a 0x2f619484ab012a) (w 0x1ea07ec1430525 0x4ec0b084011282 0x12ac04a854f017a 0xd041db419d8652)) (q (w 0x3dc05441a985ca 0xdec0648146836b 0x6ac17783b68193 0xcba0e5c3a1074a) (w 0xe840d141d98746 0x68e1a0838f0352 0x251a021c0431075 0x31405e41e9832a))))) (q (q (q (q (w 0x3163138734817b 0x5820f6c22b03fd 0x6d20ffc133139e 0x1ddc39941b585e2) (w 0xd3c3df422b8d2a 0x8043c9423d8d7a 0xa4e1b687d884b3 0x2eda150c7870825)) (q (w 0xdcc45042bf86aa 0xbbe484804285bf 0x66c0b6816b0645 0xc82178c2f7044e) (w 0x74410d81bd06be 0x520dec50305ee 0x109c288401581b6 0x129401f828a8623))) (q (q (w 0x69c04a852e8517 0x6bc15f431386aa 0x142c3d342bf801a 0xc8609685b4863b) (w 0xc8e273850b1099 0x1e9a195c12d1091 0x10c285832b172a 0xd1e0758770865b)) (q (w 0x23121afc0031141 0x12143284379872a 0xd040e5437f8d92 0xc1c11e41cb872a) (w 0xbfc1be88ec847b 0xd2c582890885ff 0x4b435585850ee6 0xcb6021850b065a)))) (q (q (q (w 0xcb40968c771091 0x1dc2196c0430a16 0x17a1acc35506b2 0x12bc2978b51013a) (w 0x146a02fc06d0aa6 0xeda036c4e90ade 0xd541ca80238046 0xb433187730fb2)) (q (w 0x258204ec1a70a16 0x1420786710442 0x1f0406a8507044e 0x1ec438a85130502) (w 0x198c2fb87d90396 0x1c3c3f587730e6a 0xb409686ab0b0a 0x142c02181df065a))) (q (q (w 0x20c44244005813a 0x10c1968005025a 0xd9a002c3730a16 0x1418e409d833e) (w 0x2361a5808c800b 0x142c3b9850b000a 0x21343148848863b 0x1ccc4f887f8865b)) (q (w 0xe6c56a8cc086cf 0x144f7850b0f82 0xc74168804303ae 0x20405040058642) (w 0xbe44de8c188143 0x17c417d8b1e863b 0x305c18680d915be 0x3243e0437d85fa)))))) (q (q (q (q (q (w 0x69c00683550852 0x26c44d38c868193 0xe5e1bd839f073a 0x160c2ed80890d25) (w 0x259c5a2819b0ca2 0x196c022801d008e 0x3e4067810b0266 0x760ed8a2b022e)) (q (w 0x150c00783d91975 0x7453d800f8a1e 0x84410a8825092e 0x12bc4ca8397041e) (w 0x69c1d387eb0e1e 0x4b442487591192 0x254064877303b6 0x26bc57689b0803b))) (q (q (w 0x3844a7865c8217 0xc7c0678175048a 0x4ce287853c81c3 0x3844b0820f14f6) (w 0x159c3fd85750216 0xb44648759003a 0x45c2fa87eb0e1e 0x21240ed81a7074e)) (q (w 0x3243b98043025a 0x143d38323012a 0xe6c003401d8a16 0x3243b9801d0f82) (w 0x142c3d381a7012a 0x3545a54007800a 0x23240de8583003b 0xbdc38a8909118e)))) (q (q (q (w 0x11a404489228193 0x3ec20786370512 0x74418580e18246 0x66e17b8715094a) (w 0xddc1e286970d0d 0x242446380c90b06 0xa2a064c2f70e2a 0x12940708199081e)) (q (w 0xc2e08c819a837b 0x6640c882ff06fd 0x3545a4830b0336 0x1c5406481d1037a) (w 0x326281885d05ee 0x3240cdc4a31049 0x212400287eb0e1e 0x1cd401684a5025a))) (q (q (w 0x1e9c0218323000e 0xe9c53d40c98a16 0x7d4479418b8316 0x49c02282630b36) (w 0x6f617280d10316 0x6f409181990515 0x26c410782af0266 0x1fec2a98c9712c2)) (q (w 0xfda0dec773094a 0x1a6c02c83e1023a 0x3ec5a486350d6e 0x6e207dc1d10206) (w 0x25844d887f3055e 0x232401f80fb024a 0xfe25282f70e2a 0x22402c83c10d71))))) (q (q (q (q (w 0x40c08d811907f2 0x46623184a501fe 0x19041fb800f145d 0x1c3c0c8811f0316) (w 0x5dc406411d81a2 0x240c57e808918c2 0x83c157837b023a 0x4644b089b10fe6)) (q (w 0x118c01f84a51456 0x3ea08cc70f0fd6 0x18bc4d840fb81fe 0x18d433680fb12c2) (w 0xfc06a811903a2 0x1c5406481bd08c6 0x143f5870f05ee 0x1cd4252812d1092))) (q (q (w 0x1e9c191802d000e 0x2a201fc0430a16 0x6a40cf81ab03da 0x1f04064c39b0682) (w 0x142c0028773007e 0x325c3578376807f 0x110411686370d06 0xbf425287eb0e1e)) (q (w 0x9a207dc7a70e6a 0xbe43ec81b50356 0xfbc2ec824481ff 0x64432841198426) (w 0x118c10b82d50112 0x18d44348a5d13e2 0x212451581191696 0x2424463842d025a)))) (q (q (q (w 0x76c25287eb0e1e 0x1f0407f871505fa 0x4663d3873501f6 0x46e07c811b0ac5) (w 0x335453d80850889 0x178c2ef84590af6 0x21618d82cd154a 0x17ca08dc1db0235)) (q (w 0x1a4431e84db0976 0x14542c18453078a 0x28ac5ee850714ce 0x2140078824823b) (w 0x1fac387820f023a 0x176c044400f8ff6 0x28ac5a58869168a 0x318427e408583b6))) (q (q (w 0x224229411d88be 0x141c53385150bb6 0x91c08f811d010a 0x46c55f800f048a) (w 0xbf425287eb0e1e 0x28ac18687150f82 0x83c395400f83b6 0xfa452e891f0ace)) (q (w 0x4640968849001e 0x3ec3e0839b01fe 0x1cd401f823b03b6 0x1e9c002802d000e) (w 0xc8c2fa80430a16 0x10a407b81a0800f 0x141b78259072a 0x1e9c3b980070086))))))) (q (q (q (q (q (q (w 0x154c277400f8a16 0x142c0078734807f 0x5405187c0801f 0x3c252812d1092) (w 0x1e9c3f5870f005a 0x1dcc00383230086 0x47448a400f8a16 0x209424b885909ae)) (q (w 0x35c0a8814d1206 0x28ac38788c901be 0xa9439d401583b6 0x212400a87c10686) (w 0x1e9c39a812d0402 0x36c1be40158476 0x76c00a84a5032a 0x1c3c1918007001e))) (q (q (w 0xb4021850b0f4e 0x18240f94007800a 0x563b9800f8696 0x1c28581830e69) (w 0x325c0914085800a 0x6541618089894a 0x213419c87c1054e 0x3cc08940a38d2a)) (q (w 0x34408940f78146 0x213407b81950112 0x48a07dc0a30d2a 0x3e407b81951662) (w 0x3ec3e0839b0662 0x213404284a50146 0xb400386950a16 0xd5c3994005800a)))) (q (q (q (w 0x6a003c3590e32 0xeda00dc1db0f06 0xd1408240858542 0x3de0ab83688147) (w 0x2a8207dc3570eb9 0x1f6406865100fa 0x211a07fc40d14c9 0xcb45b481138c4a)) (q (w 0x46e1c286148233 0x26ec31b80e30185 0x10c2828507112e 0x1a4c40a40e3800a) (w 0x55e3128772823b 0x18940c1c2cf0e19 0x6e60018824836b 0x7b600281bd85c6))) (q (q (w 0xe3c1d0809d1571 0x1dcc1a086630fb2 0x1aac0f6870d0c4a 0x7b6355862d0232) (w 0x22a0fac2e30a39 0xb1c1798245041e 0x18943ec838f076e 0xd6a045c343034e)) (q (w 0x2a43fb89a70196 0xedc0a189ff056a 0xe3c4bc820d1042 0xd0c045855f0faa) (w 0x45c00d81a70e1a 0xefc1b6823b0bea 0x10c0ef8005118e 0x2a141098b4a8197))))) (q (q (q (q (w 0x1b340ef807f048a 0xbf456e85890a06 0x2b740018735051e 0x32c02181df118e) (w 0x77c04581b480ff 0x22e021800506da 0x22e04580031091 0xbdc1168441037d)) (q (w 0xbec54287e68197 0xc342c4828d0be2 0x50e0ef82fd182e 0x10c50a8c3701c5) (w 0xe3c4778244836b 0x6fe0ef836d0fb2 0x18d4630816f0ca1 0xa345338c37036a))) (q (q (w 0x37418481bf0592 0xac4065870d0286 0x1fac39a84a505fa 0x22c03f86250e1e) (w 0x50e02181df000a 0x19445338c630261 0xb240c889570716 0x50c4f88a5d0b32)) (q (w 0xac4065870d071e 0x1cd43ec84a505fa 0x77c312870f0fd6 0x1fc002804306da) (w 0x1344538407f8116 0x1fe1b6807f1092 0x18b4045c6271091 0x4640f6807f0263)))) (q (q (q (w 0x1e8c31287a680ff 0x27203fc07f0287 0xdcc03f41918742 0x50e4bd807f8286) (w 0x18940798a570305 0x60e002811900fe 0x1cd20b2c1650e3d 0x7d400241b58c4a)) (q (w 0x18944cc87c0837f 0x1fc08c81b5037e 0x1fc312808c836b 0x24dc1098b2a837f) (w 0x1624352845314ba 0x7b65548b89118e 0x1c0426184531229 0x27dc30941f58d12))) (q (q (w 0x16641648aa306f6 0x7b203cc49100f2 0x262c06c88c70772 0x129400285030d9a) (w 0x7b602181d7032a 0x2092123c2cf0009 0x1c3c06c83e903ea 0x140ca80431316)) (q (w 0x1e43fd41f5894a 0x262c12387c103ea 0x1c3c3f582b11552 0x55c0eb81ed0c4a) (w 0x6d42528195037e 0x60c00281190086 0x295c12d87bc80f3 0x96c002415781e6)))))) (q (q (q (q (q (w 0x48c07c85388307 0xce452b80d1183e 0x6540f681830f7a 0x50c39884a502ae) (w 0x46403c86ab000a 0x22c316807980fe 0x28c07d407980f2 0x2284001884c80ff)) (q (w 0x10dc1ab80ea81f7 0x228403c8043172a 0x188416d411981f6 0x3ec01381190476) (w 0x1cca07dc00507d2 0x466411897b1156 0x3ec0798a57047a 0x3ec07989d1000a))) (q (q (w 0x189c315884c8287 0x208a0a1c14302af 0x62407d41839156 0x6fe63b8042836b) (w 0x189a0dac079036a 0x1442680fb0232 0x1a44378c9e8233 0x4643df833914ae)) (q (w 0x23208cc0fb036a 0x3ec1a381b58c42 0x189c3b940fb8232 0x6fe0df807883db) (w 0x50c21b834f05bd 0x3ee07d81bf0232 0x2764426818906bd 0x161407d87f908c6)))) (q (q (q (w 0x2134313804300f2 0x50e45588248233 0x464013835f0e6a 0x2e540a241bf800a) (w 0x1fc1af87730f82 0x228403c8043037e 0x1fe08c862b0232 0x51615d81f90d9d)) (q (w 0x1fc1a381b50231 0x6d600187fa80ff 0x3ee08c80fb089d 0x2c403c81970085) (w 0x1fc08c802701f6 0x1e6c00281bd00ff 0x3ee002807f05c6 0xa0424585910895))) (q (q (w 0x30dc30685bf11c2 0x242408cc4dd092e 0x1e42c2800503be 0x65e0dc804300fe) (w 0x24242a9833b0f35 0x3438e80430b0a 0x19320dcc00500f2 0x26ac225879b105a)) (q (w 0x6e40e781e1043e 0xe0c14086150cde 0x1c7404985ff147e 0x1e44014800d0f26) (w 0x1b943ca875b0f4e 0x140218585032e 0x1e5a049c0fb00f2 0x62049c093036a))))) (q (q (q (q (w 0xb440218b130072 0x2e8c00b823f00f2 0x117c589896714ce 0x161401e86f30b7e) (w 0x1e40028c7705a2 0x194c00240178086 0x46200cc04300f2 0x1463b81d70b0a)) (q (w 0xf6021807f00f2 0x5e04980170f36 0xc3fd84a90a7d 0x3441b98ba3077e) (w 0x10c0ef80791192 0x3ee00187c08127 0xc3b986010fb1 0x3ee07d890906da))) (q (q (w 0x10c0ef80790b0a 0x10c23580170126 0x1e9a049c01700f2 0x24c00b81198c4e) (w 0xfdc08f82f0802f 0x3344fb89d315fa 0xb8c464891906e6 0x28ac64289090942)) (q (w 0xf0423182ab0502 0x1428985f11746 0x1fc02181df0b0a 0x17ac3b9409380f2) (w 0x2424049836d0006 0x10c03c81df0b0a 0x40c2e588448127 0x31443b882501aa)))) (q (q (q (w 0xc28387730ba6 0x24645d185131456 0xfa42c288c905ee 0x1e4002807f03be) (w 0x161407d80930086 0x24e021807903be 0x3ee23584630de5 0x24e03c80430126)) (q (w 0x47e00281bb00fd 0x47c3c8822f0349 0x1bcc2ee875b0b66 0x10c2c28463161a) (w 0x189c1f48079000a 0x5e00b80930f4e 0xaec0b983b30e09 0x5c002807f05c6))) (q (q (w 0x1403f82e30ece 0x34520886c8127 0x2f945c8886c823f 0x81a0cbc34b0576) (w 0x65c53281c71212 0x161415d834b023e 0x21ba08fc0790086 0xbc368897b1212)) (q (w 0xce45328a57038e 0x10c2c2811f0eba 0x24e049801700f2 0x6401a80390491) (w 0x1ed200cc07905a2 0x48a00cc019007a 0xdec379861109e6 0x30dc29c8cc301f2)))))))) (q (q (q (q (q (q (q (w 0xbc06884a50412 0xce45328a5703ee 0x8ec2c2897b0032 0x1e40028c7703ae) (w 0xf4412804300fe 0x1d8a00cc0170126 0x64313402f828a 0x1fe0d88350807b)) (q (w 0xf408fc08d0ee5 0x11ac021403d802e 0x6601e801900f2 0x18d433782210b49) (w 0x189a01ec6510c2a 0xe0408340938126 0x24c08f41078fb2 0x10c00c80fb002e))) (q (q (w 0x113c3fc401780f2 0x17ec2ff80a48033 0x1aaa03cc017000a 0xf4451e40938c5a) (w 0x9ac0f381c4814b 0x4f4173836311e6 0xbe44fd8163045e 0x1f641bd85410bfe)) (q (w 0x5c1a086270352 0x1f0207dc1ad000a 0x58e3138145820e 0x1412e832901f6) (w 0x71c63440fb8126 0x87410d88c9011e 0x5fc3fd87c1176a 0x26ac107850301b6)))) (q (q (q (w 0x10c2fa85d50a8a 0xf20d2c7eb000a 0x6360c6808f00a2 0xe1c03ac0751049) (w 0x1c540e881a5031a 0x1fec3e082f71192 0xdc17286270fd6 0x24c0bf80170346)) (q (w 0x63606d80050086 0x1c40d2c0f111e5 0xca40d686270c2e 0x31407d818d036b) (w 0x195408c40fb802e 0x164a07dc01701f6 0xe9c20f418d802e 0x21320dcc0170b8a))) (q (q (w 0x3ec0ab41bb8c4e 0x189c15487c081f7 0x17541b784290dda 0x10c00681b1002e) (w 0x12ac22a81bd8232 0x2f604980fb017a 0xf402281930241 0x23240e381d104c6)) (q (w 0x83c17b871501b6 0x69430b40fb92c2 0xe1c07d8329035a 0x325c15b89b10712) (w 0x1c3c00b82e50aa6 0x189c04687a70fd6 0x3ee0028043017a 0x121a090c4eb11e5))))) (q (q (q (q (w 0x1941e7840709fe 0xa7413b812111e6 0x48631382e50952 0x71c463801d1191) (w 0x12342bd85830242 0xf6410d80750712 0x16ec4a289ab10ba 0xbdc38a80fb0a06)) (q (w 0x23438787c10f4e 0x2f41f480170c4e 0x3140498043000a 0x1d60b18004803b) (w 0x72046c627001d 0xeda00ec0170346 0x1f641a0806b035a 0x189c00e807504ba))) (q (q (w 0xb9405e808d0232 0x760498005002e 0x7403f81bd0625 0x760f68093017a) (w 0x36c4aa86270f81 0x202a035c01d0086 0x2554186886d05f2 0x76c00b80d101e2)) (q (w 0x185c0a240758086 0xca40d680750372 0x74002801700d6 0x5ac346406b818a) (w 0x106c5da82cd105a 0x1d60ed89f1124a 0x1d403fc6270ff5 0xc3453b85f105f6)))) (q (q (q (w 0x76c44482fd01b6 0x1d60bf8043003a 0xb5409486c30249 0x27c402a80d1059a) (w 0x189c3fd870f0c2e 0x2360d6832902fe 0xc7417c8bb50f8d 0x10c50d830d0be2)) (q (w 0x259452e40bd802e 0x2045ab87fb0a82 0x3440b381610372 0xca40d6808d017a) (w 0x5fc035831900ea 0x76c44480c5002e 0xe2a03ac043003a 0x1764307860d02f2))) (q (q (w 0x2d2c0238a85059a 0xbec28985150b06 0xc3438785ef0be2 0x76c06d836f0c4e) (w 0x10c00e800505fa 0x46c1b1408d87d2 0x2f744f086371496 0x4f428a88c70a0e)) (q (w 0x3442438161077e 0xbe41c1830d0e2a 0x1c3c0da87d90bfe 0x2343138329035a) (w 0x1d4254806b0632 0x1417e88891456 0x10c00e81db002e 0x23a035c131018a)))))) (q (q (q (q (q (w 0x1fec3e0805502b6 0x189c51840758fd6 0x23ec143408d94ca 0x23431387c1192e) (w 0x4640628005002e 0xc0c25c406b80d6 0x19fa047c325064e 0x1c7452b83390cee)) (q (w 0x3c616a8466817b 0x1f0207dc3390dc1 0x55a08dc7bf0c42 0xca403b406b80d6) (w 0x17444ca4121835a 0x1f0407288c901a2 0x76c10083fd0c4e 0x10c0d884ab002e))) (q (q (w 0x7411d8567000a 0x49603580270baa 0x49408cc97b0231 0x138c412412580d6) (w 0x145449185ed097a 0x140ed87eb168a 0x5dc308413d8086 0x17b416a8291102a)) (q (w 0x160c21185130bca 0x18d434c813d078a 0x2654108863f0c6e 0x37c06b814b02a2) (w 0xff43e088c901a2 0x1c3c3f581db0402 0x6c425581170232 0x1400e804300d6)))) (q (q (q (w 0x5c092862707d2 0x1ac01381bb0262 0x138c2c18460824b 0x2d1433480cf008e) (w 0x23ec0858611104a 0x17fc1c088c913ce 0x1f643e081db14de 0x464045870f0fd6)) (q (w 0xefc3168627022e 0x1dc0ce83430a9e 0x4940d88329012a 0x1400b806b0956) (w 0x1b9200ec01d0086 0xd601a8039129a 0x104a01cc2e5007d 0x10741b5403f81fa))) (q (q (w 0x1ae055844c808f 0x9642f48677114d 0x1ca2045c0170086 0x2a02067c53105ba) (w 0x19b4328804f05aa 0x3f611c8734809f 0x1208cc7070039 0x496412801d04f2)) (q (w 0xb3c00e413d81fa 0xf043e4414b800a 0x10c1fb83f907c2 0x55e00e84630942) (w 0x4f40b1c4d10319 0x15041cc80a0827b 0x25427682eb076e 0x69c1a183eb004e))))) (q (q (q (q (w 0x4f400b801d000a 0xa7a050c1630e6a 0xe4c054827501ee 0x2a60cf81ab0826) (w 0x1f0400e81430009 0x2d2c28840f78142 0x6a209ec043112e 0x50e1a0838f0322)) (q (w 0x15041d780d10aed 0x5c27682510e36 0x1400e84a50bea 0x5de2e6871482d7) (w 0x43e0008049021d 0x63600288e50039 0x12454288130e41 0x10c00e84a5002e))) (q (q (w 0x12fc3e5816a8093 0x143b981430fb2 0x5c07b83530f4e 0x20920b5c0a10086) (w 0x1f642ff816b138a 0x1dcc17283410286 0x28400b80f7094a 0xa7a0a1c005003a)) (q (w 0x59c01f81a504ee 0x38a01fc6070152 0x257c38a8635009e 0x1451f82f9060a) (w 0x13e02182fd003a 0x3745a5818b15f9 0x305c5a2884901a2 0xfc2bd84b714ce)))) (q (q (q (w 0xdec02787d907a2 0x17f426c8c6317c2 0xbf438784a50632 0x50c0ed8c61097e) (w 0x5c07b83530f4e 0x10c002801d0142 0x13c40878b148153 0x15ac3068ab309c2)) (q (w 0x14142fd86610a26 0x129426286b10d6a 0x1400e81db18c2 0x26f435f40e38086) (w 0x2b742c580490be6 0x2a45168be10a06 0x10542fe84d918c6 0x1c3c18c8c6101c6))) (q (q (w 0x76c002801d0142 0x3dc1a987a70286 0x2e2024c043002e 0x1294002870f167e) (w 0x1f62054c693003a 0x183c1bd803f12be 0xbd4289857b0ad6 0x1e405485690a0a)) (q (w 0x1e9c00281db0092 0x28400b80f706a6 0x209201fc0430286 0x7400283b505ba) (w 0x13c39740a98086 0x17f426c84db17c2 0x1c3c18c80a9007e 0x140ed8049184a))))))) (q (q (q (q (q (q (w 0x3dc1a987a7094a 0x7402181430142 0x18540bb8636807f 0x2acc10b82130962) (w 0x5bc20b85c10a66 0x7400b800500f2 0x10c56e850305fa 0x162c34080b8809f)) (q (w 0x13c20a85fd09b2 0x90456e88c7085a 0x76c0248c25007e 0x1c3c1a987a70286) (w 0x5c0028043094a 0xfe07b80a1003a 0x57a024c345086d 0x81a027c3b70356))) (q (q (w 0x1e60028345145a 0x27c416a85d9122d 0x1fec02a88251372 0x1400e870f0092) (w 0x1dcc516804303b6 0x1ac42fe84d900f2 0xcb408b84310afa 0x11c40508005003a)) (q (w 0x3dc01f80ff109a 0xd2203cc043002e 0x741a2855d00e6 0xe3c02740a9800a) (w 0x18d2027c84d068a 0x10c4dc865114ce 0xb0406a80dd003a 0xb340278b03104a)))) (q (q (q (w 0x15408c89f1058e 0x28438780490ff6 0x1e4054877303b6 0x3fc4268471065a) (w 0x10c00b80f7007e 0x2a43b981db05de 0x2134238832d00f2 0x5c07b803f01fe)) (q (w 0x1254002404f8086 0x1243fd8825003a 0xfc426832d009e 0x2fc42f1407981ee) (w 0x142dd801d09ee 0x160c00e80050a62 0x209205cc0430afa 0x7438780b90932))) (q (q (w 0xcb402780a90ee6 0x3dc01f884d0142 0x76c03c82ef00f2 0x3fc23880a90ee6) (w 0x3dc01f884d065a 0x7201fc0170086 0x10ba027c00504fe 0x18d427d866d0c16)) (q (w 0xf424680d508d2 0x5c1c8822701c2 0x744002801d094a 0x132a01ec04303c6) (w 0x129400287b509ba 0x58c01f4079803a 0x1f1c0148762807f 0x1504631806a8143))))) (q (q (q (q (w 0x1ae00e800506f6 0x1f82054cb3d02ad 0x1400e80b985c6 0x2e43d640dd8f5a) (w 0x58c3f5803e8173 0x386073875c807f 0xae431c8c97011d 0xe4406c808901a6)) (q (w 0x654252800f0ee6 0x1c3c39a87c10f4e 0x74002803f002e 0x23e2db80a8801f) (w 0xd2c0f988bb02e5 0x1d72054c767002e 0xb8c05440e3832e 0x13c002801d01c6))) (q (q (w 0x10441088a4a8153 0x1c1c03e40e7901a 0x56c42d80e70afa 0x36417183911042) (w 0xfc0ca898b14b2 0x7425280050086 0x114c0e6851680fb 0x16dc44b88690bae)) (q (w 0x13742b6870109f6 0x1f43de885b0f6a 0x6544c58a5901b2 0x12940028043007e) (w 0x1894156807d803a 0x39e00e803f002e 0x1402182e303b9 0x90c52e40f7803a)))) (q (q (q (w 0x86407b810f89ca 0x39c12086250f7a 0x6542528a59009e 0x10c054800f007e) (w 0x3c16b8005003a 0x1e9c5188a64801f 0x39e00780a9802e 0x181422484bf09f9)) (q (w 0x16ec246857b0afa 0x28fc1c1806b04a2 0xa4355825910b6 0x39c662875b0c4a) (w 0x14021898b14b2 0x2f4252803f032a 0x1ae00e8017001e 0x13742b685d709f5))) (q (q (w 0x90442d84a70f36 0xfc0ca84a514b2 0x3de0218005003a 0x296409e87010f35) (w 0x46600e803f032a 0x299c08c818d15f9 0x18943d1885b01ee 0xfc0ca80d91316)) (q (w 0x742528043000a 0x3c05e806b01f6 0x222007c01701ce 0xfc06d801d032a) (w 0x7400281650f82 0x44000814080d7 0x29c27e8aa700b6 0x191c25f86670c96)))))) (q (q (q (q (q (w 0x248c302863b0c66 0x10c00b857b0afa 0x1401f885b1316 0x78c03c4001803a) (w 0x43d8803d03a2 0x48c1b780370086 0x189435580db0252 0x7401f8195094a)) (q (w 0x278c5cf86048023 0x240c02884e1097e 0x216c4c5846315fa 0xfc0ca8005094a) (w 0x140c188403d803a 0xf400080110512 0xdc02186ab10b6 0x36c094812306de))) (q (q (w 0x7431284a5032a 0x90403e4001807e 0x44aa89370f7a 0x129406d80370c4a) (w 0xfc00e80050086 0x10e2000c00f00d6 0xb8c00b85dd011e 0x4600e8463000a)) (q (w 0x29c1f983c300ad 0x1a7432384bf07c2 0x40b2403d82ae 0x2932000c01d000a) (w 0x40405585c10b86 0x6040a4855b09ba 0x18040d48b9d104a 0x65438780170682)))) (q (q (q (w 0xe3c39a80430a56 0x1400e836f0fb2 0x76c1be4051807e 0x65406d80510ee6) (w 0x10c01f870f0e6a 0x14600e8853003a 0x9741c780290149 0x15e0288017007e)) (q (w 0x26f4302892314a1 0x262c60b830d0af6 0x76c0ca80db01b2 0x10c3128307006a) (w 0x7dc00e8005007e 0x15c100838f07a2 0x144021803f0806 0x400e8853002e))) (q (q (w 0x25ec0274001801e 0xf4302400f8002 0x442bd857d1246 0x128423180cd16ba) (w 0xadc1d6805f0fe2 0xb8c08b803f002e 0x7431283550d56 0x460008043000a)) (q (w 0x1d9a01ac36f007d 0xdc01a86ed0022 0x3c0928043007e 0x46002801d05c6) (w 0x15ec0c789850c09 0x2ec2318b0d0bc6 0x189435585bb10ba 0xb8c0088503006e))))) (q (q (q (q (w 0x14021803f002e 0x460078125003a 0xfc159852d0071 0x140ac80170dd2) (w 0x14b41304035803a 0x1aac01a89ab041e 0x1d7417283550c4a 0x17d400b81250022)) (q (w 0x4600080050086 0x2d7c0b88465008d 0x7400b84a11206 0xfc0a8814d000a) (w 0x4d410582ec806b 0x159405f81a10832 0x107c1b883c904f6 0x189420185ad08ae))) (q (q (w 0x54401a8b990296 0x34406f80d7029a 0x45c171801b1192 0x80411d83070002) (w 0x10c01b81db002e 0x3c0088005003a 0x16441c5401b807e 0xc342f788fd17c2)) (q (w 0x76c26e8a890df2 0x10c01f820106ba 0x5643da8005003a 0x7400880370036) (w 0x13743ce400f801e 0x13745198005003a 0x1e8c3cd8383092e 0x28fc01f83e900d2)))) (q (q (q (w 0x1e5a008c01d000a 0x1e6c24b80110c9e 0x22c372801d000a 0x1e8c01f834309ea) (w 0x5c4cc80a90c4a 0x44127879a8023 0x13d4312808b0f46 0x74002803f0152)) (q (w 0x4600b89990686 0xfc00b84f50401 0x3c00080110086 0x179a007c0dd0003) (w 0xce452b80f50cee 0x1d840ed88888023 0x1fac4af87c50052 0x1e541de8043000a))) (q (q (w 0x400b800f0022 0x3e0c1801c8003 0x1a543df822b000a 0x3a008c001002e) (w 0xb82007c0050002 0x24e413d80bf0b46 0x3c3998c27102e 0x213417282b70806)) (q (w 0x400b803f0ee2 0x7461e88248037 0x9c3108735007e 0x44450801b006b) (w 0x10c01f82010002 0x6e00080111142 0x10c01cc0db12a9 0x44450801b007e))))))))) (q (q (q (q (q (q (q (q (w 0x279414f403d8002 0x111c301827b0a12 0xeac2448c270906 0x425780170762) (w 0x13e6138062808f 0x1460238001095e 0x2dc0d089c71419 0x11c02880ad04ee)) (q (w 0x1812023c017095e 0x14620184bf0cd6 0x21340898495002e 0x1fe400e80050002) (w 0x1ccc4268823008e 0x10c1008001007a 0x400888a1007e 0x10c01c8734807b))) (q (q (w 0xf43108027007e 0x4400088a10036 0xe6000811a8037 0x4426401b8036) (w 0xe4c244804e807b 0x42578017057e 0x11c54e86ec808f 0x22843b88043007e)) (q (w 0xf408985bb0022 0x1ccc00280070036 0x44c19a8001001e 0x4002801d007a) (w 0x2c9408940078036 0x40028007109a 0x228401a80430036 0x1e01c80010022)))) (q (q (q (w 0x4082834901d5 0x1dcc2ae8072801f 0x188408a801d000a 0x408280a3001e) (w 0x5c1c786a2800b 0x2284100803e801f 0x10c000801701fe 0x21340078011800e)) (q (w 0x1fea007c001000e 0x1401f801d15be 0x5c00380ff1142 0x3c02480fd0002) (w 0x3c3108001000e 0x8ec15280108003 0x3c1a28001000a 0x162868001800e))) (q (q (w 0x1e10a82cd0491 0x1a740cc86b700b1 0x1aea007c3e113a6 0x42e78549038e) (w 0x3cc44f80008023 0x187423a800a802f 0x2a5c2d081ee8037 0xc5a00ec0010f4e)) (q (w 0x40798be316b6 0x16cc4f98248806b 0x1fec2048055123e 0x120418a403985a2) (w 0x152c0fd834b0a4a 0x754415403d8002 0x344316884915a6 0x1dcc01a87c1062e))))) (q (q (q (q (w 0xa1449087fb02fe 0x45c68001007a 0x44908038806b 0xd40968849005a) (w 0x1e9c00e803d0ee6 0x31c03d401d909a 0xca40b080771282 0xd60d884ab012a)) (q (w 0x200dc01b0001 0xf94151403d886a 0x149c29187df04fa 0x8a441f403f8002) (w 0x152c488800b07c6 0x2021c001155e 0x2af43d340479242 0x1784000401d803a))) (q (q (w 0x150440f800a8093 0x59c5ab80830102 0x1322027c1ad02c2 0x15e00081530b3e) (w 0x1665328c330001 0x202dc5590001 0x14a4000405f879a 0x1a6293800080c7)) (q (w 0x2035c5230001 0xf5400040778a42 0x1ee28f800080f3 0x203ec3d30001) (w 0xba400040838b4e 0x22e2aa80008113 0x2047c1f10001 0x7f400040a3840a)))) (q (q (q (w 0x29e0f58000814b 0x2054c5250001 0xd8400040ab8b2a 0x2de4888000815b) (w 0x205dca170001 0x21f400040bd943e 0x31e56b8000817f 0x2066c88b0001)) (q (w 0x10f400040d788da 0x376421800081b3 0x206fc7df0001 0x305400040e7910e) (w 0x3ce60d800081d7 0x207bcc2b0001 0x2a3400040fb98e6 0x1be037800081fb))) (q (q (w 0x207fc4b50001 0x11e400041018b02 0x45643c8000820b 0x208cc9f90001) (w 0x244c0004125935a 0x4d62a380008253 0x201dc03b0001 0x27c000413d8dce)) (q (w 0x50646e8000813f 0x20a1c5cf0001 0x20fc00041498a92 0x54635480008297) (w 0x20a9c9310001 0x9cc00041578a96 0x4fe09f800082bf 0x20b0c6a10001)))))) (q (q (q (q (q (w 0x4ac0004163867a 0x4de09b80008257 0x20b5c8ad0001 0xf2c000416f9216) (w 0x86010800082e3 0x20b9c7270001 0x252c00041778cca 0x60e5d880008303)) (q (w 0x20c5c2670001 0x3a4000418d8b52 0x6461ff800081d3 0x20c9c43f0001) (w 0x10ec00041978aae 0x2ce05980008333 0x20cec2250001 0x16ac000419f8c3a))) (q (q (w 0x68e23d80008343 0x20d4c5350001 0x95400041ab8856 0x53e002814e836b) (w 0x20dcc5af0001 0x114400041bd8406 0x7163b48000837f 0x20e6caaf0001)) (q (w 0x1de400041cf97c6 0x75614b800083a3 0x20ebc4750001 0xa5400041db8596) (w 0x5760ae800083bb 0x20efc2bd0001 0x1404d400187e2 0x26e06c8172800b)))) (q (q (q (w 0x344199826f0d59 0x654093893701f2 0x2a206cc0550672 0x18b20f0c0790146) (w 0x1fec39a817f01b2 0x1ab404788f281b3 0x78406c80ed03c7 0x1641a9809f0136)) (q (w 0x36625f86888137 0x7860bf80551425 0x1cd4076813f03c5 0xb4402387fb03c2) (w 0xce4370809b1092 0x743d3884d00b2 0x11e2c6841e803b 0x57204dc08900d1))) (q (q (w 0xa6427381bf10be 0xcfa0aec135069e 0x57609a815d0256 0x1da00ec01d08e2) (w 0x27c25b81e19442 0x14620e8c1d1032e 0x55c4a9859b166e 0x40406f80a883c7)) (q (w 0xb9408081e283cf 0x22da004c00902ae 0x23ca0f1c19f03ae 0x5120f5c157016e) (w 0x1f040d282cf0242 0x41e0eb81068243 0x32c20780d51249 0x1104083857b01e2))))) (q (q (q (q (w 0x6dc004877302b6 0x212400e87350e1e 0x1d2004c1430ff6 0x7ac3b9822d0882) (w 0x5fc004812101b6 0x7439a88490286 0x27a406540098f82 0x6e4464877301aa)) (q (w 0x212439a8009038e 0x7443e0884d0e1e 0x27c0b74009803a 0x32e167884c80eb) (w 0x2a206ac7c10c5a 0x23ca078c15303aa 0x1f41ba857312a6 0x55c05b81530152))) (q (q (w 0x4860e98ad2820f 0x50c3fd81070ee6 0x23ca083c8490e6a 0x2094015861901de) (w 0x32c19481ad02ce 0x2324068836d0fb2 0xdcc39a8107038e 0x7400487c101aa)) (q (w 0xae053800a8013 0xd2065c15703cd 0x12ac04a83290282 0x32e0dc80ca806b) (w 0x2a42b9807d06e9 0x25203ec15702a6 0x16b447940d586e6 0x37c04d40ef83be)))) (q (q (q (w 0xdbc3ec80ef14f6 0x74167862d006a 0x65c0de88f28137 0x37a04dc7c10136) (w 0x50c03580a90366 0x11419481fe8153 0x1dcc168812f06e6 0x6c425580a902ae)) (q (w 0x35403a8849060e 0x50403d874e80eb 0x12ac02183290a9e 0x26c06a807506e6) (w 0x243e0884d059e 0x3043924009803a 0x2b420f404382fe 0x1acc457407580d2))) (q (q (w 0x1ee0de81970372 0x26e0d081d50319 0x1e8a052c0a50015 0x1d6c38e87970536) (w 0x1a423e85928153 0x36c26840c180c2 0x9c206ac8c90b26 0x1d743d780ef95be)) (q (w 0x5cc0d4827f01aa 0x534481410780c2 0x12fc26887311192 0x1c7439285930c4a) (w 0x1840b981070e3e 0x289c0608139038e 0x3bc450410780c2 0x1ccc0dd87710ff2))))))) (q (q (q (q (q (q (w 0x5cc0608139020e 0x37a060c0610352 0x4a40ab806b0156 0x2dc459406b8012) (w 0xc053885f02ae 0x3be0018790814f 0x2406080a700d5 0x29e4ef806880d7)) (q (w 0x29a083c15f1041 0x118c14d82d1077e 0x41c3f88767014f 0x1ef2083c14305c6) (w 0x41c3ae87af014e 0x50c004815f0182 0x1e6a035c16500d6 0x29e07782e30006))) (q (q (w 0x1ac08a80090182 0x3be00187a280d7 0x107a05dc0bb0c09 0x1ac31340ab8156) (w 0x2fc0b9406b8012 0x4a605f8152820f 0x1dc40e982d106cd 0x4a2097c8a1108e)) (q (w 0x304083812f0306 0x4a603580090c4a 0x208c18b80d10939 0x62408387f900aa) (w 0x4e40e383668273 0x4a40c482d1020e 0x211c39987bf0182 0x1ae03580090c4a)))) (q (q (q (w 0x461688a030021 0x15ec0ed81dd000a 0x11ba002c3e902e6 0x40c4d4849d0fe6) (w 0x15454c8007001e 0x26c3b98441123e 0xbdc096884908c6 0x3c2003c01d0f82)) (q (w 0x55c05b802b02ae 0xcac23180390ee6 0x214c00287fb000e 0x1ac016873500d6) (w 0x1e18380ee800b 0x12007c0830155 0xc8a002c06b0a16 0x1fa2002c00500d6))) (q (q (w 0x1fac31380050172 0x143f5850b000a 0x4600881dc800b 0x5cc2bd82570ee6) (w 0x13b2015c00503b6 0xac00283e3024a 0x65c4794039833a 0x2240568a7a80d7)) (q (w 0x409b841e8137 0x60908849013e 0x12401c87730ff6 0x1cd400e802b000a) (w 0x8c40cb80468057 0x13c0d2803981ae 0x15c403440478652 0xf4419b80df041e))))) (q (q (q (q (w 0x24943ec80f9071e 0x1fec02380db06de 0x26c024877302e6 0xae00e802b000a) (w 0x602480010ee5 0x460b9857b0021 0x1243b980010ff6 0x1cd400e80050056)) (q (w 0xf40344001909a 0xae2c9806108fa 0xefc56981c700d1 0x1d6c3cb80a90f46) (w 0x11e22181c50c4a 0x124010811502bd 0x1240b980468043 0x400780050056))) (q (q (w 0xac00180010c4e 0x12fc0f4402b8002 0x1842c981bb0b2e 0x22844238003008f) (w 0x41c0e286250ff2 0x1400084430056 0x1f740bf83f48003 0x2015c3b90776)) (q (w 0x3c010404f8fd6 0x1d8406e802a8043 0x1fa4391804f0092 0x2a000c0050002) (w 0xae0ce819f0072 0x22420f4039800a 0xcac56987fa809f 0x43b981d30022)))) (q (q (q (w 0x140248039003a 0x107a002c7eb0e6a 0x142c00240118106 0xa640df40018002) (w 0x1609a81b906ae 0xe603c81bd0231 0x4d42d686b30de9 0x1f02002c039000a)) (q (w 0x17d43eb81350cbe 0x2a002c001000a 0x4f40c8803302a2 0x4d40b9813d0e9e) (w 0x5a42fc40338002 0xe609a83570532 0x74c16889f10815 0x11c42fa832d0ee6))) (q (q (w 0x14019815d0072 0x1600084e70002 0x14ec37885730209 0x4d41a282990bf2) (w 0xcc00287348067 0x188400040058002 0x1fac0044001800a 0x1ab404785e6800b)) (q (w 0x743ca80ed027e 0x13b401a40098002 0x1cec02b87d906de 0xce00280090002) (w 0x5f43ec85c911b1 0xd600088250686 0x23cc1188b9d0525 0xcc01a84ab00ba)))))) (q (q (q (q (q (w 0xd0c00486ef035e 0x164268001000a 0xce0a4807b0285 0x26c0cf806b007d) (w 0xce00280cb0066 0x52c29d824d00f9 0x7340d383b707c6 0xdcc0ab800106aa)) (q (w 0x64a01ac7eb003a 0x12bc0b981490266 0x204440740398002 0x1fec25080530d92) (w 0x344009810b0072 0xdcc10782150496 0x74c56582d11192 0xd741ca80350ee6))) (q (q (w 0x21243878001022e 0x4b414987eb003a 0x143f587c1003a 0xb2009c84d0066) (w 0x24009c013000a 0x1413280008013 0x1b41b2401d8026 0xd0c0ec88d90222)) (q (w 0x1f52019c39b0002 0xcc149403586da 0x140098009003a 0x67a002c005005a) (w 0x289a004c1df009e 0x4e34280610386 0x171a00dc0610035 0x165c513801b06de)))) (q (q (q (w 0x4e009850b00c2 0x14009806103c5 0xe0447088228037 0x1efc00d87d70bfe) (w 0x1842858a270026 0x189a009c02b000a 0x4c000897b014e 0x374002401b800a)) (q (w 0x1400d850a803b 0x4605e80108037 0x1e8a015c0050c0a 0x303c3cd4033806a) (w 0xe61b787cc806b 0x3e45ce8035181e 0x11fc00580250462 0xac2688477030a))) (q (q (w 0x6c1a18049000a 0x2ea012c01d0002 0xae00980050006 0x70411981870505) (w 0x39c28785790a86 0x1334009800f083e 0x9401583e3000a 0x12007c01b003a)) (q (w 0x3c313401d8042 0x3e002801b003a 0x3c009835f0009 0x3c0d18000800b) (w 0x60008027000a 0xc3c002c0a311e5 0x1b3c56986d6801f 0x31c5e7800e8027))))) (q (q (q (q (w 0x3f4532400f869a 0x604052816a8037 0xec004800a803b 0x26a4412400980be) (w 0x1f043b982f70432 0x400e87350f4e 0x9611b820c8043 0xdb43ec838f0002)) (q (w 0x7401087a70012 0x73c00283168043 0xae00b8020800b 0x13b201ac1750d91) (w 0xd041d0809d1572 0x1d201fc38f0396 0x2541d38049807a 0x64a027c1a700be))) (q (q (w 0x12bc04a80eb02c2 0x4ea029c08b00be 0x86402287c10686 0x74c1688acb0496) (w 0x14c3b98849009e 0x1e9c0b184af012a 0x25ec0158001034e 0x194005402b8056)) (q (w 0x12b403780f70302 0x3fc010404587ce 0x49c2de8892809f 0xc04424832509be) (w 0xac0ca87eb025a 0xa1400081030432 0x1dcc41287c10866 0x4ac07940538002)))) (q (q (q (w 0x116429888490116 0x1fac38784dd09f6 0x72202bc001032a 0x9b4122885910b6) (w 0x1f64168812301a6 0x4b407c83651092 0xcbc198820f1082 0xce437080570736)) (q (w 0x654027877300a6 0x1fac39a882510a6 0xf9c010870f109a 0x2010c0010056) (w 0xdcc01d404f86f2 0x2e02f85010016 0x116429880f31091 0x125c3f5870f05ba))) (q (q (w 0xdbc020403b8002 0x26340f281750212 0x1f04219821907f6 0x58c3b987eb0e1e) (w 0x552020c0010f4e 0x58c0158053809e 0x10400083430f4e 0x1dcc00584bf0076)) (q (w 0x840158163095e 0x21343d3882507ce 0x86010897b0002 0x9c01080450001) (w 0x9e01680218042 0xee3ad80e50f21 0xdcc04d81b900c5 0x92020c7a700b6)))))))) (q (q (q (q (q (q (w 0x1f640208433071e 0x5c442485bb06de 0x21343d3802b00be 0x177a012c0270002) (w 0x23cc04780690af6 0x23452b82d101ea 0x21243b985bb0866 0x8402f817101fe)) (q (w 0xb40008025109a 0x17c02440258042 0xac00584c706e6 0x25ec3d380250042) (w 0x2e010862b004a 0x43cd824f0f25 0x9601d80008043 0x4266858f11c5))) (q (q (w 0x1ef41718846804f 0x3642c9402b9042 0x1cc43d1800704e2 0x6542cb403b9042) (w 0x14c426e81b509f6 0x1b9438e879b0eb6 0x1060008bcd0b76 0x4626880110b2d)) (q (w 0x654441800300a1 0x12638c8767008b 0xb1427e8a5902f5 0x33a02bc001032a) (w 0x214c5e680570daa 0x1240da8ba50002 0x16ec42980410022 0x165a01dc0010076)))) (q (q (q (w 0x1ccc4508045017e 0x740b8803b1046 0x189411a401d8016 0x14c416885e28077) (w 0x2c00e850a8083 0x296429885e2803b 0x16ec0ca84a518f6 0xb440b280458002)) (q (w 0x112024c02b01c2 0x19fc60f804585a2 0xce452b8059018e 0x189407f86850092) (w 0x5e00e80170016 0x5c024c50b0015 0x8642108822802f 0x189442381890646))) (q (q (w 0x1efa02dc0010016 0x7400b805b0036 0x76313800a802f 0x13442434017802e) (w 0xdcc004405b812a 0x58c01580250013 0x17c257805b02e2 0x124000800b002e)) (q (w 0x42dd80408057 0x5c415280328083 0x17c0b880b30002 0x5c0158343001a) (w 0x8402084f48067 0x343ad86e50f2a 0x16c004879b092e 0xac005805f095e))))) (q (q (q (q (w 0x2c2858033002e 0x1a4001803c8013 0x2284005805f017e 0x7400b897b0012) (w 0x24310800a8013 0x2e13f88a08013 0x4400bc2851099 0x107c28487c68023)) (q (w 0x178c249818e803b 0x12fc00e84631206 0x164c20182e50372 0x42dd823b0012) (w 0xec01b8ab10006 0x258c4a3401d8002 0x1ebc38f8b0d032a 0x4004803b003a))) (q (q (w 0x7600b80110016 0x743fc8bab0075 0x7600080170012 0x8645080250c85) (w 0x1aac3988adf0fed 0x39406a87188057 0xa6c3ae40338002 0xefc01987af0e3e)) (q (w 0x9c0808077038e 0x16ec00480610b26 0x25c01580030002 0x8400480110c4a) (w 0x460008017003a 0x241388625025d 0xdcc02381128067 0x4439987f90066)))) (q (q (q (w 0x5c004801d0042 0xb4c08e882e8023 0x178c04885870afe 0x16ec0618463161a) (w 0x15840c5401d8002 0x5dc066829d010e 0x9c420182e50372 0xd54001800100c2)) (q (w 0x71c30582d88043 0x4044c6801f0942 0x25c35587f70f7a 0x9c42c9862514a2) (w 0x8400180010012 0x44c00b80110016 0x6640f04033802e 0x1842c980270202))) (q (q (w 0x1d8a013c0010b76 0x42dd801f003a 0x564020875c803b 0xdc63d8027003a) (w 0xcd400085bb0012 0x2401985d5012e 0x5c008800b0042 0x27fc412400b8002)) (q (w 0x5e00487fb0023 0x200fc04b0001 0x1fea00bc84d002e 0x11cc01d40218012) (w 0x9c2013c0010012 0x24050836f0006 0x165a019c0270476 0x27fc586857b0072)))))) (q (q (w 0xa4013803b0066 0x11cc32140278002 0x400480170053 0x9c431280068067) (w 0x1c312802a800f 0x2c343b140078012 0x42dd857b036a 0xc02880568057)) (q (w 0x245dd87250ec6 0x240c0ca84428077 0xec0018593097e 0xcc003802b0b2e) (w 0x2c0048043004e 0x3802e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102),(1,9150395792064271818849),(2,16912916628),(4,201),(5,1116992775226646625),(6,12282306713),(7,16912916633),(8,9297731036829656555593),(9,495224982818251238125169090596),(10,138550612164648),(11,138555109138529),(12,13422755912),(13,136351724249208),(14,33234107653909654457157378111925755910),(15,623982232732401431408395690013),(16,2064456),(17,623979210676174392253236846689),(18,55012766377006727395418164),(20,76471937598972537948872756),(21,76473302748128526602215521),(22,1032288),(23,109963310071848),(24,544992185599729686),(26,38083487868848175105310726),(27,12214247431),(28,102260353179677),(31,76171477063055944918507548),(33,9150485864056416378969),(34,314473344153930966920889344025),(37,5111662450543832526097577895796765),(38,544992183720534057),(39,842274297670336638),(41,76169115861791862363168797),(44,12282404904),(56,102815276302364),(57,9298059802901660622945),(63,13422559304),(64,79724055724060),(66,7010591510957118398508),(72,508963388110790701),(73,7516979240),(75,9150666052577034305639),(76,60452489658759507140681768),(81,12148056197),(87,62129588461638),(88,1245208),(97,69826371133531),(98,10201333784),(99,12349513891),(100,824251648997425180),(113,100067705274408),(114,4686017992406457573417),(116,131953543290992),(125,129757942816931),(134,792727003912568876),(135,54707140293304258373353497),(137,139104864895088),(141,12214796342),(143,16912916520),(144,4169292952571235082265),(152,917600),(163,12818972798),(167,6443155500),(191,109959283679257),(205,9297622932294644195353),(211,10805780508),(213,139103791652908),(220,11342749740),(221,16643981408),(246,11275075624),(273,12147007516),(295,4685981958111478079547),(297,8855337975371818467431),(329,138550947782701),(370,11879653420),(400,1032304),(401,1032312),(405,16912466032),(406,16912416880),(419,11275272232),(453,19042721724462630468452358),(454,2751758343),(458,12819325054),(461,12819292286),(509,463901001746030614),(532,855776848671612972),(537,9297978760648893251687),(558,172882219891447854267765631997889447329798),(583,455617247499285302854078357577),(601,1135017067461533751),(626,328789163828887577),(627,2039934),(634,102816619372588),(645,2072702),(688,100067035111527),(715,16980475932),(785,16980516960),(787,2072672),(789,2039904),(790,1974368),(834,16980025388),(842,16711589932),(853,16107044904),(880,12349513772),(885,786518),(901,131952268050544),(902,12214730806),(933,3800421136337113128968),(1030,262470491963644309505084358662),(1047,21103786600415719469222205375257903110),(1083,109961364316249),(1108,1482921),(1167,4169401049959085973529),(1213,1482905),(1222,463904850171043881),(1247,7379517368187006689334),(1275,2576128492272046993798200480104454),(1279,4686017986908497043529),(1292,12349513890),(1299,16980476000),(1302,572024230469492830),(1323,12282405012),(1325,131957301051450),(1326,328785315336847385),(1330,12282405028),(1377,455617247499249268558494621769),(1381,508935897971236902),(1384,463919145969852438),(1385,4169292948172920094745),(1404,572019281995808830),(1405,4685981958111478079561),(1406,4169401061505166286880),(1412,34155954829757059216777233),(1414,4685981960860659884105),(1431,463918595274367001),(1436,463922444571959369),(1493,74958086829595815662329929),(1536,572019281996038214),(1551,1080963427244089456),(1592,1135006622772535324),(1597,7382818883),(1606,1135008273315151900),(1608,48383880929287),(1612,572013784035156041),(1646,508946892819054609),(1647,508963387439702057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1e3fc8bab0225 0x400b80090006 0x400480288007 0xa631287f6804f) (w 0x189441040338012 0xce000803313fe 0x43f8824f0f8d 0xec4ff80388077)) (q (w 0xac2cb837309ea 0x2400680270066 0x2ce400040278002 0xc01380068057) (w 0x400b800b0012 0x27dc0b68afc8007 0x15fc169882f101a 0x32442f180910b0e))) (q (q (w 0x16ec0618463161a 0xc19540078002 0x2c001850a8017 0x97c2b0810c8017) (w 0x10a40a380670102 0xb940dc8355034e 0x66c3e040178002 0x9e01087350002)) (q (w 0xfec4c68cdd0069 0x9a019c219009a 0x8a013c0090086 0x1f641ca81a706aa) (w 0x2400f801706da 0x16f40198000802f 0x43e084330ee6 0x9c00b80370042)))) (q (q (q (w 0x142c00580030f4e 0xa4c06440178006 0x1e9c00b8003007e 0x400580090096) (w 0x247c1ed8824803f 0x8439a80010ee6 0x212005c00b003e 0xa4a010c1a70686)) (q (w 0xd0c1cd8021009e 0x2c1a187a700a6 0x142c00b8003003e 0xc285884d0006) (w 0x2e355862d0007 0x1fa00bc0030dd5 0x4004810315a2 0x1f041a08ac2803f))) (q (q (w 0x189c00080090ff6 0x2443b80c5003e 0x5c001800b03da 0x1d741a18ac28017) (w 0x14da00fc537063e 0xf6c5688af9063e 0x42dd87fb0f82 0x3600680090c4e)) (q (w 0x24006849b00fd 0x7c57c400d8126 0x1d8c24d83db15a2 0x2c04985bb001a) (w 0x40018009002e 0x3600181308017 0x2c240578cdf08b9 0x31ec1ed874b0056))))) (q (q (q (q (w 0x53c00080550b76 0x5fc313870f0ff6 0x1fea00bc009018a 0x15ec51387a70242) (w 0x16ec00b82d10bbe 0xc00480c5001a 0x53a006c0010016 0x1fec2198343091e)) (q (w 0x16ec11d80090c4e 0x1e6a00bc0010262 0x941a18001091e 0x4c411d80090f2e) (w 0x2451387fa803f 0x17b40bc8a2c8043 0xfb457c8c010716 0x85c05a857b0042))) (q (q (w 0xe3412585e30bbe 0x7c0e9836d1596 0x16ec072801705a2 0xc005800d0262) (w 0x2e001802d0002 0x3641286231041 0xe00580030375 0x1fdc4108c990001)) (q (w 0x1cc00480030c52 0x400180090c42 0xcb2005c0030c56 0x139a00bc00100e6) (w 0xba001c0030016 0xa005c0030012 0x22a4001401f92f6 0x8e45483468043)))) (q (q (q (w 0x2435586250965 0x65408740258002 0xa43fd40278e6a 0x88c52e40298012) (w 0xc3128735004e 0x242fa80430432 0x307c18b402b8002 0x297452d80fb038e)) (q (w 0x1340158731012e 0xa42fa80030012 0x401282190476 0x314597800c804b) (w 0x360008029004a 0x34196862504a5 0x36000870d0012 0xc007862501d1))) (q (q (w 0x54001400d801a 0x8404b81aa801f 0x17540018009001e 0x42fa800d01ca) (w 0x39408f8002801f 0x1d8400e40158002 0x2400788a90dba 0x400680e50006)) (q (w 0x3c3138014801f 0x38c001400f801a 0x189c00381aa802b 0x1f0400a823b012e) (w 0x3c4df87af0f5a 0x175400180090bea 0xa003c001001a 0x62007c0070046)))))) (q (q (q (q (w 0xb4412440158012 0x1cd434a801980aa 0x760008219109a 0x86439980190d09) (w 0x286200cc0010006 0x7400c834f018e 0x340078003002a 0x7c003811b000e)) (q (w 0x363108016800f 0x17d4021819b0015 0x1c28580010012 0x1c4638400b8162) (w 0x9c272800505a2 0xc3fd87350fb2 0x142c00485f50086 0x2c10c8321009a))) (q (q (w 0x1c0168001000e 0x1428587c0800b 0x3232002c01f000e 0x1c191400b818e) (w 0x4c3854005800a 0x31c0e380a30c4a 0x2402c8a650016 0xc00283390dc2)) (q (w 0x18940088028800f 0xa2005c0010baa 0x243b18725008a 0xc00283390dc2) (w 0x2b4c3944007800e 0x1c60f809915f6 0x295c53280c7038e 0xce4370800b1152)))) (q (q (q (w 0x40048003000a 0x1e00180050036 0x1c2fa80090019 0x2092003c00312f6) (w 0x2428587fb0062 0xce41cd833101f2 0x400380050006 0xb4003c0070646)) (q (w 0x36003862c8017 0x344248ac31049 0x189c42687fb02fe 0x1419c80090c56) (w 0x400380c50006 0x1f0016 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h52 h58 h59 h62 h64 h73 h96 h105 h107 h109 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4117 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,Z908,Z1857,(R u57 Z3123 57)⟩,⟨Z287,Z1067,(R u106 (R u105 Z2152 105) 106),Z3599⟩,⟨Z500,(R u57 Z1250 57),Z2483,Z3926⟩,⟨(R u71 Z739 71),Z1566,Z2760,(R Z4009 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4143 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,Z940,Z1905,(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u71 Z328 71),(R Z1127 u94 94),Z2240,Z3661⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2588 u113 113) u122 122),Z3944⟩,⟨(R u96 Z790 96),Z1590,Z2793,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4159,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,(R u101 Z1940 101),Z3328⟩,⟨(R u71 Z363 71),(R u71 Z1174 71),Z2333,Z3816⟩,⟨(R Z625 u5 5),(R u96 Z1425 96),(R Z2645 u123 123),Z3964⟩,⟨(R u65 Z843 65),Z1724,Z2817,(R Z4048 u62 62)⟩⟩,⟨⟨Z181,Z1018,Z2026,Z3425⟩,⟨(R Z462 u42 42),(R u96 Z1213 96),Z2392,Z3901⟩,⟨(R Z701 u94 94),(R u30 Z1450 30),Z2695,Z3985⟩,⟨Z883,Z1791,(R (R Z2882 u52 52) u184 184),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,Z913,Z1867,Z3226⟩,⟨(R Z296 u69 69),(R u30 Z1087 30),Z2188,Z3604⟩,⟨Z509,(R u30 Z1294 30),(R u57 Z2499 57),Z3930⟩,⟨(R u71 Z748 71),Z1572,Z2772,Z4013⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4147,(R u65 Z66 65),(R u65 Z66 65)⟩,Z947,(R u37 Z1909 37),(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1137 7),(R u106 Z2260 106),Z3668⟩,⟨(R (R Z572 u28 28) u140 140),Z1373,(R Z2593 u122 122),(R Z3952 u107 107)⟩,⟨Z797,Z1597,Z2797,Z4033⟩⟩,⟨⟨⟨Z155,(R Z4163 u62 62),Z155,Z155⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 (R u7 Z1962 7) 37),Z3359⟩,⟨(R u71 Z368 71),Z1183,(R u106 Z2367 106),Z3823⟩,⟨Z652,Z1429,Z2676,(R Z3972 u107 107)⟩,⟨Z865,(R u106 Z1749 106),Z2833,Z4054⟩⟩,⟨⟨Z185,Z1022,Z2031,Z3469⟩,⟨Z480,(R u96 Z1222 96),(R (R Z2430 u107 107) u109 109),Z3905⟩,⟨Z705,(R (R Z1497 u94 94) u125 125),Z2700,Z3992⟩,⟨Z892,Z1818,(R u128 Z2902 128),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4126,(R u1 Z36 1),(R u1 Z36 1)⟩,Z919,(R u37 Z1879 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z315 7),(R Z1099 u150 150),(R (R Z2195 u59 59) u171 171),Z3632⟩,⟨Z525,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3936 u62 62)⟩,⟨Z765,(R u96 Z1581 96),Z2781,Z4017⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4151 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,(R u37 Z1913 37),Z3317⟩,⟨(R u7 Z339 7),(R u7 Z1148 7),(R u106 Z2265 106),Z3742⟩,⟨Z593,(R (R Z1390 u89 89) u123 123),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3956⟩,⟨(R u96 Z803 96),(R u128 (R u96 Z1650 96) 128),Z2803,Z4039⟩⟩,⟨⟨⟨Z159,(R Z4167 u62 62),Z159,Z159⟩,Z1000,(R u101 (R u71 Z1988 71) 101),Z3384⟩,⟨Z440,Z1195,(R u106 Z2374 106),Z3866⟩,⟨(R u30 Z671 30),Z1434,Z2682,Z3976⟩,⟨Z873,Z1754,Z2855,Z4059⟩⟩,⟨⟨Z189,(R Z1047 u5 5),Z2058,Z3505⟩,⟨(R u106 Z484 106),(R u96 Z1226 96),Z2439,Z3913⟩,⟨(R u7 Z716 7),(R u30 Z1508 30),(R Z2722 u181 181),Z3996⟩,⟨Z899,Z1833,(R u57 Z2927 57),(R Z4106 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4131,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,(R u101 Z1889 101),(R u128 (R u96 Z3294 96) 128)⟩,⟨(R u71 Z320 71),Z1121,Z2230,Z3641⟩,⟨Z547,Z1341,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3940⟩,⟨Z776,(R u96 Z1585 96),Z2788,Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4155,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u101 Z1934 101),Z3322⟩,⟨(R u7 Z343 7),(R u71 Z1167 71),(R u37 Z2278 37),Z3754⟩,⟨Z597,(R u96 Z1421 96),Z2630,Z3960⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2810,Z4044⟩⟩,⟨⟨Z163,Z1012,Z2011,Z3390⟩,⟨Z451,(R Z1206 u32 32),Z2385,Z3897⟩,⟨Z683,(R u96 Z1439 96),Z2689,Z3980⟩,⟨Z878,Z1765,Z2863,(R Z4063 u62 62)⟩⟩,⟨⟨Z267,Z1056,(R u106 (R u105 Z2145 105) 106),Z3524⟩,⟨Z493,(R u57 Z1242 57),(R (R Z2458 u64 64) u176 176),Z3920⟩,⟨(R u7 Z725 7),(R (R (R u30 Z1526 30) u32 32) u62 62),(R (R Z2748 u113 113) u125 125),Z4000⟩,⟨Z904,(R (R Z1844 u52 52) u164 164),(R (R Z3102 u122 122) u123 123),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4118,(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,Z1860,(R u128 Z3198 128)⟩,⟨Z290,(R Z1070 u69 69),(R u106 Z2154 106),Z3601⟩,⟨Z503,(R u57 Z1251 57),(R u57 Z2490 57),Z3927⟩,⟨(R u71 Z742 71),Z1568,Z2765,Z4010⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4144 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,Z943,(R u37 Z1906 37),(R u128 Z3304 128)⟩,⟨(R u71 Z330 71),(R Z1128 u94 94),Z2241,Z3663⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2589 u113 113) u122 122),Z3946⟩,⟨(R u96 Z794 96),Z1592,Z2794,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4160 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,(R u101 Z1941 101),Z3351⟩,⟨(R u71 Z365 71),(R u71 Z1175 71),Z2344,Z3817⟩,⟨Z628,(R u96 Z1426 96),(R (R Z2646 u113 113) u123 123),Z3966⟩,⟨(R u65 Z849 65),Z1728,Z2824,Z4049⟩⟩,⟨⟨Z182,Z1019,Z2028,Z3427⟩,⟨Z477,(R u96 Z1217 96),Z2394,Z3902⟩,⟨(R Z702 u94 94),(R Z1473 u157 157),Z2696,Z3987⟩,⟨Z884,(R (R Z1813 u97 97) u107 107),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,Z914,Z1868,Z3231⟩,⟨(R Z298 u69 69),(R u30 Z1090 30),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3609⟩,⟨Z512,(R u30 Z1305 30),(R u57 Z2503 57),Z3932⟩,⟨Z758,(R Z1574 u32 32),(R Z2777 u62 62),Z4014⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,Z948,(R u37 Z1910 37),(R u128 (R u96 Z3309 96) 128)⟩,⟨Z334,(R u7 Z1139 7),(R u106 Z2262 106),Z3670⟩,⟨Z573,Z1384,Z2594,Z3953⟩,⟨(R u96 Z798 96),(R u128 (R u96 Z1639 96) 128),Z2798,Z4034⟩⟩,⟨⟨⟨Z156,Z4164,Z156,Z156⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),Z3372⟩,⟨(R u71 Z370 71),Z1186,(R u106 Z2368 106),Z3824⟩,⟨(R u30 Z658 30),(R u96 Z1431 96),Z2677,Z3973⟩,⟨Z866,Z1750,Z2839,Z4055⟩⟩,⟨⟨Z186,Z1023,Z2033,Z3488⟩,⟨(R u106 Z481 106),(R u96 Z1223 96),(R (R Z2434 u107 107) u109 109),Z3906⟩,⟨(R u7 Z710 7),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u37 Z2703 37),Z3993⟩,⟨Z894,Z1822,Z2908,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4127,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,(R u37 Z1880 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z316 7),Z1105,Z2223,Z3633⟩,⟨(R (R Z541 u73 73) u107 107),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3937⟩,⟨Z769,(R u96 Z1582 96),Z2783,Z4018⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,(R Z1931 u166 166),Z3318⟩,⟨(R u7 Z340 7),(R u7 Z1149 7),Z2267,Z3743⟩,⟨Z594,(R (R Z1391 u89 89) u123 123),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3957⟩,⟨(R u96 Z804 96),(R u128 (R u96 Z1651 96) 128),Z2806,Z4040⟩⟩,⟨⟨Z160,Z1001,(R u101 (R u71 Z1997 71) 101),Z3385⟩,⟨Z441,Z1198,Z2375,Z3868⟩,⟨(R Z674 u142 142),Z1436,Z2683,Z3977⟩,⟨Z875,(R u106 Z1755 106),Z2856,Z4060⟩⟩,⟨⟨Z190,(R Z1049 u5 5),Z2060,Z3506⟩,⟨(R u106 Z485 106),(R u96 Z1228 96),Z2444,Z3915⟩,⟨(R u7 Z720 7),(R u30 Z1517 30),(R u101 Z2729 101),(R Z3997 u62 62)⟩,⟨Z901,(R (R Z1839 u52 52) u164 164),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4140 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u101 Z1892 101),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R u71 Z321 71),(R Z1123 u94 94),Z2231,Z3644⟩,⟨Z548,Z1352,Z2579,Z3941⟩,⟨(R Z779 u32 32),(R u96 Z1586 96),Z2790,(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4156 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u101 Z1937 101),Z3324⟩,⟨(R u7 Z344 7),(R u71 Z1169 71),(R u37 Z2284 37),Z3756⟩,⟨Z598,Z1422,(R (R Z2641 u113 113) u123 123),Z3961⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1672 1) 37),Z2811,Z4045⟩⟩,⟨⟨Z164,Z1015,Z2022,Z3412⟩,⟨Z452,Z1209,Z2386,Z3898⟩,⟨Z687,Z1440,Z2692,Z3981⟩,⟨Z879,Z1773,Z2875,Z4064⟩⟩,⟨⟨(R Z269 u5 5),Z1058,(R u106 (R u105 Z2147 105) 106),Z3545⟩,⟨Z496,(R u57 Z1244 57),(R (R Z2460 u64 64) u176 176),(R Z3923 u107 107)⟩,⟨(R Z728 u143 143),Z1553,Z2753,Z4001⟩,⟨Z905,Z1850,(R u57 Z3116 57),(R Z4112 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4119,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z910,Z1865,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z293,(R Z1072 u69 69),(R u106 Z2161 106),Z3602⟩,⟨Z505,(R u57 Z1253 57),(R u57 Z2493 57),Z3928⟩,⟨(R u71 Z745 71),Z1569,Z2766,Z4011⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4145 u62 62) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,(R u37 Z1907 37),(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u71 Z331 71),Z1129,Z2242,Z3665⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2591 u113 113) u122 122),Z3948⟩,⟨Z795,Z1594,Z2795,Z4031⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1957,Z3352⟩,⟨(R u71 Z366 71),Z1177,(R (R Z2354 u42 42) u62 62),Z3820⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u96 Z1427 96),Z2674,Z3968⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1734 u42 42),Z2829,Z4051⟩⟩,⟨⟨Z183,Z1020,Z2029,Z3430⟩,⟨Z478,(R u96 Z1219 96),Z2401,Z3903⟩,⟨(R Z703 u94 94),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2698,Z3989⟩,⟨Z889,(R Z1814 u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4124,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z916,Z1870,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z304 7),(R u30 Z1091 30),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3610⟩,⟨Z515,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2541,Z3934⟩,⟨Z759,(R Z1577 u32 32),(R Z2778 u62 62),(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4149,(R u65 Z68 65),(R u65 Z68 65)⟩,Z950,(R u37 Z1911 37),(R u128 (R u96 Z3310 96) 128)⟩,⟨(R u7 Z335 7),(R u7 Z1143 7),(R u106 Z2263 106),Z3691⟩,⟨Z579,(R Z1388 u89 89),Z2606,Z3954⟩,⟨(R u96 Z800 96),(R u128 (R u96 Z1641 96) 128),Z2799,Z4036⟩⟩,⟨⟨⟨Z157,(R Z4165 u62 62),Z157,Z157⟩,Z997,(R u37 (R u7 Z1973 7) 37),Z3375⟩,⟨Z386,Z1189,(R u106 Z2372 106),Z3825⟩,⟨(R u30 Z664 30),(R u96 Z1432 96),Z2680,Z3974⟩,⟨Z868,(R u106 Z1752 106),Z2843,(R Z4057 u107 107)⟩⟩,⟨⟨Z187,Z1032,Z2054,Z3500⟩,⟨(R u106 Z482 106),Z1224,Z2435,Z3907⟩,⟨(R u7 Z713 7),(R u30 Z1505 30),(R u37 Z2712 37),Z3994⟩,⟨Z895,Z1825,(R u57 Z2923 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4128 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,(R u37 Z1885 37),(R u128 Z3246 128)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1109,Z2228,Z3635⟩,⟨(R (R Z545 u73 73) u107 107),(R (R Z1338 u89 89) u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3938⟩,⟨Z771,(R u96 Z1583 96),Z2784,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,(R u101 Z1932 101),Z3319⟩,⟨(R u7 Z341 7),(R u71 Z1158 71),Z2269,Z3745⟩,⟨Z595,(R Z1392 u123 123),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3958 u62 62)⟩,⟨Z806,(R u128 (R u96 Z1652 96) 128),Z2807,(R Z4042 u107 107)⟩⟩,⟨⟨Z161,Z1006,(R u101 (R u71 Z1999 71) 101),Z3386⟩,⟨Z443,Z1201,Z2382,Z3895⟩,⟨Z679,(R u96 Z1437 96),Z2685,(R Z3978 u62 62)⟩,⟨Z876,(R u106 Z1758 106),Z2859,Z4061⟩⟩,⟨⟨Z191,Z1051,Z2061,Z3519⟩,⟨(R u106 Z486 106),Z1231,Z2450,Z3916⟩,⟨(R u7 Z722 7),(R (R (R u30 Z1523 30) u32 32) u62 62),(R u101 Z2736 101),Z3998⟩,⟨Z902,(R (R Z1842 u52 52) u164 164),Z3052,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4141 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u101 Z1896 101),(R u128 (R u96 Z3299 96) 128)⟩,⟨(R u71 Z322 71),(R Z1124 u94 94),Z2232,Z3645⟩,⟨Z551,Z1353,Z2580,Z3942⟩,⟨(R Z782 u32 32),(R u96 Z1588 96),Z2791,Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4157,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,(R u101 Z1938 101),Z3325⟩,⟨(R Z360 u136 136),(R u71 Z1171 71),(R (R Z2299 u41 41) u173 173),Z3811⟩,⟨Z599,Z1423,(R (R Z2642 u113 113) u123 123),Z3962⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1678 1) 37),Z2813,Z4046⟩⟩,⟨⟨Z178,Z1016,Z2023,Z3417⟩,⟨Z454,(R u96 Z1210 96),Z2388,Z3899⟩,⟨(R Z699 u94 94),Z1447,Z2693,Z3982⟩,⟨Z880,Z1787,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4079⟩⟩,⟨⟨(R Z270 u5 5),Z1060,(R u106 (R u105 Z2148 105) 106),Z3550⟩,⟨Z497,(R u57 Z1245 57),(R (R Z2461 u64 64) u176 176),(R Z3924 u107 107)⟩,⟨(R u71 Z733 71),Z1564,Z2754,Z4003⟩,⟨Z906,Z1852,(R u57 Z3117 57),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4121,(R u65 Z19 65),(R u65 Z19 65)⟩,Z912,Z1866,Z3211⟩,⟨(R Z295 u69 69),Z1076,(R (R u106 Z2169 106) u122 122),Z3603⟩,⟨Z506,Z1288,(R u57 Z2497 57),Z3929⟩,⟨(R u71 Z746 71),Z1571,Z2769,Z4012⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4146 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R u37 Z1908 37),(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u71 Z332 71),(R u7 Z1135 7),Z2243,Z3666⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2592 u113 113) u122 122),Z3950⟩,⟨(R u96 Z796 96),Z1595,Z2796,(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z153,Z4162,Z153,Z153⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1958,Z3353⟩,⟨(R u71 Z367 71),Z1182,(R u106 Z2366 106),Z3821⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1428,Z2675,Z3970⟩,⟨Z864,(R Z1737 u42 42),Z2832,Z4053⟩⟩,⟨⟨Z184,Z1021,Z2030,Z3446⟩,⟨(R u106 Z479 106),Z1220,Z2408,Z3904⟩,⟨(R Z704 u94 94),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2699,(R Z3991 u107 107)⟩,⟨Z891,(R (R Z1817 u97 97) u107 107),(R u128 Z2887 128),Z4093⟩⟩⟩,⟨⟨⟨⟨Z35,Z4125,Z35,Z35⟩,Z917,(R u37 Z1873 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z306 7),(R u30 Z1094 30),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3613⟩,⟨Z519,(R (R Z1335 u89 89) u94 94),Z2560,(R Z3935 u62 62)⟩,⟨Z762,(R u96 Z1580 96),Z2780,Z4016⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4150,(R u65 Z69 65),(R u65 Z69 65)⟩,Z952,(R u37 Z1912 37),(R u128 Z3311 128)⟩,⟨(R u7 Z338 7),(R u7 Z1146 7),(R u106 Z2264 106),Z3696⟩,⟨Z581,(R (R Z1389 u89 89) u123 123),Z2613,Z3955⟩,⟨(R u96 Z801 96),(R u128 (R u96 Z1642 96) 128),Z2802,Z4038⟩⟩,⟨⟨⟨Z158,Z4166,Z158,Z158⟩,Z999,(R u37 (R u7 Z1974 7) 37),Z3382⟩,⟨(R u1 Z389 1),Z1194,(R u106 Z2373 106),Z3854⟩,⟨(R u30 Z668 30),(R u96 Z1433 96),Z2681,Z3975⟩,⟨Z871,(R u106 Z1753 106),Z2845,Z4058⟩⟩,⟨⟨Z188,(R Z1046 u5 5),Z2055,Z3501⟩,⟨Z483,(R u96 Z1225 96),Z2437,Z3908⟩,⟨(R u7 Z714 7),(R u30 Z1506 30),(R u37 Z2714 37),Z3995⟩,⟨Z897,Z1831,(R u57 Z2925 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4129 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,(R u37 (R Z1888 u5 5) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z319 71),Z1118,Z2229,Z3639⟩,⟨Z546,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2566 u58 58) u178 178),Z3939⟩,⟨Z773,(R u96 Z1584 96),Z2786,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,(R u101 Z1933 101),Z3321⟩,⟨(R u7 Z342 7),(R u71 Z1163 71),(R Z2274 u107 107),Z3753⟩,⟨Z596,(R (R Z1393 u89 89) u123 123),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3959⟩,⟨Z811,(R u96 (R Z1653 u94 94) 96),Z2808,Z4043⟩⟩,⟨⟨Z162,Z1009,(R u101 (R u71 Z2000 71) 101),Z3388⟩,⟨Z446,(R Z1203 u32 32),Z2383,Z3896⟩,⟨Z680,(R u96 Z1438 96),Z2687,Z3979⟩,⟨Z877,(R Z1761 u97 97),Z2862,Z4062⟩⟩,⟨⟨Z247,Z1054,(R u106 (R u105 Z2144 105) 106),Z3521⟩,⟨(R Z487 u73 73),(R u57 Z1239 57),(R (R Z2456 u64 64) u176 176),Z3918⟩,⟨(R u7 Z723 7),(R (R (R u30 Z1524 30) u32 32) u62 62),(R u101 Z2742 101),Z3999⟩,⟨Z903,(R (R Z1843 u52 52) u164 164),(R u128 Z3095 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4142 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z938,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R u71 Z327 71),(R Z1126 u94 94),Z2233,Z3651⟩,⟨Z557,Z1358,Z2583,Z3943⟩,⟨(R u96 Z787 96),(R u96 Z1589 96),Z2792,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R u101 Z1939 101),Z3327⟩,⟨(R u71 Z361 71),(R u71 Z1172 71),Z2329,Z3813⟩,⟨(R Z621 u5 5),Z1424,(R (R Z2644 u113 113) u123 123),Z3963⟩,⟨(R u65 Z840 65),Z1712,Z2815,Z4047⟩⟩,⟨⟨Z179,Z1017,Z2025,Z3424⟩,⟨Z457,Z1212,Z2389,Z3900⟩,⟨Z700,(R u30 Z1449 30),Z2694,Z3983⟩,⟨Z882,Z1788,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4082⟩⟩,⟨⟨Z284,Z1064,(R u106 (R u105 Z2150 105) 106),Z3551⟩,⟨Z499,(R u57 Z1248 57),(R u128 Z2475 128),Z3925⟩,⟨(R u71 Z736 71),Z1565,Z2757,Z4007⟩,⟨Z907,Z1856,(R u57 Z3118 57),(R Z4116 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
