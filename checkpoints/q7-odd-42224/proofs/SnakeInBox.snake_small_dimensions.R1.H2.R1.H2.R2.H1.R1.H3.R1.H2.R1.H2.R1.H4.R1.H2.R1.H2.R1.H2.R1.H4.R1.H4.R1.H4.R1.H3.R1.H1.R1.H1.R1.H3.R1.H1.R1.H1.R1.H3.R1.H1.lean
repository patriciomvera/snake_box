import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2487118 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211535) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 11806208975238511067168) (lf 1892455)) (node (node (lf 1187857) (lf 3326271) (lf 1187857) (lf 1187857)) (lf 1035927981531652258) (lf 15906611405) (lf 139104396091627)) (node (node (lf 7822230220957885309074) (lf 3228009) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7449468967) (lf 189122443133012) (lf 8892402629997261095088)) (node (node (lf 15944730714125) (lf 1835104) (lf 15944730714125) (lf 15944730714125)) (lf 12148162724) (lf 123710025195735) (lf 1711436586065690716))) (node (node (node (lf 78582687194285503361908741) (lf 3195163) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11208532131) (lf 1459212463857246212) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 16175079633) (lf 8855504637150434525356)) (node (node (lf 100615985504407) (lf 3539315) (lf 100615985504407) (lf 100615985504407)) (lf 11215908654132681342992) (lf 9224371956933029675162) (lf 2023651)) (node (lf 990879889489035404) (lf 93696104730989123407757334) (lf 6510321745) (lf 115457101795695841518534718))) (node (node (node (lf 9731907717) (lf 3227943) (lf 9731907717) (lf 9731907717)) (lf 10773348923200854310916) (lf 14027382981) (lf 1908965)) (node (node (lf 46730922074131) (lf 3473749) (lf 46730922074131) (lf 46730922074131)) (lf 1053937981860438178) (lf 14698569875) (lf 140203907735783)) (node (node (lf 84626873552489231146975240) (lf 3473791) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16174817457) (lf 68725718556701) (lf 7986667575)) (node (lf 14966579355) (lf 11585104751532957909034) (lf 1153045214430625952) (lf 141304224686305))) (node (node (node (lf 9887797112474236461060) (lf 3424565) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125906229436549) (lf 1679437) (lf 1941613)) (node (node (lf 117108257235091) (lf 3342687) (lf 117108257235091) (lf 117108257235091)) (lf 130303739125925) (lf 5839151175) (lf 62129856716849)) (node (node (lf 102815008792731) (lf 131952938975276) (lf 102815008792731) (lf 102815008792731)) (lf 12148170915) (lf 121510330736797) (lf 8255135803)) (node (lf 53330676293649) (lf 35738356211759) (lf 1876069) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (lf 8265006124671624773784) (lf 11806208975238511067168) (lf 108203214782563847118798918)) (node (node (lf 3288604689) (lf 3440961) (lf 3288604689) (lf 3288604689)) (lf 11879637129) (lf 1712209) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 3211631) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 6241869851) (lf 1007735)) (node (node (lf 10478164980977407000588) (lf 1966192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12148048020) (lf 123710025162911) (lf 1153060609606910172))) (node (node (node (lf 10000375941) (lf 3375389) (lf 10000375941) (lf 10000375941)) (lf 12013854883) (lf 13758931077) (lf 9076870067985174806694)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (lf 10994520702001000833058) (lf 1080987069898653840) (lf 62129856929895)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783085) (lf 53332555816989) (lf 2056403)) (node (lf 6375612447) (lf 100617260679318) (lf 123710025212113) (lf 9445881521099734106334))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (lf 99517413499043) (lf 1044949476048404616) (lf 7315742819)) (node (node (lf 29139004497941) (lf 3211609) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 51132995624981) (lf 140203773485231)) (node (node (lf 720660063086346376) (lf 100065759117336) (lf 720660063086346376) (lf 720660063086346376)) (lf 1466419) (lf 139103322218715) (lf 16577781975)) (node (lf 18144022470681) (lf 94905178124557991190806554) (lf 6778806307) (lf 1157564759124345056))) (node (node (node (lf 112710479126669) (lf 3359031) (lf 112710479126669) (lf 112710479126669)) (lf 56628540203047) (lf 7315497029) (lf 68726792478765)) (node (node (lf 86321931657349) (lf 3539297) (lf 86321931657349) (lf 86321931657349)) (lf 8707655931444491223180) (lf 103367511432038389123694614) (lf 13577312605488510795824)) (node (node (lf 102815008776339) (lf 116560312827956) (lf 102815008776339) (lf 102815008776339)) (lf 12282388627) (lf 9298167940976811278492) (lf 16980598971)) (node (lf 123705863954589) (lf 69823350956063) (lf 13134568226422340206660) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (lf 2617548835) (lf 17181450400) (lf 108203214782563297027211302)) (node (node (lf 10805715085) (lf 3547567) (lf 10805715085) (lf 10805715085)) (lf 96768164659336) (lf 62128917192721) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 3375473) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 8255135771) (lf 1007715)) (node (lf 86322065875085) (lf 65425170178103) (lf 1008928926708973726) (lf 140754468831452))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 125908377247941) (lf 132506789404901)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (lf 102816082665643) (lf 5704933395) (lf 69826572574767)) (node (node (lf 963870386419851410) (lf 3441021) (lf 963870386419851410) (lf 963870386419851410)) (lf 132504104607919) (lf 53332555767885) (lf 1728691)) (node (lf 4228112407) (lf 135252212498582) (lf 123709890896033) (lf 1153061708850118878))) (node (node (node (lf 1253513) (lf 3457325) (lf 1253513) (lf 1253513)) (lf 11611185285) (lf 745549) (lf 109412288176133265261609002)) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (lf 59926403964965) (lf 12544200348022960848916) (lf 1144046262788374702)) (node (node (lf 87971199090824) (lf 138548666662936) (lf 87971199090824) (lf 87971199090824)) (lf 3557187603) (lf 139103053766813) (lf 8523849851)) (node (lf 18143888220177) (lf 137451504287898) (lf 13060772241828668530722) (lf 3162371))) (node (node (node (lf 918820095555379332) (lf 3522871) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282290339) (lf 7315496973) (lf 68727060930637)) (node (node (lf 117108257235077) (lf 3424613) (lf 117108257235077) (lf 117108257235077)) (lf 1433647) (lf 1108007568553951382) (lf 132507192107217)) (node (node (lf 837756402579759250) (lf 1490998) (lf 837756402579759250) (lf 837756402579759250)) (lf 1482805) (lf 69825498701911) (lf 16846250171)) (node (lf 88521223381137) (lf 69823216705567) (lf 13134568226422339960868) (lf 3383707)))) (node (node (node (node (lf 2483134469) (lf 3408153) (lf 2483134469) (lf 2483134469)) (lf 2886000675) (lf 1613893) (lf 131407143526567)) (node (node (lf 14027071633) (lf 3211591) (lf 14027071633) (lf 14027071633)) (lf 127555161342088) (lf 16174948557) (lf 139104127590573)) (node (node (lf 10256777044239291965458) (lf 3482023) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 35737416605713) (lf 14832853147) (lf 811059)) (node (lf 8117288054694580748428) (lf 93694038668630720082395158) (lf 6510338141) (lf 14093884496544902529086))) (node (node (node (lf 13745036271621) (lf 3359011) (lf 13745036271621) (lf 13745036271621)) (lf 29140078338053) (lf 1630279) (lf 16175145191)) (node (node (lf 7748434236364146507923) (lf 3342675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129205167038635) (lf 14698586323) (lf 13503584177088541573166)) (node (node (lf 1677910025) (lf 3359103) (lf 1677910025) (lf 1677910025)) (lf 106114751766673) (lf 53332555702301) (lf 8523800663)) (node (lf 10805829787) (lf 35737953558553) (lf 1013431976714698912) (lf 141304359002305))) (node (node (node (lf 42333143965709) (lf 3309873) (lf 42333143965709) (lf 42333143965709)) (lf 15369281669) (lf 1794253) (lf 16846282987)) (node (node (lf 46732801122309) (lf 3244383) (lf 46732801122309) (lf 46732801122309)) (lf 11068532859376786292748) (lf 117112082825364) (lf 62129856946257)) (node (node (lf 50029725442067) (lf 1277980) (lf 50029725442067) (lf 50029725442067)) (lf 3959840803) (lf 139103322218701) (lf 8523833451)) (node (lf 53328528777233) (lf 35738356244535) (lf 15772475619) (lf 3252619))) (node (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (lf 15503646887) (lf 15906513101) (lf 68726792429613)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 7449485359) (lf 6510272597) (lf 132507057856721)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 11363446580124630417428) (lf 12913153249393756520478) (lf 1711436586065690716)) (node (lf 123705863938193) (lf 1581121) (lf 1062977070778040484) (lf 3178765))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 286725) (lf 286725)) (lf 123708011454609) (lf 1441187619047669808) (lf 61029942616103)) (node (node (lf 2214731789) (lf 3350935) (lf 2214731789) (lf 2214731789)) (lf 11879637157) (lf 14832738445) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 3359083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702699) (lf 189121772027928) (lf 9445818464107209818288)) (node (node (lf 10477894764999764770828) (lf 1867876) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12148162708) (lf 140202833862875) (lf 208915598770268))) (node (node (node (lf 10000343173) (lf 3244315) (lf 10000343173) (lf 10000343173)) (lf 11476967587) (lf 1459221259950268420) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 3244363) (lf 1812111379) (lf 1812111379)) (lf 58827831877675) (lf 15101206673) (lf 9298240007368015970476)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (lf 11216124835161333678124) (lf 1810525) (lf 2023635)) (node (lf 2214846491) (lf 93696104730988573316399126) (lf 6510321697) (lf 141304358985967))) (node (node (node (lf 9731907717) (lf 3260711) (lf 9731907717) (lf 9731907717)) (lf 11611185315) (lf 13356277897) (lf 1974505)) (node (node (lf 29139004465171) (lf 3490133) (lf 29139004465171) (lf 29139004465171)) (lf 1053944579064430763) (lf 981902380739747986) (lf 132507192058031)) (node (node (lf 84122774184073) (lf 3539327) (lf 84122774184073) (lf 84122774184073)) (lf 16174686353) (lf 68725718491165) (lf 17114783975)) (node (lf 14966579351) (lf 11585104751532957909018) (lf 1859683) (lf 141304224686273))) (node (node (node (lf 9887797121270329483268) (lf 3473717) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8412526040113556504708) (lf 5436448837) (lf 62129722712165)) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (lf 130303739125901) (lf 6376054855) (lf 62129722499121)) (node (node (lf 102814874558611) (lf 1409068) (lf 102814874558611) (lf 102814874558611)) (lf 12148170899) (lf 139103053717661) (lf 17114833147)) (node (lf 87046200935750735069642768) (lf 35738356211743) (lf 59930430971973) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 1441187618644951072) (lf 108203214782563847118798886)) (node (node (lf 5436088337) (lf 3473729) (lf 5436088337) (lf 5436088337)) (lf 15637815463) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (lf 16040452267) (lf 8255168603) (lf 974947)) (node (node (lf 10478164982626875768844) (lf 2064508) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1499191) (lf 140202833862815) (lf 140754468946156))) (node (node (node (lf 11074117765) (lf 3391773) (lf 11074117765) (lf 11074117765)) (lf 15235080355) (lf 15369674949) (lf 1908841)) (node (node (lf 3422773267) (lf 3490125) (lf 3422773267) (lf 3422773267)) (lf 10994736874783114616866) (lf 1728595) (lf 69826572574827)) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849709) (lf 68725718605909) (lf 2056371)) (node (lf 2080595991) (lf 135252212596902) (lf 123710025113761) (lf 1153061709118619886))) (node (node (node (lf 10268844169) (lf 3326251) (lf 10268844169) (lf 10268844169)) (lf 125905692565667) (lf 127556637982856) (lf 7315742763)) (node (node (lf 46731190542357) (lf 3227993) (lf 46731190542357) (lf 46731190542357)) (lf 26941055131685) (lf 46734814781461) (lf 140203773452463)) (node (node (lf 87971199107220) (lf 102264782405656) (lf 87971199107220) (lf 87971199107220)) (lf 3691421747) (lf 123709890977949) (lf 16577781943)) (node (lf 35736342749213) (lf 102816351084699) (lf 7181492323) (lf 1157564759124345024))) (node (node (node (lf 112711552868493) (lf 3408183) (lf 112711552868493) (lf 112711552868493)) (lf 1324087980348203042) (lf 5167947789) (lf 68727060930661)) (node (node (lf 99516339658901) (lf 3342691) (lf 99516339658901) (lf 99516339658901)) (lf 1062946280693907596) (lf 122609976533143) (lf 13577312604388730732592)) (node (node (lf 120407194820755) (lf 1474612) (lf 120407194820755) (lf 120407194820755)) (lf 12550824099) (lf 9298154428528259072156) (lf 17114816747)) (node (lf 106113677910169) (lf 34638576148511) (lf 13134568226422340206628) (lf 3490053)))) (node (node (node (node (lf 872488965) (lf 3211543) (lf 872488965) (lf 872488965)) (lf 2885984291) (lf 140750441808032) (lf 131407277777123)) (node (node (lf 10805715081) (lf 3178821) (lf 10805715081) (lf 10805715081)) (lf 127555161342116) (lf 1513262256791060496) (lf 139104396091565)) (node (node (lf 47832446984211) (lf 3408241) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 104576584825608357357961242) (lf 1007699)) (node (lf 121506572230797) (lf 30239992635415) (lf 1144037465621479582) (lf 2089087))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (lf 29140078338083) (lf 117111747289221) (lf 15638257893)) (node (node (lf 12013707411) (lf 3195219) (lf 12013707411) (lf 12013707411)) (lf 129204361732267) (lf 6107619411) (lf 69826438324327)) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (lf 12953460909) (lf 68725987057749) (lf 1126035161941164210)) (node (lf 6375596055) (lf 1107986125593821334) (lf 141302345474209) (lf 1148555360443678942))) (node (node (node (lf 1155085) (lf 3522861) (lf 1155085) (lf 1155085)) (lf 15369347237) (lf 876621) (lf 16040960235)) (node (node (lf 29139004465157) (lf 3539291) (lf 29139004465157) (lf 29139004465157)) (lf 26941055082509) (lf 121510330671253) (lf 1144046262788341934)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (lf 3959873587) (lf 123709890928845) (lf 8389615723)) (node (lf 35736342732825) (lf 137451504222362) (lf 15504023779) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 3359035) (lf 918828891648401540) (lf 918828891648401540)) (lf 15503515811) (lf 100344827939109294114897932) (lf 68727060930605)) (node (node (lf 117110136316053) (lf 3457381) (lf 117110136316053) (lf 117110136316053)) (lf 3288719403) (lf 1108003719927611542) (lf 132507192107185)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638464533) (lf 69825498701855) (lf 16846119099)) (node (lf 106113677893785) (lf 69823216672815) (lf 130307497681061) (lf 3178761)))) (node (node (node (node (lf 4630618117) (lf 3424537) (lf 4630618117) (lf 4630618117)) (lf 6644097059) (lf 55531042086981) (lf 127008828350631)) (node (node (lf 14027202705) (lf 3227975) (lf 14027202705) (lf 14027202705)) (lf 127555161325704) (lf 14027432081) (lf 130307497500845)) (node (node (lf 87421443301523) (lf 3359091) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 14967070931) (lf 679987)) (node (lf 990879889489084564) (lf 93696104730989123407855654) (lf 53332690051153) (lf 14093884496544902398014))) (node (node (node (lf 145136608681988) (lf 3178789) (lf 145136608681988) (lf 145136608681988)) (lf 55528894341157) (lf 21878194247) (lf 1908967)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (lf 102816082649251) (lf 14295916691) (lf 132507192090855)) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (lf 132504104607917) (lf 68725987057693) (lf 8523800631)) (node (lf 10805829783) (lf 35737953542169) (lf 1153045214564941984) (lf 141304358904033))) (node (node (node (lf 42334217707533) (lf 3326257) (lf 42334217707533) (lf 42334217707533)) (lf 99517413499013) (lf 1925325) (lf 16040943787)) (node (node (lf 83418980732527781374738436) (lf 3277151) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532857727317475340) (lf 990909030104334484) (lf 62129856946225)) (node (node (lf 50031738724379) (lf 139648446742556) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 123709890863261) (lf 8523833435)) (node (lf 53330676293661) (lf 35738356244527) (lf 15504007331) (lf 3260675))) (node (node (node (lf 1433745) (lf 3244351) (lf 1433745) (lf 1433745)) (lf 127005338427555) (lf 14832738501) (lf 68726792233005)) (node (node (lf 117110136283269) (lf 3424615) (lf 117110136283269) (lf 117110136283269)) (lf 3154468903) (lf 5839167513) (lf 141303419314353)) (node (node (lf 18143888236565) (lf 1572928) (lf 18143888236565) (lf 18143888236565)) (lf 1387137825643986964) (lf 12913288357932669026334) (lf 208915598884972)) (node (lf 123708011454621) (lf 35738356228145) (lf 1044961022799544484) (lf 3195149))))) (node (node (node (node (node (lf 286739) (lf 3260687) (lf 286739) (lf 286739)) (lf 7084274890716363292816) (lf 1441187619047669792) (lf 61029808365607)) (node (node (lf 3288473613) (lf 3375425) (lf 3288473613) (lf 3288473613)) (lf 11208532105) (lf 15906480269) (lf 139104127639781)) (node (node (lf 7822230220957885309060) (lf 3539307) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702695) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 10478164982626875818004) (lf 138553766936676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 99517749035156) (lf 123710025195679) (lf 141304224768237))) (node (node (node (lf 11074084997) (lf 3277083) (lf 11074084997) (lf 11074084997)) (lf 12013838499) (lf 14295867589) (lf 9076843046387410583718)) (node (node (lf 5570207763) (lf 3260747) (lf 5570207763) (lf 5570207763)) (lf 58827831894059) (lf 16174948497) (lf 9298226494919463764140)) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (lf 11216124826914795126800) (lf 53332555817045) (lf 2023603)) (node (lf 2214846487) (lf 100617327796375) (lf 6510223393) (lf 141304358887647))) (node (node (node (lf 10268778629) (lf 3309863) (lf 10268778629) (lf 10268778629)) (lf 12148056227) (lf 127557309087940) (lf 1925227)) (node (node (lf 46732801122323) (lf 3539285) (lf 46732801122323) (lf 46732801122323)) (lf 1053944578930204834) (lf 1744981) (lf 140203907735727)) (node (node (lf 88520954929289) (lf 94568200896536) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607889) (lf 105180088500219139439820828) (lf 17114783959)) (node (lf 999887088878043286) (lf 11585104751532957843482) (lf 6913040483) (lf 141304224555201))) (node (node (node (lf 95117487743109) (lf 3506485) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 6241787981) (lf 68727060930667)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (lf 792728653582860428) (lf 6376054807) (lf 13577312605488510992464)) (node (node (lf 120407060603027) (lf 100067638165556) (lf 120407060603027) (lf 120407060603027)) (lf 12550856883) (lf 139103053652125) (lf 16980599019)) (node (lf 88521357631641) (lf 69823350956087) (lf 59930430971941) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3490065) (lf 1335443) (lf 1335443)) (lf 8265006124671490523280) (lf 12953452704) (lf 108202919607636519910162470)) (node (node (lf 5436219409) (lf 3506497) (lf 5436219409) (lf 5436219409)) (lf 15637733513) (lf 53331750395921) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 6376087579) (lf 974931)) (node (node (lf 88521223397517) (lf 2080894) (lf 88521223397517) (lf 88521223397517)) (lf 34638441930791) (lf 140202699612375) (lf 140754468946140))) (node (node (node (lf 13221601413) (lf 3440925) (lf 13221601413) (lf 13221601413)) (lf 15235113123) (lf 14295801989) (lf 62129454243941)) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10994736881380318601250) (lf 5839167571) (lf 69826572574823)) (node (node (lf 819742003801809042) (lf 3391869) (lf 819742003801809042) (lf 819742003801809042)) (lf 12953460911) (lf 51133398294557) (lf 1859795)) (node (lf 4228112411) (lf 135252212596886) (lf 141302345490593) (lf 1153061709118619870))) (node (node (node (lf 10268844169) (lf 3391789) (lf 10268844169) (lf 10268844169)) (lf 125906229436579) (lf 127557309087880) (lf 7449960547)) (node (node (lf 29138736029701) (lf 3342681) (lf 29138736029701) (lf 29138736029701)) (lf 26941055131661) (lf 6241820741) (lf 1144046262788374758)) (node (node (lf 84122707067016) (lf 105563317338136) (lf 84122707067016) (lf 84122707067016)) (lf 3959857203) (lf 139103053766869) (lf 16577650871)) (node (lf 35736342749209) (lf 102816283967642) (lf 6913024035) (lf 1157564758318907584))) (node (node (node (lf 95118293049477) (lf 3424567) (lf 95118293049477) (lf 95118293049477)) (lf 1324114368627269666) (lf 7315628109) (lf 62129722662989)) (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (lf 1062944631225090188) (lf 1108007568553951430) (lf 132507192107241)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 12550824083) (lf 1826911) (lf 17114816731)) (node (lf 123705863954585) (lf 69823216705591) (lf 13134550210374361710628) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3227927) (lf 2483101701) (lf 2483101701)) (lf 3422855203) (lf 140750441808032) (lf 128108608643271)) (node (node (lf 11879456905) (lf 3227973) (lf 11879456905) (lf 11879456905)) (lf 1044931881714614408) (lf 1513271052884082704) (lf 132507057627309)) (node (node (lf 47832447049751) (lf 3441009) (lf 47832447049751) (lf 47832447049751)) (lf 62125695688749) (lf 14967087323) (lf 1007667)) (node (lf 121506840682637) (lf 34638307581975) (lf 1144036915530088606) (lf 69826438225983))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357404707) (lf 125908377182341) (lf 15638257893)) (node (node (lf 10403111059) (lf 3227987) (lf 10403111059) (lf 10403111059)) (lf 102815948431523) (lf 12470404365078758055954) (lf 69826438291503)) (node (node (lf 1677910037) (lf 3506557) (lf 1677910037) (lf 1677910037)) (lf 11879686289) (lf 53332555767837) (lf 2023543)) (node (lf 6375858207) (lf 35737953558581) (lf 141302345375905) (lf 141304359002353))) (node (node (node (lf 15944059559941) (lf 3178801) (lf 15944059559941) (lf 15944059559941)) (lf 12148056197) (lf 876635) (lf 15906726115)) (node (node (lf 46731190509573) (lf 3277149) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416781) (lf 120960574963908) (lf 1144045712696983726)) (node (node (lf 32437673631771) (lf 126454307012636) (lf 32437673631771) (lf 32437673631771)) (lf 3691405347) (lf 139103322218709) (lf 8389615707)) (node (lf 53328528777241) (lf 1126002723126591642) (lf 15772459235) (lf 3195139))) (node (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (lf 12282355879) (lf 14027432133) (lf 62129722466349)) (node (node (lf 99516339626117) (lf 3539301) (lf 99516339626117) (lf 99516339626117)) (lf 3288719399) (lf 1108007568553853078) (lf 132507192074417)) (node (node (lf 981886983818403986) (lf 139650191573046) (lf 981886983818403986) (lf 981886983818403986)) (lf 1387139475112869924) (lf 69825364451415) (lf 2072701)) (node (lf 123705863938201) (lf 69823216672799) (lf 130307766132933) (lf 3211529)))) (node (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (lf 6644129827) (lf 46734412128261) (lf 135805726941351)) (node (node (lf 7674638256168252833928) (lf 3342663) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400875) (lf 132506252353741) (lf 139104127393965)) (node (node (lf 100615582834835) (lf 3391859) (lf 100615582834835) (lf 100615582834835)) (lf 62125695672337) (lf 16846151899) (lf 13651140118577370775602)) (node (lf 990879889489084556) (lf 93696104730989123407855638) (lf 6510338129) (lf 14093884496544365527102))) (node (node (node (lf 145137145552900) (lf 3195173) (lf 145137145552900) (lf 145137145552900)) (lf 55528357404677) (lf 15503909063) (lf 16175145189)) (node (node (lf 15944596496403) (lf 3391829) (lf 15944596496403) (lf 15944596496403)) (lf 129205167022243) (lf 14698602707) (lf 140203907735787)) (node (node (lf 1677893641) (lf 3408255) (lf 1677893641) (lf 1677893641)) (lf 132503030833297) (lf 68725718556749) (lf 7986798679)) (node (lf 14966595743) (lf 1531963) (lf 9445746397716005126304) (lf 141304358904001))) (node (node (node (lf 24740957888517) (lf 3375413) (lf 24740957888517) (lf 24740957888517)) (lf 125906229502117) (lf 1925339) (lf 15772442795)) (node (node (lf 86321931657363) (lf 3293535) (lf 86321931657363) (lf 86321931657363)) (lf 11068532859376786243596) (lf 120960574849172) (lf 62129856913489)) (node (node (lf 10404368998033204142098) (lf 100067101294636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282405043) (lf 139103322218653) (lf 8523833403)) (node (lf 35736342700049) (lf 35738356244511) (lf 15772442787) (lf 3285391))) (node (node (node (lf 1433759) (lf 3277119) (lf 1433759) (lf 1433759)) (lf 127005875298467) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243499) (lf 6510272537) (lf 9445818464107210014928)) (node (node (lf 18143888236557) (lf 1736788) (lf 18143888236557) (lf 18143888236557)) (lf 1387139475112755220) (lf 12913288357932668993566) (lf 208915598884956)) (node (lf 106113677861009) (lf 35738356228129) (lf 1062975421309026468) (lf 3244301))))) (node (node (node (node (node (lf 141839281831940) (lf 3293455) (lf 141839281831940) (lf 141839281831940)) (lf 8264866511433774596240) (lf 1441187619047604256) (lf 61029808136231)) (node (node (lf 3288473609) (lf 3408193) (lf 3288473609) (lf 3288473609)) (lf 15637733541) (lf 8707854109071898083468) (lf 130307900350637)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 6241869907) (lf 9445818463007429755056)) (node (node (lf 10478164982626875817996) (lf 1884262) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 99517749035156) (lf 140202833862871) (lf 141304224653533))) (node (node (node (lf 13221568645) (lf 3326235) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 15369609413) (lf 9076870068535266164902)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (lf 58827831861283) (lf 132506252353681) (lf 1957999)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 11879702701) (lf 68725987057755) (lf 2056419)) (node (lf 4228128799) (lf 135801968320663) (lf 12986944728738600452128) (lf 140204578824415))) (node (node (node (lf 10268778629) (lf 3195179) (lf 10268778629) (lf 10268778629)) (lf 15369281699) (lf 114362498449544) (lf 7449976939)) (node (node (lf 15944596496389) (lf 3359063) (lf 15944596496389) (lf 15944596496389)) (lf 1053944579064422562) (lf 6241820755) (lf 140203773485287)) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (lf 8855301943827497320592) (lf 123709890978005) (lf 17114783927)) (node (lf 1318945) (lf 11585104749883086422042) (lf 7181475939) (lf 141303419248833))) (node (node (node (lf 95118293082253) (lf 3522869) (lf 95118293082253) (lf 95118293082253)) (lf 56628540137507) (lf 6241755205) (lf 68726792478821)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (lf 1062946280693907620) (lf 52232641372183) (lf 13577312605488510992432)) (node (node (lf 120409073885339) (lf 105565196386356) (lf 120409073885339) (lf 120409073885339)) (lf 12282388643) (lf 9298167940976811344076) (lf 16980599003)) (node (lf 106113677910173) (lf 69823350956079) (lf 59930162274341) (lf 3424517)))) (node (node (node (node (lf 10872832132) (lf 3358995) (lf 10872832132) (lf 10872832132)) (lf 1335331) (lf 17181450416) (lf 108203214755541699262988326)) (node (node (lf 82209907429036952849055752) (lf 3522881) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879620745) (lf 62127843418129) (lf 132507057823917)) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (lf 1071953480082866342) (lf 6107586587) (lf 974899)) (node (node (lf 121506840682651) (lf 139654889193596) (lf 121506840682651) (lf 121506840682651)) (lf 34638441930775) (lf 140202699579551) (lf 139105000063196))) (node (node (node (lf 11074183301) (lf 3473693) (lf 11074183301) (lf 11074183301)) (lf 8338730055520019054755) (lf 15369543813) (lf 197919610052710)) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (lf 96218878664867) (lf 6107603027) (lf 62129856897071)) (node (node (lf 963857191877664914) (lf 3416479) (lf 963857191877664914) (lf 963857191877664914)) (lf 16174686383) (lf 68725718605853) (lf 1859763)) (node (lf 6375596059) (lf 1107986125593821334) (lf 141302345474257) (lf 1153061709118554334))) (node (node (node (lf 1187977) (lf 3440941) (lf 1187977) (lf 1187977)) (lf 12148121765) (lf 127557309071496) (lf 7449960491)) (node (node (lf 46730922074117) (lf 3359067) (lf 46730922074117) (lf 46730922074117)) (lf 59926672416811) (lf 6241820693) (lf 1080995317913796782)) (node (node (lf 87971199107208) (lf 1245208) (lf 87971199107208) (lf 87971199107208)) (lf 3557187619) (lf 121510733455517) (lf 2056315)) (node (lf 53330676293663) (lf 137451504287914) (lf 7181459491) (lf 1157563658807279808))) (node (node (node (lf 112711552966797) (lf 3473719) (lf 112711552966797) (lf 112711552966797)) (lf 11745419427) (lf 6241755149) (lf 62129722662957)) (node (node (lf 99516071190661) (lf 3391845) (lf 99516071190661) (lf 99516071190661)) (lf 1062946280693858444) (lf 999917328870719638) (lf 141303419363565)) (node (node (lf 120409073868947) (lf 105565330604086) (lf 120409073868947) (lf 120409073868947)) (lf 6863008549520194945170) (lf 69825498701915) (lf 17114816699)) (node (lf 123708011454623) (lf 69823216705583) (lf 13134568224772871192612) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3277079) (lf 4630585349) (lf 4630585349)) (lf 6644080675) (lf 140750441808032) (lf 131407277777095)) (node (node (lf 11879587985) (lf 3342661) (lf 11879587985) (lf 11879587985)) (lf 127554490237064) (lf 15101206733) (lf 139104127590605)) (node (node (lf 10256777031044749778962) (lf 3457393) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62126769446959) (lf 16846135515) (lf 811091)) (node (lf 720662262378037388) (lf 65424633159703) (lf 1843297) (lf 14093884496544902529118))) (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (lf 55528894275619) (lf 1026937276964839556) (lf 16175145191)) (node (node (lf 12013756563) (lf 3277139) (lf 12013756563) (lf 12013756563)) (lf 129204227498147) (lf 14430150867) (lf 13503521126143666995246)) (node (node (lf 2214797335) (lf 3539325) (lf 2214797335) (lf 2214797335)) (lf 16174686381) (lf 68725987057741) (lf 8523800679)) (node (lf 86441664369572614550798358) (lf 31339772813337) (lf 1153045214564942032) (lf 141304359002337))) (node (node (node (lf 24740957921293) (lf 3211569) (lf 24740957921293) (lf 24740957921293)) (lf 15369412773) (lf 181426532859980) (lf 15906726059)) (node (node (lf 46732801187861) (lf 3211615) (lf 46732801187861) (lf 46732801187861)) (lf 11068532859376786292772) (lf 120960574963860) (lf 1974385)) (node (node (lf 32437539397651) (lf 131951865233436) (lf 32437539397651) (lf 32437539397651)) (lf 3691405331) (lf 123709890928797) (lf 8389615675)) (node (lf 35736342732817) (lf 1126002723126591642) (lf 15369789603) (lf 3227907))) (node (node (node (lf 148437157003280) (lf 3440955) (lf 148437157003280) (lf 148437157003280)) (lf 15503581351) (lf 14832771277) (lf 68726792429645)) (node (node (lf 117108525670533) (lf 3359079) (lf 117108525670533) (lf 117108525670533)) (lf 4228259887) (lf 9076798001593970114710) (lf 141303419347177)) (node (node (lf 981886983952621714) (lf 1523770) (lf 981886983952621714) (lf 981886983952621714)) (lf 1387139475112869908) (lf 69825364418591) (lf 68727732019293)) (node (lf 106113677893777) (lf 96114251522628260181950494) (lf 1062977070778040516) (lf 3326217)))) (node (node (node (node (lf 4630814725) (lf 3522841) (lf 4630814725) (lf 4630814725)) (lf 87650737709102135901454371) (lf 55531042021381) (lf 131407143297191)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (lf 32438747504683) (lf 132505178579089) (lf 9298240007368016167116)) (node (node (lf 118207768879251) (lf 3424627) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446929) (lf 14967070875) (lf 2056439)) (node (lf 990878240020267148) (lf 93696104703966975552176150) (lf 6510338081) (lf 14093884494345342271550))) (node (node (node (lf 84122371432581) (lf 3211559) (lf 84122371432581) (lf 84122371432581)) (lf 55528894275589) (lf 15436792007) (lf 16175145189)) (node (node (lf 29138736029715) (lf 3424597) (lf 29138736029715) (lf 29138736029715)) (lf 837765199746654370) (lf 14430134419) (lf 132507192090799)) (node (node (lf 2214797321) (lf 3441023) (lf 2214797321) (lf 2214797321)) (lf 12953460881) (lf 51132995575837) (lf 7986798647)) (node (lf 10671579287) (lf 11584834533905444192282) (lf 1153045214564843680) (lf 141304358772929))) (node (node (node (lf 42334217805837) (lf 3391797) (lf 42334217805837) (lf 42334217805837)) (lf 125905692565637) (lf 15705260236) (lf 9224444023324234498218)) (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (lf 130304007577771) (lf 1761367) (lf 62129856913457)) (node (node (lf 10404369013426501148690) (lf 105564659515436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550840499) (lf 139103053717709) (lf 8255266875)) (node (lf 53330676293657) (lf 69823350956091) (lf 1053968771944571042) (lf 3293443))) (node (node (node (lf 11678236816) (lf 3309887) (lf 11678236816) (lf 11678236816)) (lf 127005875364007) (lf 13758931085) (lf 132507057873125)) (node (node (lf 7822122132367603810436) (lf 3539303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468971) (lf 6510256153) (lf 9445818464107210014896)) (node (node (lf 51129505521691) (lf 1753174) (lf 51129505521691) (lf 51129505521691)) (lf 99517816152213) (lf 12913288357382577635358) (lf 1711436586065690716)) (node (lf 123705863905425) (lf 35738356162593) (lf 1062977070777794724) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p2487118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d762a68b5c96d703441be48c79276231a5b4c36507a12d9e28c817296cb07f45b1c33f082921f603b83f7100a242c43e4b6184b20a5a408c1bd012e01fa06dc00701b61f44493881096bf10c426a4b5d8972136a5adc5d308562d6631985fa96af10c422f4b5584b210d42fd4b538b0212f42764b51824201fa5a7c1c708092d36118837496970f942014a01940221ca5a4c4b909a92d1e12385f8927324e449d885c968b0cbc03f4b438cfe2d062ea85f6967f03c426c4b3d808e10b42254b3b8c861c1a275c4eb088d0d1621284d486630d14198807e9673025c183807e9127108c44f892711251f4e3e9889f08ad2cde1a68374966b0e741cd811304d22cce13389c896630c7c24886ea965f18ec21f4b2d8ea21dea595c34d06f62ca64ee877a95bf2494498420d8f221e34340869115bd0826104807904191e7e1328279130e171439b860a8f3b1e7c384879c964f1d741e04b258e1e1c543cd4b238e221c542f68b2193860dd258fc6c5065e1c1245fc533117d2a9e18683070531230e3ab83d90efa274c20348bf8fd20dec38a871b0efa134449887ed924a22fa3f4c86110ca1fa43f6893111862a9a58ec33315f12c6e39d83ed07392c6638a877c962f2c4458ac07f162705841e84b1185620f3a587c42b0bed2c36257852b09a12c2e35686e496131d341d64a358f7228d2583c43d09ed2c160b18a4a9607175c2fc4b019142115a57fc35307b20f0a418c7ed10612bf63db8afb8b0e1d143d64af984860a4257bc72909e12bd615a83d4931f0f944c783d095e703b4578c56315df12dc26b498f8ed21dbc4c747e38fc622a2576c5710f352bae0dc83d095d30c9c03f43a984ea0ea2573c72d09ad2b96071838295c7125c2e04ae18eca2b7e3b3845e95bb143428485a695b703b40a34ad98f362b5e50e892a95ab0a64110829a95a709d403f4ad181da2562567c36d06d6003a566c247052d2b2e2e985f695931a642fc424984920e02415c92f10552b1e531837c958b19843804ac38d1617e2560c3370d261c1a55fc5b70b8206f41024abd866e0a6a55dc74707592ae623e847b0f112ade13c8296956b1d8c3c4485f86fa1f963f2885e95670f642004ab18ede0f5a517c43d0e9213ca3f2c7e5145d2abe3a88aad8cf21dea555c0e109761362554c7570ef92a9e26887130ef92a9639085f8954722fc492882c95431c7c1e84a9f923224ca54ec42b0bf52a6e121832704de0a5254cc27106ce0eba54bc7470f552a564e185ec95270b94173848500e12306479891911812a4613a8a8f87521c941d84a8d84e20d9c1d44a8b848e17ea419c7ef1065214648c8850951309dc03f4a87949a17ea542c32d00fd2a0e48988ef925e23ba540c29b053208841314a7f853a0f5253ec245070129ee25c84d694f311342258475086d29de29d818a949b1cb42eb8a4d09b129d62c38a738e8a13c2538c5410f0129be21e862494db17144c34a6b902629a6494882092f3221c426c92f1099213e427886092c30d8c06f8382909f2494427495f92be0ccc19b897892bf257c1a0896094cf0ccc127829094cb1a643c54a639356221a530c0e10299297e129829094bb24a44234a5b8b0a148252cc35f0701295e321898894ab12842264a5383d601fa528c5f70e5a1352527c4a10b812936070800e949712ec05c4a498856190422548f1924a23c2523c6030f312916100898094870d0438246058c0a1e62421c90b1085288e5118402948307040b94a3f87da1e6a51ec6af0d5228ee03b8457100224a44504a398aae135a51bc5630f1928d63b1878a9467155426b4a3193a6102a472c8e711c928be443840a945b12dc2794a2b925a244a514ca1d1221289e1b180e707052896073800e94471e64504ca09127123ee49288fa90e31fbc4384a21886a17f250fc8ed143b24ec49c4a1b87020e0c07389a294331da43994a1789761cca50ac5d30c6a188a509c36306c2003a508c1bf016a04b2507c56d0f2d283625b84f0941724fc436c92510d9282649d8884940f0ddc433c7ef10cd281625b84ec9033217c4978818940719843bd491b8e3a1df448d8a01927624aa4ffc0e10976135a4fec5410ef927ee0ff807e93f3246c38e49f780ee00ec3ff89270fe527d607c838693e7019c17749f1913a202603b87e3101127be033809c93db08ec1ba49eb844e0a024f4c1ef040601fa4f3c341052527961e0877b059e100a4f1c68f04ba17e24f0c34300960a624efc34d0f020ddc4eec9b31261276e3f688c293b30d341bb49d583be27524ebc9d308092756202877d13a7221c496c92f1259274612b838491ef24ec47b49cf910a273649d88689397062c0c2805d02ae05544e4c00700ee1f544948800938f062c0c2806302ae1ff43ecc0070faf1f643eb49c58bd6270e43189c1923223ca4dfc34b06ed223e3f7888e937b15344ddc55f08bd26e6083839c917b24bc45e49b78a92156422f49b5800e115c3eb8923114526ce3f4886093631d5c3bd49af894e0d0c38249ad800e1f8c3f049ab925e217a4d4c3370dfd269e03b8325134b1ffc493885483d307e40f4807e9347091412a800e934318e413c8298933f088c007499d84d21abc305499b885613524ccc97712c626241ec89978636100a4cac3810706037c0778993848a003a4c8c3b512d5251e1da83b9128d) (ReplayFast.packedGroup 6 0x1cca48cc3651561120e1a783510fb10a3614683aa88ff245c24182eb08fe136a48bc48108fa136a485c3650ede0f3a482c76f07a105b625c877302da151c52d49038e4a2a82480c56f0ae222a43ee8807135a17243f0411b86da12ec08d8169017123f603f81610799239e3c1877b0a5e150c3a988a291bf1ca426c48dd8e62136a469c34b073923461a5839a919f05bc007483b97c61f6441d88a30cee0902465c7571655220e3b38bc49103220c440485b9106216a425c8831095209e44188268fef220c3fb445791be115a03bc8df00ed001e46f80069173237c46e47db92161f6a25ac923096922de4918900916b248c46548419246210240ac9231029226e491889a900724a4401489192522c023eac9290fa91fee49487fa8fd7249c3f548539122214a453c925114d00864928020907324bc41c4875925e21d2406c8e7101911ce47384728fff239c3ff47df91ce1f7a047c919011d22ce48c89169157246447e465192761942289c93b0a25087e49d821e836f24ec0db40ad927602b238ec9210e39229e48f871c9073247438e46519206194241ac9050ca1144e4678512901f234c289480d91a2144a25ac8b50969202e45c84b4900f22dc25a4803916612d2239c8ab08e5115e4538456843f20e410f41b7906a06da056c80f0159023e405808e8fff20340474077900e01da3f5c7ff00ed1f9e401807680431f9c01047df8fd60082003c7df000d1f6e3ed8006966b1cf459a4bd9876e2f6258bc365162d2e8e2a98ba295670ed4559499d8e7e26725f5c64317d52f1625c8bc496fb1a245be4b1186ca2c421d4c36507512c6e1a98b1a84930d8412449eb861227aa5f9c30b17e531d6251807e98e71ef420a4c718d5a17143054c6f8b0e16ea636c749087a18825dcc43d177131ae40b83d387a601da27ac54109e931a63a3876f0f65319e13b830e8fab1f540034c6592722762631c0410521318643a892f1279317e0258b1c90f3224443c4873927621ca62ec33515d1316e2eb822e98b31c9c31149f982520eb23e8c00704821f44493883a91d7161c25085b68fc324ec4fc432b867a0cac03f45d1800e17443f0888311d5315e15a83ce98ab1dc41e749ef809a27ba629c33500fd1f5e0ae80070fae208a484c4a30b71228622b86b7114224a44844c5189e21cb431147e388ae1f8c4254847808a053a410c9291042211c0ae80050555313e3a6812b0759313639587ac9897145c28a87ac8907120424182ea98931df4623c9dd06f9311639583aa9887161c3d94c4184a20a4261fc36515bf1dc415c83ce90c32b7c4304c3d8d7a1eaa61dc68f0bfd30e60b983d08aef15dc2ba8a3a906f20dc03b4c378176052241bc7ff124e20da61ac68f1867094c2ff4c318d8e1eaa27ac0d717f913be277872309e930be3a8877c907b24a441e48938e9210f427a48059126115a1e9c90b10090f361e9872b07992b7e56f8aa8985b145c28c83d093df12944f74c2b886e113a614c6370d821c122b5c1790ad5309e027809c984b1af4341870295ef1d142c38af70f59308e21e84ec9843047c2784c1f8cc217fa60ec3ad075604845694c1b84ea0eaa5fcc75117f1306638287070902305e329845e982b00bc0814c1380a2053a608c47b08ee1112607c73109e1283e3538a0e981b02ec605c05102a1302619f8a848cb31d1c3d787ad0e5619641d582790d9d301e092814e8f63041c0e247af8f621c7c3d74c058942161c2df4c0380960542600c02705212ffe31e85f696c301245b04bfd97f20dda5fdc10709e12fe64308adf0ef92fde028829a97eb041c2b684f097e7196c1604bf184860ad41724bef856a08ba5f6c16303352fae1a1804f05312fa61a6837a97cf1d443cd4be580ce07c40d04be3924e1f440034895924622525f0c27907552f7e028829897bb1d0c2ed873297b71a443c44bd98696032440c4bd789e613d425e859297ab0ccc2074bd38eae2f4629d877c915322a422b481986ee20640a04bcf86be0e1a5e6c6610f1d2f2e1a5839e97930d341ec8a9e978f1c8c26a4bc58a9a14825e1c55709b92f063b88b68977f1cc41c34bbd870a1cc426c4bbb91e617aa5dcc05108952ede2e585cd136910061dc83d906a610044e78a9e976b0d2c1ba4bb3821a04244e44bb186960de25d7c3bb06f92eb63bd8bab94561baa54fc1110e820e724d2c339065201fa190c321134a01da479ca9f11e521a6335877a9037249440d481f88fa13523f7c7ef103d200640080768fe321a43f8888508092ea62e286089387270c1bd4ba78e52135a5d2c0b102ed2e8e39485c108ea1352181c30305852e8612b838084bb09741c34b9f8c6217e25cec129075d2e6e3b1898c9147228c22b4b9983a610125cbc12509e52e0e05a8b82972b0c6c2054b9383be10125c8c7270c8217e25c7c6350bf12e3609283ac9717012c0a74b89828a0a4246ac2710755229646a87dd88ae1f744524b8780de0bba5c2c309044e0b1a5c1c1bf02ed2076473881c97031c9c2ea89b70f112dfe21785fa96fb0ae41764b478ba618d45a349fb83da27ea5bdc5d30e9210f4319862496f30c6c3398b7695b32b643bd4b778eae0f643bd8b7593a6100a5b9c5eb16e31c443bd4a238e2a1c3c5114b6f879e0f343b981bf02e52db60ef8a310ef5227e245849108ae018444f89270ff1)) (q (ReplayFast.packedGroup 6 0x376e5f38dd994122e4a6ebc801126e1f546eac8671ba708dc1ba4dd1863e2b7e3388ade825b070c0964dbb86ee36ec3be4d3d9a7a183a6e7c58709da1ca43d64621887a18826e6c0f91471033e06080cf0fa9372e2958a3a9b9303e45df8a38997f32743568cbe9b8f1c8c26c4dc58a4e370e3aa877c9b8319c43c14dbf8efa1dec2368527114536f6201840b1aae0f840f08a3a9b7702ec6dcc52309ad36de5d78375019a120a6dac5570b7536ce40087e70faa120c05f8376989b06ec0de8c4c97572eac3c14db18132111a6d7c0bb02a136b61f383e9147536a63328da89b570c5c56f8a3b1b531d4c3bd4da7863e0c5c087887c9b4b1ac43558a3a9b47008c01782969b43009c01982969b3f094403682ef05ca195c1634d9d896e266a5d4c62d0e6e1ab45d44c718c5a31c26cdc9ab175d366647987829b2f2cb41f289d69b2b111c6c9c4190bd136462998782989b31341d648bb8e3a1f8443388bb12560dec26885e70f01363e3c787270bf1363627984ed038602bc0964d6d9ada2e4a6c5c47b086d362664e87110c112f5e2798bd70e62313a6c3c24f070101863f587f900c136160a880af026135f63ac8d7c9b070f9c18b84089997198c6654d81896e13526bfc6ad193a1e743ac8c969afb1d6c51d44ef820e13ba6bdc0f109b2009c0a64d798a9a135a6bbc75b0f2d2cfe2168b3e991f12446474d7585fa21f26b9c7070dfa0c1c36a4d7183b6169a6b7c1db01ae102c6b6ca6306ed35ae33786e6820b1d9c2a6878c820304040048104950b35ac20881e7150a103a6b5c1f716c535a63b2878a9acf03444914d658fc221726b1c7670f1935861b088d49abf11ec2ff4bbd8496097c0074a2b870a2ef41b18361145535762e986249ab71cc426b4d598eca1cca5aec43516b92b0e31f8ac2945710d4007477f8efe28ac3744d5787c635560e784049aa70c6c339840713a61dea6a8c30d0f55121e24c84869a970c246a54d4f847e0de262bc36b18ad35361b6816307a1352639d83b501ae35226a5c22705812d161a18b449a930f944914d4786960f941ce4d45849e29626a1c36507591fee0c2818b035a018c3fd88009a8310ec44d88a293e327c421d4d3f8942113a69ec8ab10dd34ee2a9849d0b8131d62dd85c10b1631d269cc5470b0616ea69bc8df08f62e9a69ac7150f3134ce1b38d3186d2003a697c35506ae1f52695c42b1a5617ea696c587140930f63b887bb0e8e30f2695c72d09b128c651887829a532cb4693ca2b0dcd34964e089330ef5348e3bd8a2b0dc934863bd89dd06e9347e19d84169a3b175c4f14d1b8786029c68cc3c10786192c0ae8d17904e22a268ac129097e28ba689c35d070907260aa81c9030928f637586e70922122c51e4d1187da0d4c6518a0b153d275629989d49a1f13041b187329a1b118c4514d0b8ada2f9a684c02f001d34161ee8d0508090d6e1ad84b11071341e3ab89fc9a0b068c1e14ccf86a604346674d038d7a1dac3d44d01914617243ec4cff80da068267eca5d100133ee1c0838906c60d8466e46478c8e28ea483c3ed0f3119f633e8457120d33e61e383c1035a0572452c1dd08151516452854499ef06ac1e14cf58a7a19c43bc4cf386c6003a678c8ad092533be2e98b8e99db12f43994b078e922c1a675c6a90c1133a60ee87e699cf175c2fe4ce58c9e0aaa667c3eb073933166628ccf0cda2242671c6a718d93386345878887e70fd41f9880099bf120c4514cdd81ea003a66dc1db080933661ae838299af07341ee840499ab1a643c74cd381a227620d3c1a703521e6a1f8c75d0ae60fc2668c75d07de1ac43cc4ccf998a17c420d889084b7096c1c448438eba1cec1ec8353080a22144e68873143a2c6c1cd8b27078633243cd87990212043418082190a1a05741368843104933360688cb2999719b44514cc987be3282663c6ad0e6e1e5a662c6630b8e17aa1f8c3f10f352ffe2138bfe9987109c31985f699831ce44bf4cbf94521b9a65ec7650d0a1e3a65dca6306e932e61ef8b98974b06845d2819c8ffb22543fe4cb393b20f7c65947e58fca276265bc3df196b27640ef8cb394c61012652cca509e532c64558862995f0f9c1f487e6995b1d741ef8aec9957194c3674ca9815e04ba4a9c1df03a6254a653ca830dcd3296095859309d9328e3ae8aec99431d7464e453186ba0e02292c5250a6222a264fc75d07be100c5048c9c95db1ce45764c9d8e6e1ab43cc4c9b89121baa64cc6930f210f2603b83d310922094155815d0791325e2b78573147502b625881090159325607a80e3001d324e06883768c4313bc27987a50c4132463278077121a1ada310c72d0c412b961b18ae4991f122c51d4c8d89e212f422f4c8b8c9e322600388490555321e15189b4990b05745358116990710f43108c818e5a13b263fca1d0f3131f63c687910eca1d9c63dc69d08bd31e628687d698ef0a7c4e44c558e760e6a61bc7430d8e18825e2c53b03b60612595c1bf016a04c2580c4a70f76170256fc3170cca28ea558c4a70f761c1a550c80911c1296e36385d90cbd24ee0838c3687530d9415a824304e208bc39083aa8237038408e811b028e0ea4497c04b00fd24a6199840c924f0ad462a845e924b0db456f845e92470d2c4698377124326ac435491f8ee614820b7c77302de1604290491d8baa) (ReplayFast.packedGroup 6 0x296e3b58a5a99331f0c64c4c378bb230da324c163001d174632485d09d9b100c20583db03c21f9a675c4af096226b444e88a9087633aa765c0ef04aa0e12098ce0702613b2601784d89d8f0ae41ea4ec58e3e1c941e74ec388561362760c3d912453afe344878a8fe31fc44684ebd9b26135275dc9dd0f053ae603c804b0262053a75bc5470aa6117a75ac0150bd93ace3168d988af723842bd4e458dc63912732cae514fa39940074eb1894e16fc2db809718313abe4be84b712fd3ab604580890dd13a8620682c58666258a160ce9112d60eec4bd82c113060b144bb836514de1d3446a83ad1d2e04a400782591d550b161628a6e9a632d8469883aa858b25ac74882c113060eec4bd85970e9a27c4162827504e23a84755c74d0c823aa47268e99001e1cbc5bf4ea9867e391a750c74d04b233b600789f986d227e2631c64105350b161de86d70f26235416246cd928621e4593430f8d320bba162cb9d001e09641878a8f02560eac03f872f0d9a0b12187c33f18c50b1612c832d061e0a4401385fd0cae0b1434c87c9081d1b3612c86d30d9a0cb43298291004e17f2607c0f7001d2da61b283aa8b37094463142c1877625ec2cd8133181e261c39b86ad0c5a3a844768e9312c629bc4c387370bc21d3462082710f3e23ec49f87970e9e1d744bb836516d2350c61f82c1189e02d42ef8ced02e53a8647b8a1d0f3e1e5c3a7875d12ee2a3c1b28b69075635063a688fc981f27c4537c4fd12fd27c63a58a6e8b3715c42b98e4312fe35042cd8c4112c627c4537898693e31ab43168e93150623b4478849111ee24545d48ea113e1166e2b8897f1c8615b42f0826504f209c44c387370d5a18b472788f911ee23bc49689111d261b944b1859b0f06262c753800f181e1a2434e845f0bbe1d9c25e84f1074a1cca753c129097e13c26a0c57112fe390c2b9856f0ada1984337866d0cc6258c6a088a914de261c5d488fb188209d41388c0f127e003c39b81291c9a350c040897719a22022607c27506660944177806500fe3a640958c0e98830ccc5ce88d5001e01246204ea59cfe0a4c121800e94df09e431d8ea514dd35062b8856f1a812d863208b609d4b1cbc3908be09d4719042fb4ea18cde0c543734e9f88562d063208b409abb18d46ae4e9d8d0a1e2a4c2c67313093a6e47d893f19412a0e3378e9315062c2a74ccc4f00fd3a5e1b28c1a9d2b135426b8031015e003a749c23b0cde3952748c96b076e25c2747c00b0046368c018829b0bf60c142e9828095af2b5c650496782c6067a4a6ce1f1b7d251e4b3894712993a362618732938719bc11d89c31ca93a2e1b4812e9d1308ec1bd4e878e121dea4a2cd4512892efe25d89a3177d39ee5aa84351cf61754742c5611d07153c22f4d9989b2135c20c85231b3217a2740c8fd123134963358d251cb139fe1498025053139f6128829a91ab0d9c46a4e7b96aa03dc39684da9cf30cd44f94e77809210bc2244e7584f20eba720c2330fb12f063398b2c91fb02d472042c186ca0eb41d5827504e2398c199833f00fe23f40df8bc1058139ce39b86ad0cd618b437389111ce30eac47b82651c9d283e21e8c6d141e13b23cac7950b4d1ad639b83e70d6a1e62737c0491cdb096414d4cf387120e0c122825519e539a63168e6894fb0d8453e4e6581ea3992735c3ed194539a63358d289ccf1da47164e6584aa0e226eec66b1bba3962731cdf30819398621e844a9cbf24f44968778944b289426b4e5d92622aba72dc6c50f5539663358e549caf1cec1f988010ae61e6a265c779126223c42f784cb123539562e2862d0bd5251e4a389489c9719ac3a88e4a9ca71cdc6384e5188d628ea726c3691c99392e3bc896f8e6e39424b3ce4b12ce25ba725c3bb1c953936726807e9ca31ab449588f71c9f1714316860a92cf259c1db894c9c9b049c1d64e4b928e2592724cd191659391e027829a9c8b323c37086509c871d1c3a6898d0ae225fa720c1bf025d0a9645182a50fcd38fe2c1876d0f5938f649988b31256287431686ad161616743cb4e3b857608ba63fc7510e6e1ab45968d2912560fec63f4e398a661df271bc027086d02561498095052d38d63a88bd09c670eec2024b9d86d22e72718c2591c5f091c0074e2d86be0f42715c9ab125a0dd438a87809c531c4c3cb4e2787722d2a712c6850d2e117a711c6910d02117a313c7490c7610f431344c1898202c42904e218f7a103a70fc7530cce1dea70ec7170bd1386e45188070eb21f82680c5c71a01386620c84dc87630cfc196807f02420ec270bc11d14c138565dd8aae9c271d0c7064dc38a5e370a708c23b0cf20dd4707c7150ef5383636587aa9c171d345c64e098242053a703c15103760532702c279053205440a681bb1689380e17c82f50c15380613c874b075537fe11b823f09061f5406183769bfb08dc3ec4df383ee37ca6fdc6bb1bf317646364df78d7617643114df5866e2e1a6f9c1e700fd37c62508704989b1d1c208840f189a2ce26f7c5870f761ea26f6c6c10e861eaa6f5c6430e0937a602784489bcf27ac1724de590d62734496888510aa101256fc2331b6521561f083e310121fac42a8adf0a4e14dc6d588a9064a378e3a986690ef52b7e3f588550efa1e0c3a9875515be28ec33d83249bc3077c2054ddf8cd62cb26eec8f31659))) (q (q (ReplayFast.packedGroup 6 0x10c434d85fe9f871af422f44338ac210ca7e0c78d1e2a153422f4fbf892e16da7dec7b71f713eee5b983749f731d8c2aa878c9f6f10b426e4fb58ede0d943994bfd898a1c24387842b1f6a261c39e8eaf1336136429180bb17f93ed6384870f0c66174c5ad8b0f046219846904ce18f6a33827d9c735096e10ac4cd8fb309b2157c2a6898708be389439f85d5123a25c42fe836706d234227d9c6330ba62c3c71284b90a9a266a7d8c7ad0f56163c7d7c6c500fd3eb63848868989b313454b4ee183d231d20b2c58d097a05942904e618636378270cc6c10c45281e7438d99126e02ec503412d825a13b25e8c70917a137de2ab8d9c940724c450149c5938a0dd224dc04908523982021c0430852126c227443381ee10cc26e4c2d985a117a65bce190bdd2a1633b854485a31cec4b88737130e1ce44bf87351ab20b42519c0bb019228e44ac42d1930213fc519898b13023eb44bb82d112f61ce44bf873b12e21cdc4c382790f260dc439a897d1d5e32dc49b88671f5e02ec0648959150a258c7d882c1131218e46fb8ee09f631c3c1ba89ed04622d6c4c14a8584f22e741998ea5150a18e43e44faf86e227645f482c10462262431c89e6996f1ce4757897d12fe1cec4b88737130e09e45ce898b185e2cb4291899b13063ca4557863906823a944b142d18e121c3c1dd81df196e0f7c7c680cd017e22144438873135624b41e083c306ea30bc59682130c960b44284883a9f5b1cec4b88737130e09e439a8b689f5718e47944a338e7625c439b89870e7225fc39a8a331ab309e431d8d15087a2d4c31285d90bb6117c6ac800e946728cc7d4c4ff130128ce3ba873b0e6e1ce43c98735146625f27d3c4d50062135a65bc3bb196d3e9605d80c915e225627d1c9dd165932966fd8637087a2814608851508bd147626b84d500621094699800f08be176c28e87329467262c2628eaf12e225fc4c38ca50aaa28cc26a4bf997f20dd276ec5d90ee23b727d0c4bd1db13e7e63e85590a92117c7cec7651d7d29ae053815d14d604627cdc931165935662148497088928ce51980311a2a10f4212800f16a6117c1b385db1ab13e6601884469f1710bc0074ca5930e25fc4b88eaf12fa10f47c58a05194a147428a873309aa135c0188d329f2f1c3c65dccbb08153e564c3897f16f6260a7c9c42b09b93e464be89590ac6262a7c7c98b12c626243b486930f1d3e361ef84049f17176c396843d145e281465285151d293e2627f897c9f0f21046574f85846e36ca7c1c0d713b12e363a6836517193e060f08f7f863e102a7bec1f312513dee05f80cd13593de62e2862d0bd13dde0888d669ee73dcc3be4d298d5a34a27bacd250462344a7b9c3c308063dc62848dd09edf149c6e84f6d8422272207ac0f51ed701b40cf4f6985560f1a7b3c6711ecb150c3c14f638ce61dea7b0c2df079d35061d58d41151d3c2e785837c9ebf03ac66c45c98976003a10fc5c9043d3d7608e83ae9eb715743c84f59849e2f3a7abc3d919b5320664086289eab07844044f53849e27d277cc2511df13d46128802905dd3d3e12783889e230d4c7884f4d820e13da6e7c7451b9d3d2e4338b369e9302841cf4f47863228ea62ac3b506960f9462a4f458c7e095c4f34f4391220c4c18c8800909f213c16b4f419696274c5964f3f86ee02ec26e4f3d8636329a79dc34b1ad93ce61a583b516433a4c11d8b20994f19bc749862d194d3cde1a583b506e93c5e1da8f169e6b100c4e98aae9e133c2472a4f3394c626fa798c0eb07110e861d0870f07312dce43189b3138224c45b94f2f8e963cb613e83aa99e324f43cc4bf58e321c2c1cd4bef939a28746a38bf50f352bd6068894e8fa71f4c678492784e62fba15ac2b500162bd449383cd00de058462e8bf09e570bac1728661046217aa794c983131219ac4c54f278ed228da792c5570b713c8e3a88aec9e3f1a1c78f4f2186962a7a78fc69b08bd3c76212856109a93c6e21680f709b1383e70783769e3303240e9885e9e2f0d2c65d8b4a9e2b1e2c240878c9e2726344c087bb13113c461f68c549e1f26ac4968f0d96320dda785c0d309052bd60b38773159e2bd244fc89f0dd53c263568ca69e0f1574782cb9b0f193c0e38284790dfd3b5e31e8ed69e0308e42414e5d9366397277fc67f0d7a1c0a77ec16703393bee1a68e889df301b41774ef786be0e0a77ac67904763bc2779c67f0bf13bc63ab8be913ba1e02777c77302ce0f42776c6810f15308625f8c209dd7205c08c4ee98cee3b9e29b87829dcb149c51d483783be38ca0f1c83703c53b8e1ec87ad0ede25da5f7c36b0bb6090c5f74ee19d0a135a6a3c73b1a8d3b7e34a868308bd3b7615c86830d76197a76dc7710cae0f5a76cc167123d3b5e39685f69dab2e6c2a687889d631eec75848438772210a71ec7371c79359e1db8d6681830eec66940ad818202b2519c4b7146536ae18f8daa941f1d245074c418e9a31026b6c3bb1ad9381631c8e049da71d1c5f04ec1876a3b0274ac72d1d2918863a186209b3f002c6cf4ccd87763332652c74d1949249e1b589269beb1a546fa40ad86ae02b22cdc3350b3539de3208e769cdf19047374ed18e8e306a6f7c7451bdd2e5e3a68b96973f174c5cf4cc38ba6330a5ffc68d17fd05be25f816e973b1d345ce4dfb8c6e37ea767c68918f5) (ReplayFast.packedGroup 6 0x25c43d687af0e561dac7688e990d9e27a419f8c72988b1e8c00282d1131a1efc0998fcb0f7e1cd44bf874112e209e45fe8a8f0756162c7454bfd84f231143d647a3800a0b443d1898d0a3a161c2cb87090e1e2ff44c18dcf131637c44be8c93136624c47d689891e26190c25085b70a461e0433086790e0e39e619b89629be337c46e78bfd0f46261c39f8971000a0b444c6851d0b0e1cd425b84f11cf204ac3dd86c50c86128403f8eb10a8e16da6f8cdcf13162ff44c187a3000a0b444c6851d0b0e165c3878df112fa324c4d989311f5a3c4c3d74df19b9e2ff43d189870e7e25c400282d1131a14742c38735096e13c40958e790f762d143218df09cf3262c4c180050e161c3c4c48f290c5a3eb449b893110ce23c41bb85e90176032420c8bc312b12ff63d1800505a2263428e85870b2e1c3c6e7898b17fa25f40688c9310ca26cc4ed89311cf226247898fbe9f8f38fc22f4fbf8c7e1c3438484a10b6e148c2688781083219842ff8d3f051e1c1a73cc70f0f460b444c6897b1b9e262c5fe897d192626cc498888910ba21cc06889870e7e25c43848cf509ea3a1c3be89590cc219cc29589631f7e094c4bb876f1cf22c5a7dfc7090e1e34147438da91ba21f9420181dd07b628ea7a6c76b08bd373e3d1800505a2263428e876315f91e8e7df82d10f46263430080050e1e25ec4b8897d0e82324c4d989311b9e260c7a68f949b9f25c43a0897f05a226342cb843d1b9e3c4c3db8fad13153d36132870f192626cc498885d139a00143a0897f0e6a18d42e98fd50d8e1b0430f89891e9a262c5358e869e9b161c3db8fc71dc6117c1d084bd1e993f562e9863518d93f4e3b187b70f5128ce3608a329f7f131416887a3131a001439a89710e8225fc7578587184528ce31c8a329d6718a459786228f473f4c75987a312fa001439a8def9ab2316627d897e946731646f747a3931609e400282d10e1e1cd431d8a3306ee26cc4988fd50e4e1dac3b6862308be1e8c3d385531f7d3f5639a8fd91faa3eb44c14a338c7609e45194fd98b2e26247898dec946702ec0648a3312b21cb425c8bc30c461094363845e9d67001439a8d591fa625fc7598f6989f625f2759cfbd0009303e0728c0e9c431b1c2ec86289b731edc3c64c4d8f721d8c6264005800a281e7c4898090b315442b2845e8e7b27b433c8b2880eb1a142fe400580ea14740028fd3130e1cf442c8a06994b09943064a07940e28de1a08e20940f260c4c584b70e161c3c4c48f290c5a281a4ddc68d08bd21667e9800500ea1cf45fe898a8e7b261c39f89710a3a1c3c39a87b90ec628dc5ea8a970f5a25644b1858d01920ddc43189c10e7a260c74989891c461af44dd8ab48e7b1d8c7d9851d92fe1cf44c3432584f239fc6994075864a3f4c42c851d00ea25c409987351b7218e436084b7087a36346524db993163ca4743893710ce26fc05d80c912b212dc21e863b1fa2135c61b8e8290b31cd4099807510b1323e2c6845e94d7198433985f91103094c4b14859896e10f42158d8d09b101d639a80748a3b04cc39a851d1fc1126e3448962864b00147e981330e121c3c39a897f0e8225c413c8b6907562a3c4bb872b0e6234cc1b48fc91fb604bc4c1807d03861eb43dc898b1e521dec49b886713da27644b180c90666367c4ac41198a4e20ea03ac279096e345421e863b09da189461b858d0bb6003c24d845e800f1ed43c640059fa625ec4c08c8f1fb2261c39f8eb30dae29bc26f81df0e121c3c39a8bfd1306001405d80cd019202fc4ac807513660dd44f68237000e1f6442c894d126e24d444788e51bc2101417b8325011a046242dc58f09e1046625b8fd109ae148c2a785a708be15b43b586bd0f6501d625b8709126236e43be400583be0b44384870f06ee217443289b310e6207444489311bc210143bd877d17a2253470f82f708da19e429388151152212c42d8881064a01d404383f70282046453580051ed13ace7ec89871302323c7ee80bb131229bc25b87750e162ff44c18f291d653f763ba87090e1e0ddc4d989310ef62ff47944fd99fa626046478a6f0e1e1cd47ec86390d823f747f18fe586ee02ec652cc6d194a2b9a7f1c4b702661c2439a89b312621df421e8c6d0a4636345734fdd84f2189a6eacdd5126d3f667e98981191e29bc4c48f3f896e1c3c39a8bfd087a18ec2768983186e16347d6845f126e109460888671e7d323e4c58fd30ec63f644c3873d12fe25ec64789890f6a1cd47d883430e161c3c7d98643009e12944c18fa50e0e113c56083770cc210644b18863047627042f74c8f9fa6262c4c387631302131439e8eaf12fe1cfc4c581df05a21c2c3878fb313063e94316837710ca218c4d9883111ca2704444840b1f02101418b8c8f09aa10645e685e8991f262c26285231f22157c2a6818508be06b4322887d1012056c470857f8afe323c2d34fd993163f4c09987351fb23f747f0c4b7087a18ec7efc4ed1b1a30dc2c689bb09ad3f764c58fd30e6a14727edc6350ba62d5469987328a3b12dc21e863b1a2a13b461b858d137614727ecca6f13013f5e11d831b1f2d3f5631d85d316b62d547188d33142d3f4e168898c9fa312dc78e4fcf96ae36027e6c55315c53f2e21e8dce9f8f15647e34fc98f7a1b0454b4fc78d2e2ad251bc7b9146d3f162eb87328863)) (q (ReplayFast.packedGroup 6 0x27be3b18c3082cb25ec38582a512e21d044bf873f130e0ed4002894f18821c3c4f7897d1512258c18d8d6f12b21d8c21e8b7b0c6630dc1398bb910b22ae4217845f02ca003a544cc410ec61c2c53249ef854a25c462087630e823ecc4bf470b854a25c439f89870c76310438589810f6e262c3c98f131c720a944b8874112fe1cfc4c3897b076a00144a78735087a014479f8bb916a630dc53c882f8852117a39ec11f02991c2e38582a512e238e44c1897b076a1c24387898b105e1cf44b1482f854a25c439f89870b2e1f3c31c8c410d82262c3a0897f12f60ed4002894f0e121c3c19b882f09ea256431089ef0c4e048c544482f854a25c439f89870b2e1f3c31c8c410d82262c3a0897f12f60ed4002894f0e121c3c39a897d1d5e0b443be893710ce3f92385cc41054a25c439f89871c72260c4bd87b5131201844b1863b105d01861da870b0e1e08ec3378fd706360dd40e781e103b6218c4d988511382222416e85ef11820182417c82f18821ed44c48763054a25c439f89870e8225fc4bd83b50592394423589590f1e21643638df888d71c3438781db1ade035c29a831f062e0ddc43289b31062276c444818b09a21014235801b0ff5394639a869d0d12117c2c684bd184520be62087b513120a944b8873f130e1d044bf8e39130625ec1da8005129e1c24387873512fa3abc579895903b63f5c4b18e51105e25dc1ec8405110a221c43989ab07820ddc14e80bb14b626f426b482f8ec620bc772c9bd0f1d394634e868908be16346114e3998820a944b8873f130e00144a787411b5e25fa564c253159136be31a843d00a22dec310844b04e6047c7c54c75884e17ea551c14b02a2048c49748c187c20c5c201485b83e201fa414c7090e1e0dd441489b3111224c46ab877b1ede1df2417c2b914b520a6384870f06ea3e5c4d981cf03c2222449884030ef61df46d483e10ce23b92407c7091c710a966208005129e25ec63a8125151e00144a78c750e6a049413a85e70096053c0ff8981054a1cac1d6460d81d2037400745e7824a307403f873110b50a96002894f18ea0494028814f038e0534138826516c6261c39a8d4312ee020404c809703e225646d78231053618ac3208643130626246768237047608fc05d8005129e1c34078803112fa111c29a84391ca22764152866d0bce271c55184d0854b14d4386870b0e121cd4460841b138e20a4417883310e623dc459860d0d4e0a941fd83dd0f6628f42b6815b101d0a96384870f07860f040ab815b02aa1f6415248c18e1a1c2c2f488c109a13946386870b10ba219447b883113b618340c2818b09a21abc354815b02aa39426d7c005129e0494028814f03e2256404b80990102071c0a680bb04e20994385870f0e6a0dec42e886510c623dc41889c119da02ec02880f1005e00c4737897d0536111c4c185350c56190c21c8185131218340ad81550d5e33144004c75800a253c384870f0e6a147413c8fd91f92260463a898b1f96048408e8f2b009607fc2cd8fd512c62624339877b126e219c6d7837a98eb3f244c08005129e14747e581210e6a3cac0258279023a07fc03d837102a21edc31d8c751b4615742aa81029fb309e4547823104f2048408e8f2b0096166c04a89630c6a08ec4c14fd5968a26827e5c9e90a393f2639a8005129e1474745c279151e04744bf8e8b1f7f13e44be4e8b8c7609e4745406188d6006c0304f2b84f2307403f872f15f31b2c759459b8b360cd457c800e9d6309440074e8b91aa0eac00787311b4610b426c49ef83e227ba6f8c4df0a66373e4be8eaf05a134c62fe869b0d0e117c2a38b4884fb09f43124acd84e22b32693c91d16ad329601f8150809b01340f88150988b349c3bd4c419882263439d8970988300144c6894f0e6e1ce44c3897f16c709e40928a8e93d309e454747a38ab230b2168c5230a760b1e56884d6808724b4617400586e20b4400283bb1d2226344bd87a30a3a010c3df8afb0e563b4474c89e916c5010e4c08f89188a0b1c00283711d220b444c683bb12f61e8c28e898718821cd446a8ced085a010c3958ed11d320cfc20740438e6a235467680490f5a2a5c2c6858f0d4e30246528fb10d7a190c021845e994b262c4c1870b0e122624794862d1a463a1c6928489125608c422388f7052210e46524c41800a0dc474882d1131a0eec626897a8ffb16343d642c7800a26043d18987077625ec168898d0e161c243de87b91312262c62289831e5218b43bd892b126e24c447b883311e213fc2f484190f46147426f80051d5e25f41dd897b06e20b444c687b913161c2439a8e910f7a26244c38d250476258c1b982310c5a23546768011009231041328275058e163c03f808100ca00d407b895903aa29dc23580630ffa1082163c3330e161cd450284f1087204ac306807f0d4e019463487b30ed60b1c7954c458e6a0dc400283bb12f63a443d1851d11aa33b412c8d3104ea3aaa3d1c0050e6a0dc47488c4513e21e8a622c27917fb235469847a3800a0eec4bd82d1131a1cd41b88e9104f22a3c09983ab06d204bc0e18bfd0f72262c3958fc90e123ca43bd893710ce1cd41b880051d2209e4547813307560da409781bb11fa34cc387863b0092368c14b823100560dec0cb80c912b100163d1800505a21cd44c687bf188a14744c385870e7e) (ReplayFast.packedGroup 6 0x16766fc846995aa003a100cfd3024a01440a78a8f04ea09947eb8a990402071c5eb84391e5602ec6d7898712fa25642e28535075a33b4398802f09e220440de829b00fe020431586430c1e262447f88f911ee23ec356888f117a244449f87990f3a101c38987590b3a0c5c2688c9708d22c2a7e9c0511fa62c5479f80ed0ac6013426b873118393f5e7eb843f13063f760288641159a112c217800f1a663f6608e83ac9faf3f544c14201824a12dc53082009fab0144092814f075a2a3c3988d3304ea13c44088e6e962b04947958a9916293f4e08e80dd029934e61a68d38938b1c5438889c49f970ae47e4c5d50cbd39c63568e709f6710144428887143a26ac59283749d4b03b47524fad9e1e24f27cbc4a508992f5e0928bd69e7f3efc4bf4f2d86ba382a68dc1611a353cae0928e0b1da60532785c74d024a3b7e69983ac9da7011c6994ea58ac62e9c3c74e51885a00d271ccb611f19384e1218c5d052137e60908051168a0a6414d83a5004a129460e4df184ea0a426e7c4050806022418981e290b70114074885a80c303b40304af181da32b44bb806195e201845468ad303ca051c022800e80c3012c0304daf87be2e344bb485b828e079442d4ad395a62a3a6a8c7990d6a1acc64b4cf18b961acc41c8cf09a73359459b4d1b83ca065a684c78f0f1a1a2c3e64cfd8aa2066a67bc17b0785330643987e107860f1c2e383db19fa0aaa647c0a101b5317e2b882790e961e5c3538c4187561cbc7594c378396075c3f34c319e160dd25ddc78d0f1e1a4c3e64b9f81be2dee077800e96cb1da43c54b6194c62cda58ac0e9001d2c1666d8a0919592bc61b2811d160909fe58a874b04fe0eca407ccf71a351c3e53e83831a120e0213ec5db04f900960128033089113ae07c8af08723039c07d800e864b33044c642a582c602e213dc045052108060928d7b001d051613c8b611a6501860f88148800b001439a8061129e0c940a2851d130e1cdc39f898d12e204941d68a8f0e561eb46a8858f16ca01fa0a2c325000a253c0308735054a262c1c8898d0e1e07cc10081eb02ca25644c086cb1c26185c3d787270e521dbc3b6845f0b2225dc2b6853b038e1cd45e9893511ca169c244843d145e18a408f814504f613ac214800e8e1f0c9420880608e17129461446178ed630c2152c2a512e21d044bf8061000a253c40783250ec6384c0b28616854b0184002894f101e0c943b18e1302ca0a9230bc735082a1eb42c78c08854b105439a82a5024230221c8c73500c20014385894e864b018419289870e6a00144a7873f12e2147409283ad1a662a3c42381fd03d62b4a192c005129e018439a880f0722131419280510c760ec44b8874112fe10f43108bb914f2048c0198c0905350ec613c83b1053111ae27c897e8723018440787b913161ef4002894f12fa0c947948b7b072207f40f5807f0d9609dc31343918e6a0184002894f08d625c425b89830e121c3c3bd892b126e21cc4338c0b017603c407083771d12003c1c8896304e6249c58e83331d4a317c4bb8143078228b4278829d0c2e163c633807e96f700144a780610e6a25fc3a0897116f607f40f58f2a96f725fc3a0897112fa00144a780610e6a2dea5c7cbbb0ef52dee152811d1352294e07889ef808a0542192c9ef064928163b6858d0f6527be002894f1b5e203a192c32512fd26a66998f2d001d0c9640780610e8225c4002894f0e6a0a9409086351da63024192447b88f6159a4ccc43504be17f2407c73500c200144a7898d0e171cec4b8873912fe11ae09282a5875a2a3c699827f108e05960fe8a5280c31cd46208005129e0a944b8873f130e1d044bf870b00c226040b2898b0b0e25ec1da87090e1e11ac36386cb13f616fc637847708be152c69c895909ea25f2235cc41054a25c43a0897f0e160184120c9810b0e1eba0b2c5871fa61b1c36589fb136e31ba030cc41054a25c439f898702ca2624360897b00c2262c3858741076a00144a7870f08d6260c120880f126e219c4f6883d12c5203e384877d101e373a41ec6391351090639a8c41054a25c43a0897f0e161cfc4c386c1048225ec1da87090e1e19843bd893710ce27b4414cedf12c511ae39a8c41054a25c43a0897f0e161cfc4c386c1048225ec002894f0e1237c43be893710ce3cdc1188b9f07331a3433f845e84831db42c687a882cb25ec030898b054a25c41da88290e8225fc39f898718821c3c0b289831f5a08fc11b8937111e219c7c088c11aae0ddc40087d5018a3cfc4be416592f601844c582a512e20ed441482310e161d044bf873f130e00144a78c410e121c3c39a85d31be21df449b888f10ce3e044608d5706ee20041208165171d090600e85d304621b5c1da89631332265c119876f1dc61f543d5858d0c6a031436385fb16ae25f20b2c97b00c2262c1528971076a1c24002894f0e8225fc6f8877d126e223c4608d571f02200441e88290e1e219c1bb801d125627342f0870b18821cd41648f1f0b1a12f477184f1020e0904108839880c331043b1870b054a25c43a0897f0e7e261c39a806113121b043d4858d1c462ad421e8dfb0c6e304422f40618e160a944b8874112fe1cfc4c3897b076a310439a8165130601844b189ef140a25f4728846b156a2a2642c8958940b1d8c25b89bd09aa10f455c8c8f1409)))) (q (q (q (ReplayFast.packedGroup 6 0x78a030ce5d13d9016625c8d78808725ec152806100b2063c31389710086262a168c2571455010e1f280f312fe2efc79182d1008624f21f8cbbf09ad063e02c82a500c2063c4b584c5026625c41f283b5131625fc7f58f231286219c438859f1e6d063e4b582a5096e137c0308059026625c41f283b513161d447f5895901da1e444e683f117de351c4bb80510e4a1c7c08384d715b6063c1e847918ea20ed41a5885d125636ea02ccffd00b1189e25b8ff313260d8459f800e80b301644b545a3922e117a02cc2a51fea0f941da85a312fe15c431381db160a336c3f88885110e273450e882b1356351c576879d022604543ac875b06023ecc4df821101a61f543ec88011046228c0af853900b2061a313c775098a25647c880ed174e3cf22d1cff5076a0f94152813315e625640ed8cdb0fe2221c4d584df076a131479b89bf0422030c06987d51192140a2cfcc551a8e26fc0508b14899f20043f38dff186111ee11987d4854b25f4267806112f625c41f282a502f214d40ed84f912fe262c2d1875100a2167c71a8963125624dc1278a1d111e20cc1c48799080e02ec5cf86a70622062c56a862700a618ec6f342a592e20f9409984f9131625644bf853300a2167c4b18f3106960ed46428bf9185e0a94118847b126d167e02883e5185e24ac49b8a1d111e2f9c2cf8405080e26443c88ff3134511ee074847b111e2d3a798c95912d6093c7984c85876a262c3a885330efa25dc1f8892a854b0a945bd4c6b876a3d524e4c8a9002a26b2267c97d12f63ff4267479186220c6c52b829a8c4f189c14b89870c8632744c445a393223dac4ac44cf92d611ac7fa83e513223dac4ac84df0f22258c4e484cf0b463cca3c8c959069626441f281330f2220bc4c1897707e221744428f37137e400420184051aae08dc06287d503c2167c40082f51fc50fc63ae834b07ca27344398a1d1a8e0f0c1f8879b014e143464249c993220f94635885d110a26fc6ab80c5139131ae4c883e50266273450e8d471ff2260c11d8f3710ca26cc4ed8889080610146ab8c6b06320c4c2cf80c509621e6c268841b1af93fe64e68c5504ca26446a38107143a01441f281330bc219047ca8ff904ce3cdc4df8231047202ec06282950faa052440981e5022e2d142b989890d5a1e72635c4031aae0c641898c6b022d400606c8d4e9fff284c1c24ffd94fa2e7c6794ffb81d62b9471ec9a3071120be02882b51fae003c128806d16fa216471e816701d220bc01a479184a61e427b5c1db1ed51e4634c879110b21d942ea8a6515861f323c8cd8f0f2218fc3e649c9876a217444289bf1e6e100c06c823306320c4c4e44ff9876a0f9442e89b3139a22246a38c551aae100c132826906220c643f38295102a09641238117013e003a7fbc6ad194d3fd603089709fe7037c08f805102993fc61b687329fdf0ad43988729097212ec00783cf08660ae422f4bef87ca2fba7f6c5db06d6286279ec4d709723cf43c64feb83b614ec6ae4c81945e10f46404fe9885e17fa628c86b127a234c4688799020e09943538c509fcf12b425881169fcb0e0c1e7838101be03bc4cf425b81de096a7f1c75d1e22282c3cd4fd78ed23532763c36d02c63b1c22f4fd381d63bda7d5c06d16f913be21c84ee9ed725f44b58f5581ae3cce79984049e7b1e3c71187cc9d171c947454f2b8872183a76fca790066112a765c24d04c2003a738ca1d139a39c2745c3490e622fec1ce4e71887a224c640c1070e920e841ce82650e2a2c943cc856d0d4e320271ec0e91ed50a9606e82a49b5f035c4df4d7b839e3d526aec9d7185d0a961b6811f054934e61b682a499fb059c67e408b8116078a62fc35f14312dee15a800e88f701b40d08197006a146423d496d87ca0f7c4b642a5897e0a925b1c06d14252c5600e821101b52bc63ab8d3880c301844c64ae786ba0144234899280c30144030835d08d22b9c4c9c0f3070a3b2c4c94ae795ce1d345784ae780c211a45738af19e7e2602573c1251e562a645bd446981be110e08e814c84032d1409083ac80c326044bd820113161d44030874b04f22d8c547897f024213e462f897d127a24b45968c2f1c6a148c4ac80ed09ba2b9c7598469165e110c14c8b3902a111a66ae8fab0c4901864c58751130e2c5421f897f0ae201844ac81db1c6a14ec4958935143a239466385a700a226242448643089901864c584f912fa1d44030811d02420144524846909c23ca44c48e3d1659018627c897d1af62bc40308723127a25dc168892d15512c563a68125162a36bc4ac8e35125628745f3856d09e21cc41d64d7b81da05340228ede840325ec100874b16c63a2a58acf2b01ba2c52100c2010e461d3421f8e7112d6261c4bf8fbf00a235ec08e8121074e11a44c486ad167e003c7098f3d12c511a602884689af701445308d7b151a003a7c5c6ad1e7911a63218b45167a11a2738c2010e9a10fc4c1897f1f7e37e60288a488b3b190c5a2829889c3260c320844b159a3e2a100c96b1fae01447e982011e7e10fc4c3897f12b217140ed8df9023a048473889770eba0f7c1a68cad128624f44a0888f107222ac20384e106222ea44c486430b3939c61b28e970ed201fc7cb87cd131239c44768e931fc3258c5b286891f813e5e3218f969bf3014464bca99029a29845ebc0f1001d) (ReplayFast.packedGroup 6 0x63e1a683df031d3e1e2ad81a092ab3e1c135494b9ff225544a58d698f8235a252ccab9086d252e05583b912e23fe44c48def077625ac1dc89711b0e258c1ae8ba10636260c337862d1e12252c11883df14b10ebe1ae83af015e1c3a797c0230521255605583b912e20eec4b58e6901560ee44b883bb12d60d7470080ab13060ee44b883bb12d60d7479789551fcb093c1c249559e5e3fe44aa89890942190c4c58fe512c5403e3218b451c8e09d41494e478c862d14723807ea01b35344d14fe58156261c557893111e219e42e283b912e20eec4b5835d070a08c412282550bde3f94805c74d18b13f9620c83ab19da0a1421f84489f3302144d34f2f815625544c48643077225c47fc84fb201225fc758c74d11aa33b24aac0ab12aa0ee44b883bb12d639a61ae8ba092ab02ac4c583b912e23fe44c189551bdf261c3a58dee9ad70e146b582909c7709e431c874b1b4634cc1d54e1d80a225740a68125087d08061008a809ad308342ac854908be388c6b44d6b808a284a65fc32f13460a4a641c1f501d6054263fc7491905310670e84d0815702ac4a78ffd132225c2615c43f12b925463e0895092db190c028829705360c145a289fb128b048c0a7479f89460d1a2dac31b1ad502ae4a78ff90f261314055874b04f218ec0288d59151e2adc14c811d024238c45a2827b154e1b44497807f08b6368c2518c2a84f709e43a58c40815725b44a780ab1ff225ac4c3805118fe262c65f871f0e9a25fc21f84ad12ba26242da827b0eba25dc7c5896307522c444a2427b80a225744c48c9d127a2504455827a8b6b01444c184e10c820474226814f0b6a16c43c6427b91de01444ae89890d5a25ac2e2862d1d261e7c41c8963069a09ea65fc0511ff2261c4b58ac3024a0474090897f087e1384256895d131232fc3ae89771d2e25141388e131f16258a65fc62d0d5a171464e893d128220e445583490f3e0eaa63fc051158630e60288987024a047421f84e112ba25544c44ac3951e053c13a89fa94ab0d744b9ce01130d24be4fd814b02a20484497496d9ffa253a124c249173e0e0a4aec64314a9255e1ae898900a2190c2508469089a268c21f829b04031d3410049558c5a19ac63f49518d162e04561494b863619bc65f8f090eba08c452c459d8a561df2055c3e512e20f7c055897707f60d944a78b8d12960eac547874b023a048421f896b130e0144270827b12c63fdc2ce898884f72a3c08e897707523ac413d494b87be25dc5c68ff904e209e413a843f1289252608e800e928b27ec0288e0902a2053c03f80af09463e6400744b18d5a39a21fec97706ca0eac54787210e960474090827b07fa0114025800f1c7601fa1fec291052e2d14315898712c625744c4427b951e048408e89770752317413d800e859f05a403f41599c1201fa06fc45d0ee230e2055c3e50156037c4b6894912e60d7c3b48fe481bf02ac1ef835d0a62251406f414393162e7c3b48223079d037e4a589511dee1da4733802f079e02c44cf40ab81560f944b840ab929e25144a782cf071202ac075835d01de037c0078271151a04840a18291052e2d14315895481570d744a782cf07fa0e143a885410efa24dc419835d07d20f9c05d8b9f031606141078f2f00ba017c02b8987195e20243ec84b102b202ac45485cb1235255600789571e5e19cc63f8954a013008c0188d3e8a1f143c258815e92bb19cc63f42cf87ca0b3c4ca896d1a8a25724cac35d132925164b089a2859f0f7c4a2894a826f100c20282cf10d604dc58d42cf8ea221d44968b27059e1dea803c1dd10010f26327850d07912c0e1268b02a00b3d4407f80b11ccd296652c8976a00732544ac4ff592c63fd44ac4ff98f260fe42628a069cbf1d4438287070d4e198472f87988c3f187c3804ac58ea222144438a1d125a1e643bc86a715893fd615a8c949fc715e445c88449ed715947b54aa1954215e27d9c35d070a09541228cec9f430d7477b80b10e1d361e1ae8d869f3b31f47ce88589edb15447d04f6b8d2e1e3a7aac7690f193d1e6f18f469e87120c25a87e09e7b24b46f18cde9e471d444428887143a24b47878799165a14ac29e86b30cfa08fc66f4f018a8235724f9cb17067a27ca77ec4b10fc135466a88b2499bf26ac78783770a56337a72ec75101a20eec5b5885f136607744988c2f19ea36a46e54dff877603041ef89b31112265a6f3cc931e022daa6e7c68905720b9a6ddc5511df9362617a89a69af31c541bd4cf18baa17e2642c56517df1a743c74bb78e9609e450a4a078086281c4a74ba78eb615bc3cd4b4f9046057a58ac1870186057a582cd571e8636f2579c9ed0cf23aea523c01d11a602845234aed88c2125256dc0f114992a5654a8f368087010c4c64a47876a100c20288d101120bd47b64a2b8cf2365a20ec41d01aa13424c9cd2f166918161da8751069613d41f28cf10c0a2174442892b1e6e26fc4c98b2d185e0074062852b0a7a20ec5db82110e3a21c462a460586960f944e68a1d0fc2181462a4a0b87ca273450e8a4718a9264e1f284051b9e06940d38a0b1a8d23261da8403080a230404487918396133a313c6ad11ee28746c4459f848609cc14a418f8eba332464f8943063e0c5c447886710f210141bb8d05031d010e0218980854b0d8c06f838480eb175403a418f81ae)) (q (ReplayFast.packedGroup 6 0x1c346754c518e923142277c73709dd39c639d8e709177001445d4f098c5a3c22505c005141509fe1b2827e9f2f1d347ea45e78e8e179a3f8c0050fe136de1dd8db699db1d3467649a98e9626a27bfc74b1fb53dde3a38fb09ab31d2c6ac4e8f84b23a3a541c62d1505248e002892294671d145194f618e823dda760c0051d81359e0028d6696b3174c5ac4b1386ca2c4a753c04f1f2d001e3b180069c431d1c7da4d47876a351a469c00511a5234600288d09b971d347534a058e8a28126a1c7471a85185e3a1861698e31d0c710427d8e9609f25f2c2b5162e18345f24ac98ba62b22462c2a90286253c4a588c51ff130c60258290918b1da43c98ffd12d6035c3e5896316222edc4c386d3118a260c66a86990ab215247e5845e976f0d9470047cb932e0c6c4428887143a26ac1be837704761c545118983193a1f2a5b3c74b130d1e7e062862786a20dda271c01b00c50ea6095807e82870f941ef82a91ff2253c4bb89710ed20d940a1896b1c02261c27189590aba0f440b383a912c63e2c4c184e79c4a1e3a1d4c3651f0e0ea430644e387be25dc1f2897106ca38044c386ad171a10fc4bf82a9028625ac4a58ff907f205e406b8627110a221c47b8a1d13560df41bb82310e2a331c271862b00a2139c14b844d053609d43cf462787be25dc1f28971028625ac4a586271ff129ae18f890983ae102a313c17906ca38044c38b8d087e0144273896306363e2c20584e1038e04740a744e780a20d943b48b1107a227ec4978e09016205cc03f8b670a3e24221e4c867106630c41bb81830032120a0a1c3650eea33640a18380855300044c541a99a5e0e720a2c79d0c4e1c543ad839d09ce15e2000c9890792252c0a280d100023dfc4b84001929600041e481450552261c13c81a9165a19ac6e541a992960aa43a8892b126e28744478be70f3210140d486b118e105164a5800107921d447fc8597028a25c41a584f50b962cb46178f29176e29ac4c34bb792963fe42cb86050992405a0a2c94f129600045ba896307923fe42cb8843165a3ca45db8977031e261c13c874b028a0eaa5dbc3a92039210e3a8892b126e172c50e8791193a1e644c187cb930e1a9c5db400187d20f9c1f283c90f260fe43e5894b1ff2165c4b88843129e00044c3827918e22cb47948a6b8c6a174c5354c71926e223c4338c9316d631c411f8dcb89f63e52638c34f18e1210e1ef897707ca25c41b2894b1ff22e34700897f087e261c4aa89831086258c1d482531b964074811862b00a23f7414d871f1ec22a9280ec3650ea227f461789590a4607d461f8eef203a117a811c6ad0ea224ac49b88f7143a219c2718cc69b970d9405d80d712b230fc7778f8708be1c7c2ad8be51839138e1bb871909c61822421c6ad0ea20c6c5e08673125624dc4998a1d111e22cc663840b0dd215b40e384890b7d11a60ee831f08110f264a584692046404c5ba896b12c6093c81389770a6225c41a98843039a07746e589cd10e60f247888219164d372e442892b1b950f261a98751139a21cc50e8b1b07862c9c5f3879919a204241e450279296408c5ba896b08d24096809901e9f0f0ad477783cf1a9a0ac415c800f03d2117c0368f86a0470f941ef896b12ee25c41af8e01130e25545d08982a03f258c7fa8f4e9abb35144b1446992963fe42cb84691aba407a810c92b126e287444787990dbe100a5bac31b16ea2f0280fc94f0b963cc45e089629abb1d444a5854113fa3574495893703ae072c4e68a1d111e32743cc84030d620c6c4c3896b129e258c3f38815108229544b8901f12ee2c6c78883531fce09b410d891aa03f093c4938b9f0711320e0288c8288d30f944b5894f12e23cb452a860112aa014421f846909c14076037860d0341406e0d0901980da003a80bc3e50ea2327449c89be9db3152c76c50158caa177a803caaf047624dc4338bae85531d441548c9d1272334a7bfc9bf136622244988dca855303443a886ad193a250c49e888f125a3c3c20182a908091f4e2f486e70dca106c18f87d289df273431384ef07393bae0e690069cbb0d2c6494c71890636cc6248f7e918b035c3c888c51286327438a87130eb21d6c1bb89b31112100c202831f062e072c51d841b0a7e13423c8c88f10ce100c202831f062e1e424aac6ad0cd61d445968ddd096224ac18f831711ee2874638879904220f944aa426b908209aa6d6c1dd134d00fe01f809c99eb19845964ce98352078a624c1cd19d12a861e0877f843209b22e5c751125624dc50e888f0f322f9c20184050d6206a418f81e288a3058c80a819a855333d42958317039a0aa2000c75107ce0fa4000831f195e2024470801f1ba22cb44958a1d09f615e466342a99ba20c7c4008a5d063636ac448892b126e172c328886705520d3c649401f81a214ac00f8c4880030fa41f380d10d5a1d4400084510a7a19c4787877f09f624f42478aa1198d00061f483e71cba03446d681dd0816221c444892d19be3c3c40d8da90002005429587dd09f63bac0a04dad87d20f9c72e86ad0ea232bc40488b1003e36b43328da9126622cc24986e8803f0344295877d126e24c443387ed19262c3400f84829b971d4467a83e516962304202877d1b520c7c0e68dcaa02b152c2ad8ec79d8e1dc422f4cdf925a36a466f501383a63c02808c9d313f9) (ReplayFast.packedGroup 6 0x25ac1ae8ff900aa38044ab414382fe0f944b883df12ee1e4c0a1417f92d60f7c4bb83e512e20d7c70083e512e2253c02a89571ff1050e1b2894f1c160c9202ac055000a0aa40bf814312ee0304666875d1bfe0d3442e81d3039a21cc50e8b27078633443cc879b0a1a3bac355882080ab01544b542a982fe0f7c4bb417f80aa05fc27b84690792015415481431ff225ac4ac80d10a7e258c4cb88870f9626ac4df89708a7f15743b482b51a9a003c036853f066a0c9c03f81e902c2067229fc25100da373c17282ef05621a740f48dbb08bd13de02a817f07ca0f24154876900aa050c7fc896b12b225c40688365079e2f8414e89830a7e13dc4b1823b0cde213c5d744f786ca3bbc3b48d4d162e0ad47c38c3f066a13da29fc3651dde1da46a683110636258c15a8f87187e13de0078c7b1ea10f260a180cb00aa1e4c26283f908d225ac0028a07079222144438a1d13560ddc4df871512e213dc64e8dee89ef01544b58143019611a41e4888713560ddc1a787190e2a0d243cf8b6b1056223c0e982a90ed20ef42478963079e0f4414e81530306061400c85230a7e14b44d68cd51152260c35586631069123e1f4879f0196074c6f38823195e015c0c1818b0a5a057a1e4c4690286074c202805502fe050c0e98469081611a418f8caf0286032c02a896b03a60aa43b483e512e20d9418d896307a2054c1e488ff11363fe43b48c3f06ca13ec21d897f1ab2261c5d489830f463352234c055028610261dd896a875f1d2c73a416f8cba08b42ef4055827201543008ae509be0ebc4b8873b1ff2165c1f28143077205bc4bb83530eba2e6444289cd10e6287466783c319a21e6c0ad8fe30e3905be0a181d302f2015457283af12e21cec7fc83e507720aa409984c502de102444289cd143a18ec7388c810ada1cb4671879c82df0c4418d8963049e3e7c5e78c41049e373c5e789270ed21d243c7869d08be05bc2c084bd0a42003c62f8a11004613dc30d86150529015602a81399cca256202ac3af130e25c41f28143077201544bb8cc914122e6202ac1430196074c0bc83af130e1ab457284df12e21cec1f283b9055204cc2628055128624f44a0888f0fde21c447788ab08d210246c183110636258c1278bcf02720434404889d08762ea44c18699200904e61ce814107421c641aa8357006e099414a8a5f0c56260c304843b11321f5400b8eb480ab050c0e981790d5a2b9426f83af12e21cec7fc859707ca0ee41548133193a1e7438a87110eb21d6c3e9839d07360434084813904ce09a42bc88d911ae236c3ec889107a60154247831f08d21ffc44647d38ed2165c262886b10de273447788b3110a1024188831b12c6093c7cf8bcf0fa631063c390048fa71e3c66a8661130618b43e94ae598b2050a273c73b139a287469a8a9e875f139c0a182a906ba2b944ac81d31882361c4b1831b12963184204897f110a1d3450e8c7904f20ebc7d94c7986ba261c356879d0ada372c3874ae595ca1c3a630c4fb028531061ef89771f42399a5f0c7690aba1b7e7778f6b197a117a154c6d7055200144b586d705521cec4b886d70552139e39b873506ba2f844c3418f825234e20a1c14302fe050c39d8971129e050c3c98f2d064905fe002896a82871b5c0a186df09ce05fc442888710e628744d5894f12b23fec0c7896a82ff139c36f817f1ff2165c36b814312962a825f2ca1d139a100c202831f179b069c0f14aa192e225dc3708f8d08062304044847289cf1b7c0bf86d702860aa47fc894b12e2253c4ac81f50aba1b845508963132e221c4d5834b0ed23cdc1bb823b0176260c67e84e6834f06940d38ac98e2a0e72550cfd7056a2956306901a925f27344398a1d186e2104664871d86a61d745508f108dbf1b7c44389ab02fe252c4b88daf0dc119d650e89cd035e06ac592839c88a7114c33a805f055a0b6236fc6d70286252c3708997080610140e58317063e035c0bf8ff90b2e1b5c0a182a9129625c44b1834b1a9226fc61b8801101221744318867102a210447089cd143a27047f38c550e3a1b7c3ce87990eb613942bc471d943a05144c3826d0c6a084410d8983198a1d6c38e480d895e2032462c41b0cda31020a2c9cd0d5a051464e46e1929e1b6e7fe896a82ff1b5c0a1894f02fe1b6c3708885110e21cc50e89ab118a063e4a5879f12ee1d741a689d9166e1e6c1e083c301b2084c0c748c592b23d7c4b546358c6a2b22370c94b0dae050c37086db02fe3fe42cb8403063e0c5c239c40508e625da370c17f129e1b5c0a1894b08060c6c79889628db7253c0bf86d702860aa47fc894b0ed225647af81f50aba25ac5f289630f960c6c4cb80bb110e222c67e89ab11de22cc37089870d5a3a4c36d8a23130618ac1ba8e250462363a370c74b1d2e24ba36dc6ad179a1b9a239c1e319d21d741a6879b18c234120c7c1af18f105fe36b894b118a05fc4428887143a26ac4bb8cc914aa3e0c4b5417f8dae23144a5814308060c6c20281cb01123fe42cb897712c61d746c3896b069a035c0c78377130e2174432874b04f221cc50e83c30f3205fc0ad817d0d4e1b6c3708da5142a11cc20d898299d31014201808919d11c36256870c98a31cec6284af1800a2bc21d8c74b07611fc61da87f09e330eec78c4ceb8e8e30725dcc63b1771291e1b98a468e1b))) (q (q (ReplayFast.packedGroup 6 0x1e4c1fc894f008615542cb8f3710ba218c4d989cd143a270444488d1169623042028be5063e072c61b8809108223843c781450cc209b410d85ea834f253c05580d512d600143c983f9008600cc2aa89ff0236014400781a704f626240eb89830c822b3213dc643168a2b520ebc94f00a202ac06a896b000a1e4c1fc80430aaa27fc08d800f04e2069c70989631f1626a44c341a783da382208dc0f11f6d022621a8306806703544b580050f260fe44a780430b2e262c3a8803312e20f944c8834b1e6e2fe442e89b31356273450e8889126202244688799080a2cb40eb81cb1b86150c18086468067262c06a896b015600143c983f9129e010c2cb8051023600cc21586411a7e26240d3884316ea2cb44b186611865069e4a780ab1bf20f7c7cb8977176e10fa019c94f00a2262c06a896b000a1e4c1fc8043130613dc0d384a10c86257430d844f00663c2c21f8e3b1c09069e4c580d512d600143c983f9129e010c2cb83fc8237253c4c5875101aa25ac002879307f2010c05584c9034e10ac320811b12ee0d3413d8b2d0efa19842918a508993262c4c184f7129e014406a896b000a1e4c1fc8043099225dc1a6827b165a2abc79489630942190c4ae83370c362b5422789a1006633b421f427b929e01444c5875101aa25ac002879307f2010c4958937143a219c3cc837b0d4e02ec0a6812504f630e2264c94f01aa25ac002879307f2132402144f7929e03544b580050f260fe402183df12ee13261b2853f1c0226241e4898682370ef408d43fd93123ca44218b2c860f03c426e41a7929e0f944b883df12ee03544b5898b000a1e4c1fc80430156046e0d3811b034e0ff454782591291069e138824707f9046e13a89fb0236294c007417f8066003a055c0d512d600143c983f9129e010c4be8055131205fc0d3898b015608c44a840ab834e262c0bf897d00aa262406a896b000a1e4c1fc894f00861f043458b81015613dc42e8865143a276c31e84a10bee1c1c37e8419060e1a9c4fd8a4f0b7e148c2ae856d12b2035c71484d0834f05fc2f0897d00aa262406a896b000a02ac3c983f9129e010c2cb87510c7a069c11885770c3625c41a584f5011226ac49689bf0f3e2cb43be84c901b220e430282170ba10226002888710d624f45a5840511a2022417a8bcc8c3701444ae8ab712da10fa2bbc97d00aa262406a896b000a1e4c1fc894f00860f7c1f2897712e20d9429f41a7929e03544b580050f260fe4021897d00aa26240bf82010c7a165c0d3897100a22b34007811d158514fe0288b8d1c0230aa100c63d008e10bc69f41a78ea2001405583e506963cdc27a885d1366273450e888911a21e6c3cc830119d105fe4be8055131203544b580050f260fe44a780430402261c31c817f0f82128429f86fd0e0a388c5a2854903da293a0bfc97d00aa262410089870c72260c06a896b000a02ac3c983f9129e010c4c5861512e215dc118823b12c60cdc0bf866100a212844ae861f052905fe1a583e50ea200140558b2d1e82365c49589310112273450e88d11a8e069c17a817e8c2b261c71d80511c0915de3a88055000a0f941a58f3717f221744d9852b0a7a273450e8889126223443cc8b4b1c3e0bd4450453f8f821aec36189fb136e1702100c98312fa01544c480d512d600143c983f9129e010c30085c50a7e262c3e0820112e2014432184a11a7e2b0420c896304763cdc42e8863139a27046a385ef020e198437e8d7308b61afc21b89fb20120522100c97d00aa262406a896b000a1e4c1fc894f008614fc4c587c10c02014432184a11c3a25745609009087e34cc100453f930625f402a898901aa25ac00280ab0f260fe44a780430ea214fc4b883e500a2190c4ae8d3f087210642bb8a0b10ba24ac79b85e5165915de2e28005152a08c411d8963066e0a541328d3d11a114fe300897d00aa262406a896b000a1e4c1fc894f008601444ae843f024a2b0a27bc7c1166e0df44bb80bb01ae25640fa8f5b19fa388a236c0bb00b111a64cb841d94c63cda1f8c0f119490b463b883d681ab0dc406a879307f210744a7897d12e203cc39d804305a2262c2aa83f085a3253c1b880d512fa10744b8873b07ca03cc168879307f2010c0798bbf09ae148c3a8898300a205443be81c713f616cc2d8892b126e28744478799080e1a9c18884691312397c381862b0c72261c33085c51b3111a63a889551aa6261c4b18277049e35aa20ec37101aa253c573897c87931cdc4aa42a988da346206ac79301aa1cec4b5894f064a3cb44b8417f87a601dc40b88451fce09b410d88a681ab03544c58ff900aa050e6b4898881ab03544bb817f12e2253c4b58ff902860aa41e483530ea2252c02a8f0113fa072c0eb892b126e27344398a1d111e3c44593879916960bd464842a982fe25c44a7896b1ff2050c15483c99906256206ac17f12e225ac0a183bd129e107430083c90ea23fe42cb894b00aa3c042a089fd0396075c49589371262287444788330fda1e643cd8b4b05f20f4c03b880111b6209448686b708aa19342bc84ad12360d5c697815f01aa134400d8188883b253c4c382a907933f4c4ac42a98ea2253c02a89891ff2252c780854113fa072c0eb892b1262273450e87ed0f321e6c35a86b3055225fc7f989a312d90aa640084ad132610742bb417f929e) (ReplayFast.packedGroup 6 0x10a64b1803307761d447198403038e07340ee861b0e96148c7d6435b806601544c480d1200e258c19b86430ea21e4c1ef83e907ce25dc1ad895904aa30fc037869505d61c0415886d486b703441dd81d313fa150449b888f10ce20cc205891d099d0bce27d803284fb33340d789d9069a07340ee840310ba269c43982f3164d09561ef861f12ed033e4be8055131212844c1898b0066259c26f825504fa25c41dc901312b2033c4b18649049e25dc6fa835b130e1d2421e8dfb16a6117a1adc35300aa26244b183370c8600cc1dc90130e761d442e28429110a221c56289cd10e624b41ad852b0a7a333c724442986a600cc1dc87511696101466b81dd0e96269c4a182f310f20f02067c73b00660ee402a875114562abc79a8313039a0774775892b126e24c44048a1d111e1fb4487879907a6115429584af0d6e171448d83551a5e033c214427d84aa25f402a8989094200cc13e89870e6e252c80981388853107c586425592fa01544c483df07ca25dc4b8835f1d62313c12a900e84fb10f468a863704fa1114226800f085238da4b3cc590065255e1f28ddb172615b4442888709e22734496810716320e72464c3e707d2077c464495586960f943a8866b10d2365c4958937204207344e6888f10ce3eec52389be92a313f401949499356250606489be927f37844bc82d692771354497c42508bd2476042818a92031cb42ed821a91b71ab42da48d982be060a46bc7cb12ed2326064853b1c6a3c3c49b888710ce20cc20584cf010a29da455ce350192311a450c4a11d4e2afa437c34d0ea200143358869125640844398a1d1f762c9c3cc823719c9213e3a88869126e219c44783bb03a60ff42058d8307d20c7c267465d896e0d943a68a190ed20f3c116865d137a352c74a83b2908b00cc1dc882112e215dc4be47cb87be1f2a421cc9d130d20d61ef823b16c2265a228cc0f08a120be1ae8a1a90430ee450d835d12e11f4e07c875b0336058c4d147cb9bb232b22bcc23106f9097618d823b1e3100064c58033202600044ac863f1a3a278c64a872f04b90f4e3a889d5080a100c0e681dd06260f4c40488db0d9a15e456c47a381f227d467f8a128eb70d7c4fa474b993a1ad44d3471d8a4e1b32264c23904661322228c2b50342114480c46cd8cf619a445446bf8ee2247220ec73b07ca0ee40ef8751069638cc20e8d971bb635b4442823f0cee199c05f89008c0b187c219c2b50ac201bc21986048a1b0f7c3a8886b139a21b443a892d110a24fc1e18e1f165a30bc65c8be70a1a2a12326c9a705f20bcc36687988aef01544c480330f260eec4a5896b0e6e0c941ae8987075e09e431c8577025232fa324c97107ca00cc1dc9025131511ce1dd8aaf04763cd449b831308e6223c0e68e328c8f26cc3358f9a8c37186c30fc365187e3bbc22f461b856a01bc6fa819d04a219221fec3fd0601181600780e512cd17461f383e907762abc11d893708e6223c433840b0b9736dc6244577875e09e431c81290752268c04a42a98d1a17da0d7c1af0776074c0648cb2835f0d341ef83bb000a1d44442888710e628744d5892d07862f9c4ec8b2d155206bc28680bf055110761f283bb083a2e4a29fc3bb03a6032479944f787be09ec4bb44c987760fa41f38db288e72abc18c89370fce219c6db43c9846e08fc11d83c8886b1a5438343fd846e08fc11d83bb03a603242028887079326ac4968377165a387c6e18351107503561dd800501a909ee7f7827a86030eec0e980c9158e101213dc2b50401086e7d38a248403155c51c8fa701ca003a06ac5711bb502ae3a8800510ba26ac50e8d0b18a1022633c8e14806702244c480330462253c06a896b000a1e4c1fc80430156086c215863d04022a1a10dc0d512d602244c480330462253c4c1823b12c601443218abc83af1754779411b81c22f5a044c0330462253c06a896b000a1e4c1fc8043015602242aa89ff0236003c02881a7130608ec0eb896312e20f944c8821b12ee09ec4c3863b0b3e2a6c18889fb1696221444389cd13562c6c49d89be84f703544b58793129e02ac0448033000a0fe40218231034e260c0eb823b12c625c41f28991043625dc2cb8cc9193e250c18f8317111e1e44239421b800a0fe40218555023627fc0078927105e05144c389590cc23b3c2e2862d0f2212e447a8ebc81131b5c0198231129e03544b580050f260fe402180ab0b2e262c02881a713063ca41e48b2d130e022431d8ab712e1069e2158641153a2b6c69541458ed21e3a044c93710ce223c00283e5132223242e54033929e03544b580050f260fe402180ab006615544ff811b00a2003c04489890f82293c0f6827a811303544b581a712e226441f280050f260fe44a780430b2e086c06a896b034e25c41f289910112260c2348963129e02ac002879307f2010c019855513fe046c0078145124e18b44c3408981aa25ac0d38971069626441f2894f015600143c983f9008600cc2aa89ff0112003c123895113120c044b186350d320c1c4c38ea512ee33244ac875d1286223c4338879080a33dc1be43078ed23352180c03301aa25ac002879307f2253c02180ab0aaa27fc044800f048e25444c481a712e20c6c78b421b92ee2cdc71c885d136628744448cd1125e2a820a2c0330ed203544b581a712e226441f280ab000a)) (q (ReplayFast.packedGroup 6 0x3e44019879307f2211413f89770f960bce275897e84ff03e479381450f9a0164711424d80021dd402a84c502da3e444ac8033026e06bc4b5800507761e3c126896309ee1814642868912ee117c3ae834d00b202ec4ec885d10e628741e1879b02a615b4441424d8002015409b8775098a05b47c8898312b206bc4b5878f0cc235a44c48033077604cc3c9831b04763e2c41a898716ce25dc589824d038e0bcc25d84b9096e04bc2ca827f09463c92179cfed04010936205885f110e02ec4d588ef17860dd420c87190bdd05b64c1805500021dd401981d302da06bc4b58409019232cc4bb824d0dae0bcc4b18f8f187e26f2179c16d035e25ac4c0803303a603242048cb312ee015400082c90cba29ba126c0010ed20154019879307f226243e6825d1fc1035606a8bba82db00040a1800100aa04dc2aa803303a605e44c18133035e25ac1dd80c904ba32cc4b1897706ca05145888f9f0d121a7422f84b900b205b47d380fd00fe130405884a30b5a0f5417182df184d06be4178054826f155406ac729068a2b82067c11112fd01564be80331f5225f402a89891ad20006019898b000213140678981026e10ac06a897107720f9439d84fd172625fc75788871b3a24b429189570f061c843308ea281ab262c09b8033019e26040ef8001049a25ac20482f301aa38cc7f581af12b20be44bb42f3800204dc01980cf13020f7c4bb82f312b213f417cc365098a25fc757874d1b3a3f4435f8e8285e70f7c4bb8365049a25ac01980cf0812000409b842b1316260426288ab09fa08c44bf8eaf0c821d346ce85ff0d7e1204616425f8bae303a126c00104fa04de01980cf1302077c00084c51316260c09b896b08121074126897112c60bcc7198feb035e097a179c033131604dc4b5824d12c6000426280cf130210744b8840907be232412fc9770c0a256209bc98b0066033c4c081df0002131409b897107720f945158feb09fa258c4ac8eaf1e36284c7a940cf819e0f244b540cf8002033c1ad842b00660c9417989631a62097c1258231001e0c0425d820112b10bce192803307760004067835b0856262c262875116ea0bcc4c4892b126e18f450e888f10ce17ec12a8e33080608c417c85ca864b0004067835b08560c944b182531a610f26067827d00010d6e39685d51d6e266a192c001019e10ac1798937111e219c320832512b2155c5e1899b181e1cb4545432580660eec0e980c908162ebc18c84c885e70004067842b131630bc5e08b2d0a4626243308ed7133509f6215864104ae17ec69585d70721033e2cb8001098a262c0198983019e25ac00283bb049a258c13e897107ca0d2c29f895512b209ec4bb81af0a1a38cc2018cd718aa07746c4427d8066260c4c580cf12d609344b183bb000a00043a8827d07fa25643028977035e0d34719840319ae07743268033077606bc2018e33049a0c5c7758a5d10dd09f601989831316033c4b5824d12c60eec00083df07d20f9c4bb860512b2074c064827d08163c641e4888684fb00cc126896312b2213c4c483370c86128406481d312ee0d941dd80050ea204cc3c983f9134e0204042827d126e250c6178b2d0a46198438086a70f2e15b42dc8205037606e403e83af0daa0b4615c82d084fb219c419837d06ee062c0c1823f06a214bc2418b4e849b174423940cf9316260c00084c50ea200cc067824d12c604dc4b883e5049e37244ac81d31b2e10143308f29110a12843218337143a1c0435382558f261e643ce87350e6e1ce4192856d130e3abc611424d819e262c0008033155e24ac50e813712e20f9439d8a2b16ea2f9c0e381d3131215b44ac84a11e4904de4178000819f00044108032815709c400740019316033c4be8055131218f42f087510066095413e897107721cec000896b01a20bcc7b089bf12fe21744d98a1d126202ac3cc8c2f165a261c359852b0a7a19f2000c98b12fa033c12a803304fa25c41dc873b026e00044b14137819e262c4be8255006609f44b883b920261d44126897706a604dc4428887139a21cc4968b1b078630bc59685090a7a203a09bc27d12e209344bb835300660ee412a8136849b0954019827d12e20ee480989590e7601544c4863d0ea20d7c12b8387192a2c0c12686610a0a1dec49b888f09f60f4a13ec25500aa00cc2bb835b12ee39a44b580d105e609f2214cb031d963fa4007435b84aa00cc2bb901312b201544c48e6912d60bcc4b182530d1e2e444f942f3806603441798887135624b47878de71bc614ac29e88a285e700cc3a884fb000a38cc20183d3039a0774189801f0fcd095602a898907ca25c4734896b05e625641ad896304a60cdc3478b8704a90d6e01980d107760d6c0ee83190816217c44382391e1e14f479e435b80660eec1f383e90ea232bc404801f1bce1b347d142f3806603441dd83e707d20f7c02a875103a627f42a08937111e219c419840b0316123c7cc424d8c7a175c1268bff03ae117a067c97d019e3ea401940cf930625f402a898913161d4401980cf12d60eec06890070c860bcc4bf835b12e20f9449189bf021a21744d980ab143a22244c386b5169636b4719435b85e625fc01980d1200e0eec02a898909421d446ac898706b6404c4ac84af1c66100c21481cd03ba25dc632874a895f00cc06883bb000a01544438f231b35) (ReplayFast.packedGroup 6 0xfdc4d58b1710f6379c4b1401f81a20eec00087e710fa1d5c06087e5003e26cc273c9311b5511a600084fb08d111ce3a387bb0f561b144ac842303d22c02234c59708d1038e071896a87fb11cc7d484e701c60fe4099894712e2038c1f083e312d639744d9888912620ff2277c45f08c228ea273c59712ee1dbc00084fb08d10cae3dd858b0f4e0cac38144c98f76161c247c49d0ab6123a257cf1f12c5123e3d785bd0d8a07a2071c0e318b1087e692898281c7087c071872b0e3e0eb4094870e843f087c4bb847387b225c2211c7bb0f5a1eac2c58fae87fb09341f3cda904aa28ec6d588a481c7038c1f2c0011319038e10f897707b225dc3ab800112e2038c4ac81d30196341c2a089371066062c27d80531f5225fc1ae859708d20f9c24386d7049e38047688e990d9e0cd4329865b05d1038e7d489710e8e25dc1fe817907ca093c071838880d3165c78989890f5a1eac71f858b00d10ff63ab800118b20f9e4b1859709be2bec24384690f761a9c339831b0ef624cc45986e706ba2c24094862b06ba380476889870d9e18b4329842913050f964d18d6120060e221e9c129161101a636286bd03d201fc22f855b00d22e921acc51f14810b3647e8d42844f14f41f2421f843e074c1fe421f89fe04cc0008d5d043e0ee4169822705f213ec2a080cb02f20b241af82cd0ce61e0c49b8833030a054c1eb848f131a2fcc16ac74711a90b361af898d0e8e350c1d58487059a0f5c0df80b502e6147c78987ac859b196c6a5422786be0b341e883cf1dee35040588227001e00bc29842d3877225c2166c71f0ede0f4c4ba895b01c6235466e421f87fa15040658d5d043e102c2398a31110e19e4334882b117a24b40c5824d13fa0174389880509a1087e6ae82f706320ff42a080cb077a000410f824d13fa1e0c1f3871305aa1b340d8818b0fee20b440d87ed02820d64268421f85ee1504065892b126e24c43f788330fda06140c581ad059a0b4c02e805f101220043f5887d112e29a469787f30a1e1344211803b02820e5410f8bb2891f2634243c98112fe1d1462144738a7a19ec51844699e26114e57d897e87fb00041fe441d80fe10260b0895887fb0ff453e900287fb0d7c1c3c2f9079e0e1c1118388870f0d7c17c838707d340344ac43e7849a3d1c1f2c67b0f050f7e3d9874512fd0e1e801838687a71dbc66c8974879306b4042887c86b3005c01d43258a8220ac496818513fa054c3a78e2c85f31dbc4c6426f8eaa14ac40642558a7a3702126c7550b39083e1ac82a1164d06be137822e82db0d346b289d881ab00cc02ac0d904720df2019c7d9090608cc1ba400180aa00cc4c18001064a01540198983085600046ce897f12a209344c04033806605b44b883e500021dd402a84c501aa3e442aa89810a7e25ac1dc879307f2157c57089bd035e258c344878b0f9a2e4c44288730d1225c419b824f05ce373c14e897706a62c9a0d7c055006605b44b883b907ca000406a8555130213f42628eaf0ac6254c3ba8f910a46336c4428887139a287441588ef05f2261c0d7818b030e02ec0a984d9083210b410780c912d5083e2e28a13070e08c44d180b9020e09542f641af80aa13140b6897100660ee41f2873b000215544c084fd0eea3e4466d8885139a287417c898700ae017402f81370e2a354209bc39b073a09a41338bb281ab05b44b883e5006601542628137130213f475784d70176035479d896a81ab000402a803302da25c41dc83e5026e260427e897f1b021094570878f0cc2131420c84eb12b2336c4428887139a287447782f9130e17142f480d50eba06bc78840d580aa13140b6897100660ee41f2873b026e260427e897f07f21e4c00080d512c613ac4ac8cdb110a273450e82f9130e171444388ef10563abc10d820f1b021094570878f0f1a1f3471185050cc2135c05d841903be17bc2f4823d04aa042408689ad0fb61f64412815f030a060c29c82d31152386c3598a2284ab1cec1ce83a10e2a06be3018254826f05b44b883e500660ee40008055098a04dc6b4878f131206bc4b5834b0a7e25641aa89630d121a7413d845f12ee01643ae80bb06ee248c42e8111139a287417c884286ab08ec23441af8002015409b8d6913121e3c0b6897107ca00cc1dc84c5035e258c344869d08be12e46e6821b12b2074c2028885139a28741aa897f05f216044c38c9d0c5a1c542774355939a04442738b1b0d5a25dc136c927130d06be00080551ad226240b6897107ca00cc1dc84c50636389c442888b139a2874459826d130e240417c84df0222139c0d783a10d4e25641328eb30e46373217cc73b12fe3abc640426d8c5a236a0d7c03303a605b44b8831b1c4e221c4268885143a27341f283b9022210042738a9f07421aac35886ad06aa2c941368575107e2974229889080eb01d44de416d8066000402a816d035e102417c83258a9a26f47128e9e85f30fe4019800100aa05b413f89810f263674684897f0ed2235a13fc42b0aaa09361ad899b09723894751416d8002015426287750f260fe40b689591f22093413f89631f3a2eec3e6878515c21094037848684ff09344c0803303be00043ba8055098a05b47c8895913061e4c1fc827f12d6102411d8e3912ee1da41b28f270f1e1f347778e2284ff05b44ac824d130200043ba8055098a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262c15e896b000a0d2c2298319062637941f4839d080a043444389ab0401114e0ef8de1110e26ac4968bb5137e378c1198239017e1f644d68dbf0eaa1b344da853714610fa61f183e1063221544ee8200857b007c4be81df07d225dc1ec8757080a221c49682bd155a260a15ec3d906a6077c2028885139a2a7c4bf87450eae21cc1e18153003e3abc443892d12fa0af44c486730f06148c6ce42bd84ae03e431f81d71cf60af450987330bae174c007898714961cfc4dc43e982f21dbc1f4875a84032ed411986b080b725c44c0898b12c6016c4bb835307b2007c3248b79131208041ce8a9f07421cfc4bf82651466261a100c75710d6273443a892d110a279202dc01f12e22604324898b12c625f42ab805b038e1e4c3e9896b000a0d2c1008f130aee19cc32683e11892210422989831e7208ec4f6885d10c62734428839f0efe0b5a355c6ab048e2a72355c00f159e285a229c01f12fa26042ab864106b610ac54e84dd048e303a100c1c7003e25f44c085570fa625ac4b186ab1312114c100898288a73ce44c387430c2e38fc7e6845e8403260400f897d0d56190435b872308a6080235bc01f12fa1dbc4c081c70f561ad62ab8ee115c60d6c58786c90d451ac65da82391b65193632689968d57071c00f897d1302155c52745a38ede1a4215ec7270e521db42d185f884031c8c2ab84d504023b1415e8b568d231eac71f84230d7a0d0c4dd8ab08d1b08ec692405b80b625dc00f897d12e226041ec83530c92155c202865d110a25ac4e680f9153e04f675784d6811f0c6c2da89850dcd016e3b7801f12fa258c4b8898b13021924346831b0ce6102c443888b109a26ac49686690f0625ac32e8f370ef626fc6d483e107c608cc11c8755027a02fc6d989b508ca016c047468d803e26044be85570f26262478984a10c861a0658f8ee08cd30d7c3ad823113460b5c0b18a7e8cbb1014326c9cf11a51926083811112fe3abc53a461b847e37f22f6c74704ea0eca2e5c7470f5a1eac1ac86cf016a09aa29ec7ab00da367c18582e488a7160c76c43f7838a27344dc4161856a35341e783d1001e0ac40b08c531df10e1615a845f1d8e003c1288faa864b12f42c684f0803f007c1f2426f9cb601fa084c885110e2734496839d0e2a21a2060c3f70809007e7d480c108a609bc08483bb12d60d7476880cb03a605e400f8001098a04cc2cb87b70f763c4c4c5854109f625fc2c38e991b96020402784a313460e1407f80110062113c315864113063ca43c189371262223c41987ed11e2101c0c588c50aee0c6c18b80631a8a1fe44bb81c90fd509be7d480cb003e074c2028887125a1edc4c585411a0e3c3c4bb832512d50426169853d131209bc084453d8f763ea2229c45307760b4c4b5835d1da213ec7d4897f0b0e3a646e580791346391c32c4473894a2cea229cfa9000203042298b9b09f614f2229c1d3003e262c239874f09f6114a2bac7471c1a01fa238c747084509563a38c3d1f8d057e0c584710f0104260e9801f12e2262c2a0840508e6221444387150e121d4c3aa8757139a20ac496839d0aea095408681091a2e057a282c05d026d11ce8088404818303041dd813912d511a63a38468818303047d443e78e8a2ad428286810ffa117a137c7b71f510856636897e8183000406087b71e0e2562060c98b01823ea20b6c75702d9030609c83e708e625ac4ac898909f603444bf85871b96085444389ab125a2dac060825512ee337c008823916f6258a10ac01f080a100c4cb81cd062e258c1378c49136636dc3cf8c93018208543ec897700222dea239c96b01a2172c44389ab1e1e030429189770ede11ca2e8c7bb11d5172e00f8405038e31643dd8c0487cf04e47d485cb003e25ac4b885d11ace26cc086888907cd172e00f87bb12d625c42e58d6712fe041c57b45d192d639744b843e792d625c44c48e5d11820f9a2e5c96b1ec225c22cec68d0c7a1bf22cac9d70ef50cae24e8695065515f632189ae8aef258c18d8f128aeb074c0658184803f007c1f2455195721a5c565401f89f6000400f8b9b0a7b13fc4bf8afd1301007e00f898a8a73015c4fb414382862602286c7b5041a1e2c2a88e228a0b1a442b28ab488d31eac3c68c4b08d1132632d830b0d9d11a678a8c170f1508ae115800d1d1910d62c68f6c87fb14d40c2401f87ca007c7d4433d839a07746ba40e3893e0cf421a401f81c6007c3b7897707b60f7406089b304de1d3c3b78977069a0eec27a84fb0ed61db44c4897f12b2132422f401f89f6007a135c365075d007e2cb84870d4e25fc23483fd1ab2261c00f865b0a0a14e4135450587fa0f6c28643f79e1e221a135c0e304d603041f3c9b304df24c412683e684d7038c1dd859707fa0e2c000897710fa0fdc48c81dd063e21ec43f81530816226c45c888d087615f4137826a803f161c23483fd1ab2372c00f89870d4e1b5c07187470716117c367850516a60bc418584390a7209ae1dd800500020f9c4d988fb1926030438c834f07ee1844135887a87cf0eec444893107cd007e23486d707fa116c24b86cf05e201ec03e830b003e14e61ee850d92ee13de1b283ce803f118422c846901c603441dd83fd071613dc4ac817303a6246400f8977063e1f9227bc46101a20eec1c580010ab616e40e3801f063e102c3f2888712ee) (ReplayFast.packedGroup 6 0xcf600f897d1cc2222c459866f096e221c415888511ee273418d81d3020e04345168a2f0872261c39f862d0b8a28f43078b310a520cf21f3c01f12fa095c03acd9d085601d21c9ca6f0c56398444588b31112206c44388ef1056221447b89cd0636074c00f897d096e1d1432089830cde16d43758b310c76261c39f85c50d5e0e4c0d483df8176364c26c41a983a605042d0818b00ba27dc01d83e303521fd21c9c73f0c56041c0868a2d147a10e4294860f026a0cf61ca83930a0a062a16cc01f1f7a25f2147c2470525085631d89868287007c4be89890286190c10a8a6e84ff3bb47e042158f6a1d8c3a2878d0a9a26f471186bd1a061bfc2c78b4484031204351418f926208020b4c007003e258c4b889591316074c0b489830cf209fc4c4821512d60014064834b080208ec0c7864310ba21944318981139a2074428864911a605041cf83e107c600dc132829906220b7402e853884ff19e40e9801f06362de42058a31110e14ec2a1852f109a24b44c08e1f1d0e1924454810910960f841f1880900ae0b7416c8235055908564c581691306258c33c800712b2074c4b8898904fe14ec3c18a31126e24d418883190626223c4728d5719b61fac1ec88ad12ee1dbc14789870e861b0431c87ab0f6613f419e8214851f25c40038963131605a44c1827f12b219e429d8783126e223c66d83d912ee074c51883130632355c3f588ad126a23941888989003e04cc300864309fa0d7c3b7898912fe3abc3a28733051e0cf41ef84f10d7a28442ef822d07ad0cf62b687a50b4e122424a870108c21954352428f8e8a26243d687ab0ada163435e85a715da117a13fc989003e25f43c983f9026626047898a5704fe261c36089af09422afc75b876b1bd909fe52b87931e2626044c4801f12fa0fe40998601094209f421f88a112ba11142a384d3183201241478ffe84fb1d142c385d11a063ada0b4c963000e25640e9898b12e201a44b580c9137e26cc444818f172a05a20c7c0c9137e26cc444845307d2336a0b4c9890c7e03244df885d139a0d2c00281d30f26007c4c08f130c922f64760839f006e25dc132876f0d220a6414b8903168a09641238169001d01a600f827d12f9016e2028885110e27344968e8715921dea003c05b003e25f44b180690ac6063c4c180070cc219bc55a87b51311001e00f897d105e25ac0c7898304fe260411d800712ee2cdc4d988891cc226243b1850c800f007c4be8563000e242c4c4829d063624fa13fc7630f6e11a212ac61708bd063e00f897d0ac619a44c4827f031e25dc4c0801f12fa20bc4b581df0636158c3f280bb1f25063e3b183650dbd01a64b1805b07161e4c4c582f312d601a44c1867904760cf40c7874f0ede09544bb433d847619e400f897d0a46155c2b0854f1c56260422f888711c6077c23d86451bc238cc579878306320c4c43e81ad036a1c5438c871b125624dc49885130b4e219c4788db71a1a17ba0c7c05b12c6262c179896b00d2260c11d8679003e25f41c58793031e077c23d82fd10c626cc4e0888912623784719877b1bc61e0c18c831310fa1c5438887550a6e06c42f788a30832225426e84210176005c40c42fd847619e400f897d13da38441be8719126202ec4788cb6831f258c4c582f312d608ec33c818f12ee1d5c12acb29166d063e4c583bd12c60bcc4b5823b0cf2007c4be838b0f26063c12a88631366214444482d708160cf42014255847619e47088db7126e223c429840b08060b5c17e8c48831f26044b187470f2615dc18d87ab13121b1412a81e91a7501a602d896313160bcc4b5801f12fa063c03487270e521d3c3b7876d0ed625dc5ab84db0176303c4ec82471366280c2fe418f803e25f44c582f312d6148c2ab85610a9e260422f83e7031e26244bb863f03ae2aa41188f4b126d01a602d801f12fa01a46ce8a6e831f007c4be898b05e625ac1f389890c7e39ec0c78a6e8067120c019418f896e38842eb800f181e063a23dc34d0eae1dec5b6892b126e0c641898873111e219c68289d9166e200406680bf08f50f9e339831b1cc22db444387150eaa26ac4968377019a1ada034c96313160bcc4b5879300d23c4c2bb867307ce25dc3ab834d0a890f9e3a38981003e25f43208e7b06b61aaa034c98112c6262c179896b07ce25dc3ab834d00d22624339831b0a8b1dec495893710e6223c4338d050816265c4ec8b3703ba0f6c0668ade80d31d1c3c986d700d10f9e4c089631316007c4be874702f21eac35383e7131219cc18d8465038e190435a44659462102c443888b125a22cc3bd8da90dd21d54232854487cf18fc2d142f3803e033e417897c80b7016c4b1897105e625ac1f38401019e260a200c23b1e6d0f9e4b586bf1302007c4be81790eea3e444b8876310ba26cc4e688891cc226243da8f2707ce25dc5e4897e819f05e400f87751f2225f43b184010cd2262432680cf003e36744be46698ec63382200c3d912ee1e3c7128eef06d62b3c6078b5c85e71afc4c081df003e25f40bc87751f2225c43b1878d0f6a1e3c4c486611cc20c6c443884d0cd225dc20082f28d7f007c0bc87751f221d8c6dc46b79bc61dec3c187150a6e228c019c377017e00ca358c3e307c23e04100893710ce26fc79b80cd1f090af610887d0840337847c0885480b7016c0ef896312e2)) (q (ReplayFast.packedGroup 6 0x127c071828d01390466003805b05e625ac00f897d059204cc4ac816112ee04640f4898103be0aa419e41e983d21db43b5845f0656123a19ec34d0eae1014442888710e626ac49683c10786276459b8aa90ef6084c32580a30a12033441d41e98e8e05843d681e90b16303c6548a988553256400f897d05520b66394876d0ed63c7422f42a9800e016c4ac816112ee04644bf82f312d6007c4be82a9017600cc0f4c7470f561b143d684710aae07a471f858b00ce06645c18177016e0eb2154c3dd07b61b5c00382c90fca269c040847100650466003805b05e625ac0b08977069a1d5c164801f02d226040ef82a9080a22144438873135624b41e083c313b22cdc554877b0426192c05180cd02310aa600f897d05521db43b58fd108bd0aa6003805b02c225dc1ee83db05e625ac1a6801f02d226040ef86d70e8e25f41648f770f561eb404086bd0b1a269c22f8de10fca158444380cd1b3a26ac6d98dd3130505863b783650c3e1a540b0405b800e016c00f897d00eb1d8c034cebf1f81016e4b8800700d225fc03a805b12d6262c1a589890222007c4be800705b2071c0e981cd03be25644c082a906323c844bb886b139a1d5c43a892d110a3dcc3bd42d99316262432e83e30552256406489bf13662224498840b1b8637447b28daa85530f644bb876f003e25f400382b51a9a303c007806d04a20124728426f83d20c6212ac3d904a9016e00f897d1316093c4c4897112fe04443a082d903a609bc20281091306016c2158641183d09be1ec83e680eb25c4034897f003e25f400383f9026601d44b582a90e8610fc019818f84de063a18cc557056a1142154c34b000e0cdc4bf81110e820aa41188f3710ba273454f839f07b209944bb8beb0ede108c01942a98c860d2c0888741003e25f41498265073e21ac4d589bf01922564019826f8c8612842ab868084bf190c12982a880eb001c4b880691316007c4be83f90266093c03a87250e3e1d0c4fa843f12b2063c4c0814304ab0f7c4bb418f866e12844508c251d6d01d6034897f0066001c00f897d066e01d40bc83f9026612846128c291d6e10fc4504069931625c400f897d000e12dc034896b031e260c12f898104de2624794833d06321ac412a88871292256218cc1df06961d1432e87f1106e041c132888709e226ac2c78b4d012a2ba4149425584be26043a2801f12fa001c1ec8ee3063225dc2c6862d086609544c3433d83be0d2c315863b1f76261c11f8237063219743f8883704d2222c5d988b316610c661a58fbb046e08fc1f083e30d62221c44589ab11662cc46d9426f84be26040ef834b000e0cdc13789b306ea08c418c426f84be26040ef8745111224c46f08e3310aa0f64771808104dd0c66321874505260a6c132804f0fe20f64771826f92ee163c3b7826e84bf1d1400f897d0c92161c771865d0a7e071c6da8958831f25c400f800704a60cf44c4825f12b2032429f8319137e26044d98889031d097e0038253003e25f43208a9d04be34aa1adc7270eda1dac78f8b570bf90cf6129897d0c7e0aa62158c3a80d31d144c58971003e25f4099824f055201a4794833d03a60d6c4c0814307cf25dc3b783df979e0e4e62b839086b71d1400f86490b0e3b8c02d433d8592407c03a897706222dda18cc01f12fa0bf6320835b15390b661278cfb12b10aa6127897d096e1d144b8833702d2260403a8179028625dc3b7835f179e1ccc0738391045a0f54102ca1106b213c20a1c3d917a6274c66d4075849e0b244ac901f13ea1cac29e8a12800f01d44bf800702861edc019414392fe007c4be8fb9006713f44c0400780ea25fc003895903a6258c00f897d02861e4c4c58205105e25ac27e8f130aee00ca102c98b00ea25fc003895903a6258c00f897d028620bc4b584fd130208144c4831b006719cc2058f19110e08e44d5892d0066239a102c01f12fa0fe4102425d96ae0aa2102c959019204cc102872908e20d0c753870b087d0816102876d0ed63adc22f84d5093a2e8c23e8643157e2c7c2db8811156108162388343094e08142db84d50b0610947e1857c840b148c75b8c3d1dfe25dc77a898280eb001c4ac8963003e25f40a1820504ba1ed44c4831b05e601d212ec0070286081400f897d12b2258c16c898906360bf403ac96b04ba3c644c1823100e90bf6179814285b31d8c13f4205803e25f44ac81d312c6262c102831b0ce6102c44389ab125a20bc4b580c91c1d0816102898b12b2074c4b1801f12fa0e2c3c98f130a7620bc4b580c91e1e0304443840b06320c4c13e887d035a2f144168831136624d4786427d955227744ec42059316007c4be84b712b2074c4b1874707f204cc13e831b0ce6102c443892d0f06148c29d89810b0e16dc27885bb02560264102427d92b2262c00f898902d2260429d897d03a6258c3a3882f12d60324787888708160c44321827d1b3a260c33c8ebb05f909f66258569035311dc60c416984fa25f20a1c169000e007c4be896312b2050c18d82d9130206a44b58f1904ba13f4118898300ea25fa0d4c2d9130229bc4b882d913020e4c730888711de007c4be8133096e1d141f389830cde0fa44c3862d0b8a0f7c19e81a887d31d1425b843d1fbd06a6730888b116619bc444881b110e20ac44288f7139a0c6c39f862d0b8a1bac4ce8b310351) (ReplayFast.packedGroup 6 0x150c29784e680c7137c2cb82f312d60e2c00f897d05920ef408c898b002a24dc00f8f2911ce22d428040158192223c43387ef1066102c1be837702820c5c18f834f06a2005443e8be3035a1fe40c281830a86018a03ac98b05e625ac00f897d0266256403a80cd017e031c4bf80b712ee1d5c1ed83dd0212050e3bd81191e5104261a68005125624dc439888f10ce102c1ba831f100236cc53480e3842e084c3f083c709660572063c9590b2e262c4be84df1bee121c30289831e521a9c4bb84650eae0d341ed83dd063e375c4344075859201d44bf80b7054e25da05bc1f904dd01d66fb8605130625dc3ab89d913ba21a200bc98b0066007c4be800705921e4c4b88075002e1cac3a7876f12ee0f6419e840512d6221c12789f5125a0d6c4ac898310d2050c7894075803e25f43c981c703a607340ef895913023c4c2ab8649063225dc3ab83d906a6016c4b580c111a6033405f886b135621d44968f3707860f0455482130a121f5a02dc24f0f45005e4b8898b0066007c4be800705920fe400b805b12d60cf4719865d0fe214fc4bb8887020e0444324826512b226ac4bf87cf056a303c79b83371a7208c4149800f0dee3be202dc9711316007c4be83f9049e10144428887139a21cc415892d00b626043e78337016e29bc3a284b700e902de00f897d059202ec5e789770eae0d4c1e183c101460a7405b89590a762f4406387830736192c10c82fb191101d6127807512ee1d5c1a983c1053a02dc4ac853b03161e0c029866105d102de4fa8b6305c901d612782c9203e01d40a98bc480b7007c4be8405110e24b444289cd049e25c43c985970c923c4c02d897f0e82042417e898280b725c409984df0e8a12dc2c384f1142201d402d897680eb0d7c5e7873307aa08b41c8405b874209943ab835310d20e7439f8f94802f25c44c5803307f2005c4c087cf14de001c19b801f12fa016c4b583d912ee00cc03a80c912b20ad46a6800f04a23be46fa86830dde281422f40758e8a001c19b834b07b225dc00f897d137e21944d98831111224c42058855010e021440c8a77020e25642198325056a3b1c22f800f0d063be200bc007003e25f44b8805b12d60f644bb83e307c200cc3c985970c921eec7898017019209ec4ac4017869600144df881910ba218c4d98037139a2704444839f08160994188831f053227dc3158641002a005c4c18f290be1016e12782548067007c4be800700ea016c3a3801f12fa001c4c582f312d6038c4c48033016e071c0e981cd03ba077c4ac89810aae0c64637897712fe1d5c1a680c1017607a41e18153033201bc71f8f4d02ed07a606080cd069a1d5c002887710e626cc442892b166e100c3bd83171ba236cc2598217114d05de4bb875713121d1c71f87ab0f5a162c0f4845f00de06645c1817706d20ebc2f686ce81830d343ab89d904fa21744d98873111224c41e184031ee21dea05bc00700b6038c019898b13120bcc4b58747003e25f41648133067a10144bb88870ede20ac4d5892d0f561eb46d482d903f2087c4ac80c90602370c1bb80c1069e0d442a180b7136a196c00c891902a6060a16cc01f12fa18142c3895913020b36064853b018100ce00f897d0066071c0ef898103a6256418c897713162624179896b02760a32154c62d13050a363ab898112fa27644d9893110d2260c08cc25305f900ce4c5898905e625ac00f897d059204644bf80330e521dbc3b6876b12ee117c1ed83dd00ee02ec06489590ac2109426d4033823225fc4c5898905e625ac164803312b2032414682a787b60f7403b428d826625dc0fc87470f5602dc32d821d859a24620fcc36505623a042f6418f8fba26d4412801911b102de1b285cb07a100ce3a387ad023225fc4c5898905e625ac002801f12fa0b2410f8977069a0f6c1ee80770176033405f8033131625dc3ab87470f5a1eac4c4858b03d21d1c3d6858b1c7e25f42ab859712ee05e43d5845f00de063c03d81f90d9e06645c18177016e0eba0c7c98b0eae1a9c4c4807f0aea0c9c1858987043a11943bd831f125620043ea85cd031e1f8425984ee843b1984794825305d101de1a68757000a276413e87e510ba26cc18f8873126201dc6d4877b10923744259850902da0f1c10e82aa843f2c5c1b2807b00f23bbc13785908233262c4c482f312d61d1c1c5801f12fa04644ac80c9043e1d3c3b7876d0ed625dc13e852302d1087e3c987ad15f615b44c0853b1e1e09f444388e31f02102c2d383170dc621f43c181ad126e20cc5e24119803e25f44c582d9023105a64ec89b312623f3c43489828233007c4be84b713120bcc4b5874707f204cc3d587ad15f616342c789810c0a25dc3ab83db07ba046405d80cd017e05a40f4c6170cb6194c364898700fe019c19a82e90462094c10f416992ee0d343ab898908be15840378169010201ec40086cf0faa3dfc4c18dd510d1063e3ab8da90cca173c1538651125505a603f820b03322e0c0bb80b70bd904664ec827d0fca26cc29b852709cd038e4c5801f00b60bcc4b58119019225f407187290ede1db43b5897708be09f4291834481c704cc00f800700b60bcc4b581190192038c4bf80330e8e1eac360843f003e25f41fc8133031d038e0bc83370e8e0fe40b48981041214ec13e89770ede0d943d587ad1eee1af42c6845f00d6))) (q (q (ReplayFast.packedGroup 6 0x6c61cf839b0362045a0e6c10b003a2c9c1e187990c9e084c0518c888397042c00e83ed16363c4459387990142084464541b39b52370c7b38a3b1b5624220ccc1a70c822d547174191800e26320c7cfbb138a1c645c741838eba241a0bbc7570fc105d6118823b12be0a6a0b8c0b107a105b64ee89ec82d319cc3c14161912a22ba0aec4191691050e161822e82771d1c1d54135863e0c5c0f141318dce1bac357808a825f370c2018405039636aa094c1db081504661ae89d0821f001c4a7410b87de0f0417f879882131d0c70c40f58cd634945b98d7881c7116422e86a4818f1e5c3ce82f71af903061ae83d2816f04c40a640a984ee2be2043c1bb025d01de12b863f0535018e11082250755016e0d988d2807702bc26c403387c20c4c20140198e5e0da45aa800e802f09e4700872f0c4900563438cf08027181c3724007800e00cc00987b71302005c537896b003e25f47d2896b003e25f400a801912ee1edc4c08cb512d6007c4be8015003225dc26f87b71302077c3da89890f260f6c1ee805b0076148c4de86450fca276418f8865101220c447288e1030a056c2bf403b803e1ed43db898103be25ac00a897d003225dc02d83dd07b612dc3a2876300c6163401d8a0509ae11740bc89771312130403b8171130601f431a86ce80c7007c4be84b709ae007c4c081df12d625f400c897700b60f741ed874513121d8c03b8063130501de0bc801f12fa12dc26f896b000a077c09987e513b20c7c42e880911ee22747d3843b1a6603f439981291a2a170c1d9898704ca18b430740638e8a1d8c25b8d811f4e34cc693405b92fa12dc3b1877512b23e443c786891d9e00ec50287e50622135c607819106ce090c5ee82e5055e1b3a00cc4b70ec60d94588890b1c420f4461f8c57137a0c1c0a285df1d9e0b8416f827904d6281446783a90c26010414a4015803e25f425b87b713021dd44b8801512ee006405d80c91f22135a00cc3d91969005600c801f12fa12dc3a28133002a157c2a689bd124a0ae410283cc802b12dc3a2876302661e3c767858d002a247a00cc763190a10d41c240178066004c3db801f12fa1d8c3ba800707f204cc6c3824f12e2095400b80bb1eb23f9439783490e62284c1b1801909ae25dc3db898119b6221443989cd07f204cc0bc82090ec6007c4be854d137a1e1c0ba805b053a0f0438481350739016e52d865f05ce261c3d286c9066a1cfc03f87b1073900664be89591f22016c07a81b9041601ec19a8d9e802f001c00f897d0026361c4b88763049e095401987b71302077c2028885110e2734439882b002e25dc1a98a9f12fe3abc3a2801900ee1c241ce8107010e018c7678fe50f1e148c0c5805305de0cd4193807f0b1e3a2a043c97f0e8a0c9203bc76307860f040a9829d00763b3c3c782ed0a4601d6029818a80c703ec0738a13001e1ccc76785dd1dc900ee2c68882803325f42758958802f1d8c1c98f58802b284419240138066001c16483f91316005c179896b002600544c087cf03be0cf44bb8161059a256200ac0131316001c019801705e625ac00f897d0f26165c7898015038e074c0e68959063225dc09d80c0802b00cc3dd80131316001c00b82f312d6007c4be82c9067a38cc4bb88870ede0d944d5892d002a02ec0648f8712b100564c5837706fa1c54118810a8027001c019801705e625ac00f897d0f26004c0e381d3039a077c4ac89811e260c643dd897707b631247758a69002a02ec06680bf0fb200644c58757130225f44bf8143069a0014495893710e6219c0718b368033155c3a38d2d0b0e13742208f24802b0a344c54013803e25f4009876d0ed6117c01d80330f26001c164898b002e0bcc4b580130eda1dac3b7897707b60f7400c8981002a29ba00cc45f0e9e007c4be85971d6e3c4c00c803b817634da00cc16900ee25fa009c98b002e0bcc4b5838b0f26004c4c0803b019214ec787827d110e102c17b8019126e2c641bb8865106229dc1e48bc480330bdc064886710660df41bb8a77178a0d3c00c8085035a36ca01dc013130229bc003801700660fe400987cf12b205844bb83dd07b6262c3ab898105e625ac00f897d09be005406680bf00762aa429185370a4e36744c1894d1a021f6425a823715e100ee05f80cd069a1b5c002801f12fa0b244958937126a21cc447886711ca102c59b89a7011a097c4c182370076115456e8c89078d00ee3ed88730fae201c1e387e10b8e322200ac4df07ba0f6c4c5875700660fe43e786d71302001c00b82f312d6001400f897d0592276413e87e510ca26cc29389a7103a24c404381410c86097c08386211306261c2e2894d02da02a425a40139316001c019801705e625ac1c582c90f26165c3dd8f1300ea0324031897f002a24dc6d48dc30212004c2058f19110e22244d58f0f10360ddc2a18141069e0d444e4401393160b2400a89371b52370c08480c9016e007c4be831f018e06b40098715021e1dec1298f288027032440c837710ca20c40c1818508de004c45487f70075043e4c5871502171dec17e8f288213032405b810b021e031c2058f19110e20ac4d58f0f06ee150c1a7818e802b032405b888f002a369c20540c7862e0c7c43e406393160bcc4b58075019202dc4bb801f12fa1e4c25b858714e6041c03140b793b20f7413e87e51366) (ReplayFast.packedGroup 6 0x291420a47038c0e1b0237ec3410c3a103a167c36d059e0f4219cc33900ca0bba37bc005179504b6398836302591bae3208a9c8dc71d3460d8e988dbf19e43c1422d944e29f44d1822d001d0c1618282808db3187468f46d589121b646ca46d38c86128422740d58f3e0352366c6cd1dcd1b3e0938a8e8a7f160c29f46cb83de16242df46c78c862c7a361cb0b14523282360c40f082207bc60443dd87ba355235fc34508f51a7e22c845d0d3d1aee0f7820300fd1ade2c085b6899312842264395820e0e5426484f08d6b18742df46b18eae277a31cc6430c711abe02782948d572d1438246919e6e218c4d989c112622dc42f746898a762fe2343c09300fd18ce30e820303de18ca1d9c4b90a8e266a05ec157017a0612179c3b305e514fe1d0853e8c8b0e7c25b86448843108444a88a28d030adc34482e68cfb2bbc4ff80b68ceb2bd44be466995c219043348727084e17da334c7671c491996000897a81fb05e407e465d8946111a32dc341081d12d63dc8a35081e10441a0832d102212d43d746518946080c2df464f8942111228dc5150a361352326c273052d075e12b81d68c97095c1ef464987260c64587464587aa13b231dc7450b0e340a31cc4a10e0d18de1d78273069d11d6226844b08ea117a29ec53d0c6b15543c6463380fe0cc41e987048c6329142e041378e7e04da085c75d0215097622c825c8c530ed432e4355876a0d52313c73b0ce917b61da8dae8b3b190c2f641838e76060a117c73b045d126624c859c8c4b0edc72e46238c7e30d2300c7c30c01165e2cb87c8840f165c10345698b2e15a22b3c5970acd18862cb87ce8953165c25445938b2e164a2c8c5970b2116fe2df89808b7316e44c045bd8b7a26022ddc5bb130116de2db89808b8317044c041ff83fe2602101c203130107b60f6898083df07bc4c045818b0226022a5c54b130115262a489808b6716cc4c045478a8e26022d7c5af130116c62d889808b5716ac4c044a389462602250c4a1130116a62d489808b1316244c045ad8b5a26022c5c58b130116162c289808b07160c4c045878b0e260224ec49d1301154e2a989808ab7156c4c045598ab2260224bc4971301187e3dd89808aaf155c4c041f583ea26022aec55d130118763e389808aab15544c046198f82260230bc7b71301184e3df898083f707ec4c046078f8a2602302c4811abd18063da83e488671a5c219453d8e521d943b3853c869f0e7c1ea834e8be3094c21145ed86822f7a1f2c3e512f5177e4d889768bb700040c845d9851e19f2220c44109b1174e2158a4c8ba3059413a8b891521173e0f58e088b9b0e7c1ea8d8c83970d343ab8005155209f45fc892b139a21cc50e81ca843f04746a141a38eae2ddc10f8595034604d22e5c04b19d5171e18682808b87190c5fb42e9970a0ba22dac37706ea030c30d45a386d23d722cfc2b90d0e0bb2231c63d153909161228273070a279a0b0c46308420584249435b8d4e0d6a2bfc273041915f63208b7e82ef0d4c0bb457783fa300a21fc215087d0ec610a8051076115d61b2813a834f10ac0d38df9048e0964183800f096e038426c45518bae003a1c4c3a1068a1eaa1c1c96101e60e0c1c4873106c205fc26c454583d60cc20fcc3d503f114fe1a287a88a7b26f449d453982fe3002107c6851d3d074e10781d28a5f1c8c39881fd183905760ae85e88a53302428ec121151d144e01881508a1b09e4106450586963034744450184ee01fa279c02f01f913be208840f03d626920d7c36b057606ba275c481103d139e03f8aeb0819050601b814089b7190c2528de8825b04b427944c98ada1e820b7c60102dd130630084c8815302a44c3420d841a261a084c109130d12d63008caa802f005c4c344b38aa2261a253cc7f130d127e3009014892b2d644c3448f8b3e261a243c6010a39120e50a898688f720f44c3447793d2261a238cc71130d11be5dc898687630ec44c344699d66261a232c893130d11864f8898688a73b744c34451960e261a21fca0f130d10f66368986886b37ec4c344339986261a211ccef130d0fbe633898687d330a44c343e7968e261a1efcb5b130d0f6e517898684ef09dc4c3427384e6261a1eac43d130d0f4e361898687931b2c4c343bd8d8e261a1d9c6bb130d0ebe2ed898684f309e44c343a18e86261a1cfc749130d0e4e3198986870b18dc4c3437d8c0227aa140c60105010d6e314898686a3188c4c3434f8c4a261a1a2c6c1130d0cf630e8986866f1804369432b8c32261a192c5d9130d0c662e98986860f180421f43018c021b5217ec631130d0bde1af890485e719fc37e42e1819a353a16fc62b083217a431d8a6c85b323cc43442cd8eae3d8a161c051024a301c5488164855f1d1c3b187b90f5907363ae81cc854f07cc605428f8c36228a146c0451cd909fe138828e84f70d341e3426f800a3d0a135c7b51569097e31e8b0e84ab1d542938778845f1d7451f40ad82ae02b20e8c1d1031508b607d8388844f0d9c1388c3119d5087e1e18a010ef5085e78f8ce684271df438e877a8247048c0a44211817e189a106c0510c760a5a105c0510e9a049464b42099bc6089c12688a28087001425e84ed16a6163402142058c823fa20fcc4bf023e13ca0f4c53b02d10776106827f0eca26f20e9c75d07862c9c0aa815718ed)) (q (ReplayFast.packedGroup 6 0x25ec00f802512fa20bc4b540178022005a026cd3311ba00bc797401796ce09e4230821512fe25cc00b87311a6601246d18da1129e3da4220844e806b0c9432f402580020eec0c840118022262430a803501da25ec00889890002263409284df060e013405580510c86026c13a8995004a01e467584c9012a34ca012c643168a391c03f8025150102ae4c4812509be02a6183806a813703b44bd8001131a27846758d33151e39fc0908b4480d7190c260404d809a01aa04bc72f0afa34ca035c63f044603b44bd8001131a1d1c2d18e31001e011421b404d8c7e013439783691a660e9471880450bf600c40a6404d8c7e03b44bd8001131a1d1c67583ad00960d0c08e8e31053500962528024802300d44b180ed12f600044c6812509be0c6c008804d06ca087c09d80ab134638c413c828712d6260c183862d1d2619bc478891519360092026c011006a258c076897b00022634092804d0e6234cc03580a902b2025659f8fbe80d70da4699802f06ce05fc035873108ee13644be406b9a6600bc02282a6809b03b44bd8001131a1d1c7ec80ed12f600044c68ceb009600d44b189770022268c718896b13060134007802f02a203b44bd8001131a33ac025812509be25cc0f88959060e052c06b806b12f90136076897b00020b544c64011806a004428680ed12f6025c000898d1a6633ac092804d001e047427c820a809b01344c180ed12f600044c682710c820252026c12509be0c1c4b180ed12f602ac4bb8097098a00044c68d3319d6012c2f0804d12d6050c113809b088e106416c898b0ec6296427c861682870a9400740ab9a6603b44bd8001131a087c055813a809b052c05d80d7009a256204bc0ed12f600044c68d3319d6012c76889630e8e049426f897d05d20a5c14885a30aea2cbc04b800f12ee050c60584e115ce02ec0a5896a82870ebc238814285d303b44bd8001131a34cc675804b04e2003c38f8442802300d400841ff8d4e3112008c04512c603b44bd8001131a049426f850d060e00440ac8ceb03fe144c32e41598012049426f8307008a1384398835d06ca2cfc4b5897712fa052c05d80d7181602760fa89588023049426f850d090e00444b180ed12f60c6c000898d013a33ac39783490e620d741b2857d167e25ac4bb898312fa3a4c653823b029619bc2e2862d095a23b447a88f10d52035c3f08853122a1d8444f82dc813b049426f850d060e01147df806b885a36c41f8403582b20274035800f008a0944193820905d2046c2168e07006a019403f42e99f7e0492035c0ed12f600044c68747043e0da4675809d0132049426f85a304f20c1c19a804b088e11347ee82e9050e01aa04ec15901da25ec000898d013a0da408e8b8b19d50566076897b000226341b385cb09e10276007804504a20c9c0ac8125008a02741f88fbe89e300341b382710b3633aa084c385021102a613c8b67024a137c675872f151e02a45a8409d866a0194251809c89931cc43918c1c89830144264409586ce091c04a8cea88ef13e409243c582b6055451d43bf877e1c541e2420b809607fc0a7412592fe1d340928e0b0e62082c69984f1108e16240ff8ad2841725fc5c689771e5a049423b820b0a52147400085c5151e09d41328e0b0e620d243a689f9153225ac007897d131a0014008804510b6256406b81db0a6a2e5c27888470bce053421c858f1022020460a900f05362624315814b0c1e23fc47c8867106622f4477837b118a1302294c97f1c161cbc699857d13051476076897a898308dc4e34437852e0a443a383ab0dea1bec39587aa85d3002470b843680d7116c23e806b05d10d663b78365079e0f441ac82c285b318b42e2866b0eae0b642f44327864e37c2161c4c105850ec634c899885871d1c3d98c690ed62e12153c1ff02a109fe0228e7c844709c413f851d1689052e1a689c2828f29140a840ed828e07cc076814702961834161897f0e862a320a5c2a7028f14a42e889a3058625fc028822312ee051c29485d1134625ac1a68e3113060ec4262814b01761c7c11082430b3a258c4e18988829714a42e88e311306268c4b583b11816052c2bb8a450a5e09d42ce8989167e34cc0078ed1183a090c4c68e4312c61d747498a1f198d088e2e88529044605fc00785cf005e052c6e38e968b9f14a42e889a3058625fc028814792fa30540a384f90b9d051e5488165028d1d0e7df85cf80a229142e7422386ca14a42e8822316de2a322e8c11d1522059460945cf8a52054401781211812047411883b10b9e1c2430386131312262c4c6800f1bba091c4c145298a52104438585d08b9f1d2420a45298b9e14a413a827102ca052c3a1897f0eb61d2c309475b931a14a4132827104ea052c2e781650e860ec4183875b0c3a181c38f860d131626244ac85411c96260c0288fdd074e053a3adc52904e209d40a585cf02ca1d0c4bf874b89f21c7a3a4ce0918111d0e0928b8b0dc5052e0b2857716a2052a294c5290e73014414847378c3a262239ac5150b21173e76985cf052217441d2814e8e3f046c4be45cf9da6173c604420983fe07b403f40ed81da302a06ac92d01aa08222e0c4a30b811c763b78d4c8e370d3c2328265020e1bda38cc4a10b811c4e13b82928e1f0d7c5d0470b865a05920b8c0b302e115f612c857c8b8f2b542e347098c3a) (ReplayFast.packedGroup 6 0x3ec26c414b8c3e18ea0a1c215087904ee47b89cd133a09a41f08bf482570f8c1ce412790ce223c3c88a6b11820f8c267411d80a2318a08cc3190bf617f417e86a281bf1d4c3aa88a2819f0d5c7a440918dce024437240c186ae3bf204dc6690f19025e5228410812b2cdc0e689d88127187431c4091811a0c8200cc76f003101de30f83e880e7085431b40238bae1baa00cc61f0711005e02e805706a6074a008c017012a008c13a801900221aec039823104ae260c05c8127082101ce2988018809b29bc4a740118032004441780419f12253a01dc019004609c413a809500e600444a7803b0182268c04d804d12f900ee04b809100f2025400c835d157601cc01182750076005c25a801111fa32a42c882f71e9e11745c28041131231cc3de809300ee038c2394097812a0064039802304ea00ec1ae874704e23a64726897f1346026c7df4091812a01cc0118275007600444a78a6f012201e400c80c11346403a048c079012a006400b8073004609d401d82710022253c4c482c3008203044d1809b1f11010604a8019002e12d44c5835d15760044654821d12ee1d5c7ba8119130500660118275012a01cc00b8011129e025c4be8019146e01044bf84fd0077184c01d404184ea12dc020807f0752163c53940418e8e27e4758896b000a09d41328041189a10344c58df30d7602644ac83590a7603244bb8aa9125624dc47b886717d208c47548e6f085a18ac4c184470b8a3caa00cc011002e01cc04a8023012e253c00c809104e239bc007809712fa10ac13a8eb1060e136c726872108c60a14524409192d6260c36b898d12fa09d41fc86fd010e262c3218e6312b2032427e8e3512fe24dc433840d1d62012421681750536113c5f4837b005e02644bb834911be139a043c60103b900664c68011002e01cc04a8023012e25f413a894f1312033c4c580190e062f542068087023a25ac008894f004609d404a8df312b2032438182c1002e01cc04b897d04e2099406f897f01221cbc1a4812b0762260a095ce5319620dda048c74d04a21b8c0488339061e1e1424f873281bf004427e894e810f1cc439184bb096e021c1d6401984ea033c4c58337131226343818e6312c6025c4be896b04e2253c4ac80c901be25dc00c814b0e5a12ec25c8983001e38c47128a2081bf0d943b483d1081a13dc0dc8d4b01be002408eceb114dd00664b1896b12b2253c06482c1012e25f4138827512ee0afc3ae814b130604ac206840f023a1e1c00c85f509a90476334878f1f9226f200cc66900320472095c7211c86331c4a188670af21baa08ec733075a17cc0dd86870535033e3ba840d081e165c35d40ab92de377a04bc275129e13fc35d840c809b02ac27f803b8d761052011c011004625f401d894f20160eaa01dc0cf004625ac008867500e6005c6998e7f06ca25dc04b80490c86260c148898904a2052c4b14023812a01cc008802313162a3c01d811d06d20d9c699813b025614e4026840d0ac6081c2aa413b86d22a3c043840c823b1b8c4bf894f09fa1c0a01dc94f131600ec0278291023a0eac3a68a6e823b1cc41b483671a6605fc764403b8406181c20a4023819e02540398017002200ec4b1811d07561cc469982510522008c01384d8823b2a3c4a7874d12fe103c20681bb195213f439185b309ad018e56b82cc8077018c4c18a8f17fa1c8439186eb085600ec718406392d61314002894f0b8a19e408e897f0e9a2da44bb834d0eae018c47688f511e221cc3f0886712623bec3c080c9019a02fc283826f1016208c7bd82a119f1018e4b5823b0b8a178416485eb0c560a4c73f806304c5047608e894e824f184c30e898d1bba262208ec4df060e25ac11d85e105921dd427e811d13123774090c98d0c26103a08ec61d0c86128431c8705088a038c329892e819f033c29889a3173a25fc008810189f6253a05cc703131502560088095129d01ce008894f012a0c4400b801106820ccc604832d067e26244b1811d02420994138828905060a2c298896b0286260c04b813b001e393409387210e462a9437586971c4a1a14039816b0172040442c81e70339050e0028ff71d26263447687b90ec623dc54b86a71c9d04ee75580970cd210bc102857d060e112434b8e250e421cb42548585075a15240df85208243004400b811d18120ccc4b1834113120c443678a8f038606fc157898d024225ac7fb89830c82025c3348e3107560a5c55280490d0a003c62d83d1060504864d18530823b3024199896306822624188894f024226343a3813b151e0eac0e180970552047209dcc09067e0cb44c5833312c60d044c48283051604ec4c181431576350c1ae897712d61d5c34641438256070c4bf865909fa184a09dc74711aa393400780491d56025c2178205060e0eb422481c308f21964254861282430d041968311129e04845468a8f0506050c4c18eab027625fa0a1c98b0962262209dc097075a1c843758f688243262c1a089890d5a0ccc4b1867318120c44093812b037e0c1c090827105060e941d3800f1ce6260c73b820509121ba4489892d08f21a8c76d82cd12ed0486093898b131212c44c18e310c82025c14b83ab00921c84552800f0bf6316c21386570d4504761b289770e561c944c4898b0ce61d5c694898d03fe1eca055c4ff0c25026e1c88d12812b)))) (q (q (q (ReplayFast.packedGroup 6 0x53a01ac2b900690ad630f898c85570ecc215863d1686117c12e872d003109ee2c3898c826b1d5c442892b080a100c3be89b11ede04d212dc3410e11074e4b589711d2226fa0e8c353002e07440e94227858a0cb20fcc97f00e60f541cf8215173e01442378e07044e07e42808da08493092412d8a12816f003c02380b6834306844ac424b9e2224846d7420b84162762120c5810b7d07d6742895882971874174410f87ae25da084c225181e02cc1bf84f28153153c4ac40778e461cb43ae83028033154c5af400786961dd42f083710cca25ec00c898d132226247948007015225dc03b823b176a0d5418d8af305161a4443183e307c232ec3aa875308ce214451d808305b902a61a583d91362068c3c8893680ef25ec1b889910cca263400c8989021e1dd42f08f29069601dc49b87830a4602a44ac812f11ce26cc2da40a983ea092a03bc37113220d2c433812706ee256405d82b503ea1c74125800f0a96156c036845f1a360ae4289403b87820f0c155815b0fc500661b8897b132214bc332898d04f614e400c814b0b0e117c24e85bf04121b1412040198cca263400c803b12e1006629c80a904f601dc22f897b0cca2634297801906ae21744e688d104ca0424393838886af10041ab848e803319944c6897b07b200644bb40778cca2634297853d1a06162c5a28077015214e229ec6650a72263405483a084f719944c6897b0b0614f44a7801f12fa151c13d453d894219944c6852f0b061b1c13c45398cca2634087897a8a5f1b5c30e86651e2509ae30c826b0a92358a294c0cb019225a21f2c2a1190d09ae294826b07c914a630c8e23068218e2290c0111d210f161e083c3053e0f12135c52f0a42156413545218a4214a422f452f9c4614a62c1854904f514863b186191dd9147e00f897a81ab26ac06a451d800a1cec4b2451388f6094419640f981f22562286c4b71d85085e21583b3042d01de250807689cf14fc4c6443580a2190c21a839f08eb0f54021847488ef01445ef847704ee139c00742cb859615cc722404b80960c5c75c4507858a105a0dac1b5012106ce291853b15a21372097c889126223047b381b307c604ba166c669059913de278842f08dd06662158aab033113c61cf81f889df355c3f344e782ca0c5a270c55712b103d631680f489b703c40a844d7869a1d5c14542e985d21c620fdc1fb12b1134e1b08fc487df186c06f43db896e0f6a129c2c504a507e603981f9001d03be07789ee87a70f4c15883ee8893291475042af8c3a0aba1a4c2c105330d2c030424b856a18345f68448842f092c10b416d86921e2a095c3e307c20d2c4d3816d10a9037e4a68ee901bd045608a812a842735ec109428385060a62267c5dd056e197a264c4d30062362a19cc33912c500a6014896284a7094c4b142c99a3e258a13fc27f12c50876164821c837f0b240df411985920462260cbef12c512d63408962891f1afc4b144878b3e258a23fc4ef12c5096e12d896288f731744b144798be2258a23bc48f12c509b6136896288a7114c4b1447188f6258a100c2c90401038e16480e288c73f944b1406980d2258a230cecf12c5005600a896288ab188c4b142d185a2258a224ca5512c5110e6e78962849309244b144318862258a15ac2b512c511067a78962886f3d444b1442d98ae258a1f9cbd512c50fc65de896287d324944b143bb934a258a1d8cc9912c50ebe63e8962875b11fc4b143ab97e2258a1d4c2c917e50e9e5be8962874b2c744b1439394ce258a1c8c2c91501019e033896280cb01944b142b38566258a171c2e312c50ca6194896285730ae44b142b7856e258a1b4c2c90d450d9e16486a480db01b44b1434785920d1a176c2ed12c50bae175896280df01bc4b143658d36258a1adc69d12c50b9e173896285df0bbc4b143598d06258a1abc69512c50d263498962867f1a644b1425184a2258a121c24312c5093e127896286771da41e743398cd2299219bce9b1ca50cd603e81eb15450ac61588962866712dc4ff8fa7001d06ee0dd840e85cb08dc11f8c8880530b9437b81071efa24a40fe8a93008a00a40a6405b836a016a196c2e512c50c9e1cf81f907aa08540398b3d001d0c5e0a780af02a10c3e36c896286131cb459f85d2842f085c4b14303939a2874788879904ca0d6a17bcecd062e1f9a174c4a1070a18ca16cc25718e9090630f824084c309841c98b7e85ab1f540e742cd99aa258a161c68f12c509e6250827884a719041298bf6857f0abc28a85be854f0a9c59b81cb0a4e0a92157c4a10c610aa62a4855908bd0a9e1a58688854b26cc498885d10e627341a5875107da2aa44d88b1b0a6e203a145c6731a410a2625c899a8497092c4b142878ce63aec5da428590c22cda109cde304261d543668dbc85072b54140427b8942187c2db4279841216fa13ac35307da2c9a138c33b12c509be29d8d7084c7230409d8884844714ec1114227889a29e422580990a25088e0ed8a30843f1f541f9421d97e60afc1848350841726cc49889b080c70fb403142078ade35da0e7c1cf03c22002011c2470045080e3b28e9c83ff0dc40e6ce91129d06b61a6845505461d7c13d83c1035a1f5a0e0c01112e106fe39383250f163c5435041bb8e1610420dccc0917bd064613b8bde82d7181c29e41598a3e07042c840fb885a) (ReplayFast.packedGroup 6 0x172e0288d8518250a3e4c1828f12f5144e25085130c710a3e2e5848e849b3cdc3cf8e1f049a0a3a2e5c0110b950cf619e828d00fd172e124896b000f262c00389708b8f2b446054471868a11c22e0c09d01d703ac60545b187920ef4104807f0552170213cc07d04f116865cd845b0c69166e1de865e8ad315743c6454785f210b2197c33d051a0cbc0d0452b85f215a2264c4c9055d144e08085b684f315bc13c430f86820e142af830e878f063428941a3878e2b743eb40a787b200943ab834d076a14040d180a70ce203644ec8ec104fa21742958873101d147e2ae845b1e09145e32a8653087912161ad859a833b059c0ce82e385c60f3220ec27b0e3510262e386fe87af0d0420b415985f215d42bc839702b10f2e2b0806f03410d9e20e83d0861f0d14781830e86c307dc03f4071890a01c2194c40f08220ca435d433d85f20cf2146c2f905190d761d08586867b10241e8432f80ce01fa015c2eb05ce00ac038432b948a1ad2187c3a10ba20a4a185c27b0b050b4e2d0835d05a6176a182c06d01ee1cc41288e7905de0cb448b83590796117c054819e85270d1429c8578851b0ac41e742418016368c182828c832306440b24225864e070a08ccc110b95040629784810202117c3298119094215d42b785908203040408cc00d0cc9040628b85150a5e04044bf83970b05040628a852f0aea151c4be84df0a2a14bc37885430b7e08240804027937e0702006c26b1316187400686610a461284013896b02320e6431e82ab0a2e1464112897d0cea253c35884fb12ee25fc12086cb0d760cc4382830b07ae1cbc2be8ace823309ac30e811901c60916138840e8233120422f86530b65009e2d986530902117c2a3897d004e03fc379865304d60462013c4810ca6117c2a3897d0a2e09ac3798027129e04662f385c2804f194c22f86f10dde13ec4bf80270a861aec12040ff8a3e253a006c32f0dda1bcc13584810ca616c42f38293061a004422f85170a8e152c013834505020034005836102320d9c4e8811d01fd046612482130d760c3a013c65308be1bb4379826b0bce0a4c186829b0de20c043328633048a0cf4195830f06ce04646878027001d16c600881cd04b616c2197c011065e16cc2d8c971132225ea197c52f04d612042d885e70bba170c24085b10bba0cbc22f851504f1179e12b8367049d177600885b30425105e0fd84168b6319fc00886430b66084c2d884c88b67190c250861d148513260288c0b09921b4a109c213129d16c60f685b30b621aaa2e9c3a10af1139e15a85d109ce117a080c10112fd174623985cf87f6117a2e5c4451c6e11322dac7c303b9168e0f984168b4300944b544518ada041c228458d81ee172224fc0a914f50f6e33587790c5a168437241b58d5a24ac49988f7143a22cc4ce8cc7036a32720b7c16f093e0bb2168c1590b0d070e25b83db0c8a17340e180590b1905460b182d0808f011c07481508b3f24ac49b88670129166e03782ee8b2f15bc03f41c5881207122c9c0eb19e516465a28dea8ad3150c2bc417982f215a207fc17901fd040e0bc810280e305e4038417382f205ca0cbc19712b106760ce8958833f067c4ac419b833625622aec55d12b1156e2ad89588a97152c4ac41e583ca25620f3c1e712b1019e0338958832b06544ac406d80da2562074c0e912b103de07b895883ef07dc4ac41f183e225620f9c1f312b1158e2b1895881bb03744ac40e581ca2562075c0eb12b101be03789588ac315844ac45658aca25620b3c16712b1064e0c98958831b06344ac416382c625622c7c7930b2d16363c9859286031e4c180458b8f261b422c3c7b3131916163d4898c8b071eb44c645798f5626322bac7af131915be2c5898c8abf184c4c643bd877a26322acc6c91319155e2c6898c8a9f163c4c643c9879226322a1c6c5131914fe35e898c868b0d144c6453d8f4a263229cc7bd131914863da898c8a131ee44c643a187422632239c76d13190fee3b5898c872f1d144c6412b87f604aa1cac7170e190d0e36e86d485cb0e5c1ca4127876a049a115c23b05c908a6114822a86130edc4a0407986a601e208ac741022904b6392812c85fb0fd431340358ee200d2113c24f044d098618c8260823b095c08e40938682024a179c2fd05e5075e31f81d685b30d0c23942bd86e21482102c259040908ce17d877e84270b4c4bd41a58c820b620ccc309033104d61a58025000a08cc4cb8885110e27344d580d5073a323c4df40a78696009400283d90eae029c4428135080a34140d2887710da0e72053c75707b20d2c00289cd10e60af41ce80a715fd020e79b89b311122304498886310a20d2c012831b132e0b7465d83e30106084c0f145019e6e26cc498885d10e627341a5800507b21d5c1428aff13620e742848671101d0af603c8b79057904be09785ec85ff0bfc64544ef918213ba0afc54302bd13ce2c1898c898300944a7449d8abe1302247c97d08cf007c4a7445b8c2e26321f0c0d3018626d21cdc5c50bd617bc31584190c9d0afe0b2811b1545025650e8873069a001404a42258a5e128452282be82130894262871f0211097622d825c871301445fb837f981207ac4a2435789f206c2181c0550f3e39041ba407987b20e6a032c07908f6019412882ee85eb0e6c17a81ce825f26cc09742e98386)) (q (ReplayFast.packedGroup 6 0x143f8807903c221ac4e689ab110a0bdc79b40a189f2050c4bf409f81d20374007409982ce0a840cf806d159d023627c897f00a2085423a408587aa113404c8148808b126c01a403f92f600fc009c013038100fe4c5897b000e260c05289891cf2253c09d81c112d626441a58005036225f401f862b008a198433386770bca0dd442e88651366273441888891262355c6e288a9112236f441382f5080a0f6442a8977010a0be406d853b162a29da022c62b027625ac0e0894f011a01140d984190d2102364a78051027625ac0e08991131239e43c1892b126e24d44e6888f10ce239479b89bf046208fc11b809e807f06c44be813b12d600140e0834b1322253c05086670cee00fc291853b0a4e1ddc1a9889112ee0f64046888710d636f417a8404811b26ac43a8f37137e2bfc05185d8807f06c44be80a10cee199c09d896b038226444a780df125624dc49a89cd111e219c41988e51e6e26fc118823f046e00fc0ed812919b60f84095808d019d037e4c4864300a219dc333866112fa07041a58e79155237143be80df12ee115c3a787111136243406d81db030e08c411b85d9052a0f841328f0f110e21ac47c8dbd0dee044c185418786ea2c8c43284211062034c00d8a7681b70d4c2b080a908be14fc15c865f0e021cbc252833c819f02140c340a1827625ac0e08991129e262473c818f046208fc11b80450f0624ac49b8935139a223c43388e500a2190c4df809f852a00fc132822319b6030c37b812b135a0234466826f09ca140a022c13b12d608dc11f8231038226444a789890a7601144958937139a219c01f89be808b14ec56885231362037c4bb861b0a8e027c0078305054100fe09d896b000a07044c8894f131239e406d809f019e028413288d307b225dc2a3800f00da011418282ef052a07bc19e86f9007d06c609d896b000a07041a58991129e262473c824d053e199c33b85e30bca0dd445f885d1366036406289cd126213e46e280df136a205445b81b104ce18ba14fc62b0a6600140e0834b0f0624ac49b89cd10ce3cdc3cf9001046208dc3ed84f9102e06c413280510529093609d896b000a07041a58991129e262473c80510c860a7c3338677049a24ac49b89cd10ce3cdc3cf9001046208dc3ed829509f2205c13281b0849b14cc0e0824d1b8a1df406f885d1366115c388889b11ee22244868dbd09f20c2a17ac3ff05e90c2e002898912fe10ec21a86091c061ae214fc533000a0d2c0c78783046208fc11b892b126e0a544e6886704ca1e7c3ed881706ad02964a78983014a18b44bd813b12d6001c1a3813b12d619ac185813b12d619ac36b832f12fa0704310838f12ee0a7c280438f86a61584054835d851e117a197c1c10cd6364449b88670f3e223c7c08f370c3613ba052c97b027625ac1a38983000e25ec09d896b014a19ac185c53b0f0624dc09381c0814b253c4bd8983000e0cbc09d896b0cd6063c11b823f098a0294568898312f6001c335818f0462151c02883530a461e0c49b888f1f020c2c04f800f00da39421a9cad11ab60a82052c0a512ed0bde3cf83dd0c360bda197c13b12d60cbc1a3c3b503810cbe335813b12d625f46c8893311662cc449b8867111e063c3cf830b8c3613bc0e041158a0604542728b350922169a04cc0990951061e56e818685531cc459f42a38a42262201ac3bd00690a860f7832e853f08fc11b80a5800a0d343ab89b1125624dc439888f10ce34147c0837701b602940518cc083df07c419e41c98792174a0becf6912fd04861628416800f001c2af81210aea04fe208840f03de2ce2056c67906a61d5c06585410f0224ac49b893510e602b441983c10786072415082a3053e272c1e2880102fa106c3ea823d027e1f7a090c0070ade3024090429b8eaa1d4c210428f87420fec1de8578812f157c04b420985f2160a0f6c27b072e07ec2af85bf0b76125c2a581898b9e160a09dc249129d01f603e896a80270ee42ed4007800e168400940078382001c4bd838b129e084c2ed407d81f2118a003c9830022001a009c07d12f625f400f801112e2004c13589890dc2260c00f894f1e72023a009c07d12f625f44c1845b1736004c092c3970615004e00f894f0022147c124896b12e22644135898912fe023c2f6885d000a0d2c25685c50fc218b409d89cd022a26cc4448a6b00262024285857a802717b442e8005069612b42e287e10c5a04ec4e6811501ae26cc44488631166270443289db1062231c53588090fd61f9c45887f90026198c3368a3b0a5a14440c484e309a1004e31685c5095a00142f585e90c36106c089849309d2004c37b408f88b62e6c1d0808f0b0a16c41de81ed055216ea047c3a108b62e6c2b785b10af101f64bd897d08ce25f4147807d09be04944c18007800e1b6a03ec011131601f44c48f13094209e40358591060e0d1203ec97b130619e418d800712d625fc4b884ad0b82150436f892b126e24c446388f7111e23c4028838f00fa071c10488c312ee0be4047862b0c5a2a9c1ae408f93061b7c49988b3126223c418d86791756023c353858707421714183834280fb01444bf89710e821b5c33c8c0b062e172c5cf8eb9134601f41a3829105360994139862b165e1714727834317550e3e02887410ada15bc2e581c70b5628c4203838f09d210e422682df088d) (ReplayFast.packedGroup 6 0x37e02580071306000c0048045131219ac6c8893111e21fb449588f701ae232c11b823f04620d343ab853b058a2fdc31588c5010e17141ca88ba808b14e402240dd8a861bfa06dc97d019f07cc2e340a3800600244a780a183e63a82043c21517ed015e1d08325077a0d42025c98b0006002428483f2807f13fc4a7402d8a12262a001c03f000600b40038057009600444a784ff12fa253c27e897f1d5e191403985570b9a136410d842502f1012e0018009005a012c4be80f30119015e001800700ae01a2001c96b007e000c0508983000e262c00881c1039a021a050c983047600b41d08009000e262c0e0834b014225dc17c8293131207a449b886701320dea050c53b0cf208ec77880998176023602882151816381c6048190810f14ec1a58af2800700fc4c1896b04760024003898b0cf2015c042894f10c626cc42889c1126226c43bd8ee91c3e095427f800280af00240f9804b0037171c4be40038e2225dc45485ef00ae212c4c484210006006c16e82db062a0ab201fc03f129e001c27f897d09fa3abc4bf802d00122e6c28483a1051e160c4de85570f1213ac22f403f801200b4025897d173614241d08051064e00fc0e4858302ca0ba403f404b805a08540288009000e131427c897f07aa3b7c1c4402d809600b40038069929e017e1168f8880af0d0429c82f900ae104c392890303ee0f3c0ac836705760ea2025c983005a0024003804b00d201764b5823b0b8a262c4a780850cf214ec0ea80c910ca218c4d98831138224c40c58f890bde1e0402e805f098a0a6a034c96b047601a44c48e9311ea219c042c96b038200440e68bb480d325ac11d8341129e07044c58011039a19e45da89b3126213f44bf83970bbe015e29c82f90a56104c2c181bd06c1012e0168007130625ac025898903820d2c00881cd1641012e0438040808b103c2a28410807f03b40fe804a80170e5c5cd850900163022016c983008a2624003800902661b840768971007e014411d8e93069623d4478886712620dec0f480bb01ae262c4be85091736302c33e8e0702ca26f42ac802c808b002429c865a807f01140f9803f1312262c36d823b181a03d2022c1f30a12104201fc3410a721052004c97b0012004e009894e8017153c2c140099ffa25ac012894f007e00240038983008a262c00581c0808b25ac11d81db03820ed479b89b311122e54022897d010e2622022c96b008a07041da834b09f225fc21a8989063635ba022c1c112d6035c29a823b000a076c1da8f391e6e2624151885d10ca26cc27c89cd106222244bf83fd0316017402b804512ee2acc03c815502ae0c4c5994045872e2e6c295808d0b0500fe09c897b12d600944a78983001225ac01f8b9b000e011429080690ac62b443c48a7b1c4501a64bd81c1076a100442e89cd00d2234c083852117363efc4bf8397010a150c29f8a89011a2f6c646408d8a42155c2a78e2305b201fa042c521173615e2034c52107b225dc034853f00fb2a247aa406997361dd42bc872502b2263a022c1c112f600244c4831b000e260c337896b047600fc5cd8355076a3ce420083d90742217443189b312ee2734428888900a2085416b82dd1f02102c14e805309de071c19d83cd10820dac119809f0dee06840838565151202141de82d0807f0024003898312f6262c0e080110cf2002c01f80ff129e084c4be82d303be03e4022838712ed01161ec87570b29010e17c816307a100fe4c18007001225ec4c581c11ffa002e4b5899108020d2c4d98af3111224c429b85271c3e2c12004c03f001226242908b9b001500b62bc8575072e1cd2005c16d131100260e0897b001213044b5824f02760b4c1c0400992f6001c00481db007e2e6c4c18133049225ac1da834b001618b4131802d12fa01a409388e911ea010c3c78523008a25dc7ab83d9110a221c31487f1139a26ac1338f3706ee08fc06189ad119a0452022c78f137a153424e842d05720fa419d82a9001d010e4c1862d0b8a1984230878702b900b61a583b503b614d406b8c6b0bda35bc1ec83e310ca218c18f883113b627041fe88c510021fec534841f0a1e1342005c24912d60d2c4bd83b5000e00240ed803f17360e84005897d005a1e3c4de8325077a01144bb83d90fe209941938468805b001c124896b06960ed4230802d04da25dc7ab8887135611b41bb402d82360162005c24912d613e46b7897f062213c41ea846f04a200b4021846105dd00264bd8009004a007c169807d12f90026046894f007e2e6c00485630f1e2b4402c84608013164c4c1803f12f6001c5cd897d12d60024544878f15120ed4316826306b6117c00589770146099c7df897f097a155c04c839717f502661ec8ec10c52036406282d48017151c04f809880132e6c24d878f0936001c2c9896b014225dc1ec8fbf12fe0e5c39f8b9b0f16033c04f805108ba0e2c004800b001d033e24d834b076a2e6c12184b5099e0adc188847b0a7a0bb420181e503260fdc442400b89f225fc08f8c21029206f40f8819508f601fc15982ea801301442c98009001603a4036825106de05bc177873308f6130c0f281228143151c050800f014b0db40a840a180da09441d3408d807e02345cd85630f1e11844a784b9058d02364bd813b12d6123c4be83a1000e02340038325077a0282051c3d9076a))) (q (q (ReplayFast.packedGroup 6 0xe401080030ea2006c4c18869126223c433786ad0b8a18b469284b11a4617a411e831d02c100e60e0801700ee000c3a8801b130621a40668021845a01dc0e0801100061d4400d898310d224dc433800112f625ac04c834b00e9005e042807712fa150400187510036260c4348937106600044bd81c100220184032896b01820854063894f019613ec4bf807307aa04b400b8977004230242c48465094e28441d483cc804300044bd86c1073e10340e385ad030a13b40a9872907a1005e065854100061d4400d898310d224dc419892b10e624c41f681d1015a005c11e841f00720082063c215148a01440778317001e268c32640c180061cec3a8801b130621a44958a1d0b8a34942588c9d018208d411e831d043d01961a5806480c307044be807700061d4400d898310d224dc43384f9019a25fc27f806103f2253a03bc077045a01dc4c58003000225ec0b5896b0022070400180c701be04cc070c4fd038625fa06fc1c112d6031c10a80030696260c11d8011000225ec4a78051064e02344bf80bb01c203c408d837b072209cc42e8c09041a28740f5899f1cd6053c4bb8b2b0799031e001801b0696260c5418ff71d262c84248848b062a23b447b8a1d1ca60e346bf40778006262c000897b12fa01dc1b886e109fe1c0a03bc97d0382262c042801b130625ac11d834b01ae0dec43189c11d2601dc001800112f6181c10a801b0dae031c4a784fb12fe06fc09f843c818f00044bd860703750266001898312d6073414c40858272000c000897b013207ec00d80c70ea2260c434893710ce25ac11d81c10a0a021204cc099018e000c000897b038202f4116801b0006260c1a4896a819b000c39d8933116624c4478892b143a23dc00d8751130619bc35685c50c5a3964663899d0dce1b9410382ca80c30f544c1896b0476021410a8060818f000c000897b1316031c30381fb0199033e21e8517069e0c342c540cd882225ea063c139013213147c8896b098a000c000897b0036260c0e08011069602f409982c1164213f4004c97f00122bba05ec0cf129d026609c80779f12026410a80768133260c4b5823b000a000c00d866f15061ab472a8ff70922122c476831511ee28745d482071afe022421d8571018e0fd40e040899132227444888090eb215cc66340779e7e01a61ea894f00c3000c000897b0712014476f401b80362622014c61d03f600a200dc01b0dfa1994001405f87aa28744e683ed045e2c6c03b845080bb25f427e813c8037006c0348989000600044bd801b06820174116897c80bb13e44bf864300a2170c56a89a3173e1cf200dc00300be260c4b581c100220d2c00d81cd00c1006e02e896b0036017c00181c1069600044bd898904b6000c000897b130638d449b886700eb0264744405d930625ac00d805f00061d440e0834b00ca25f400889890cf21dd411d8005000225ec2e2807500ba253c04281cd0c3a032442e886510c616cc04988f7143a1f8440e89c10d4e194c08080e309560e6c4978719178e10e418386d3038e1844172814080eb096c4c185c512d6000c3a8834b00ca25f41a086790476001471a853b011224ac49b8931126a18ac4e688f710ce23c447280510b3a3a242f7839104ca02ec20c8b3d09b605342278439038e041c24486110f2a0e8a032c67901ae29c44ee8e8880bf262c001800112f6012c4c5898904d6000c000897b007e1f0c0dd404b931216d44be402989c21c6200dc003000225ec00d89890a5e0f5a00dc96b0052262c00181c1069600044bd8011130608ec0028061155e073449b81f310ce3a2400d80bb00061d444c186790a66132c2e2808c8053000c000897b13120d0413587c30b460774020400992fe3abc2e64007872e11cc2ab85828007000c004805f000d000e0048003027500264b580290096000c0048007130601d429d80650cd61e0c49b886706120702032c011057a03240ea853b131225c40e9853910ba21944d98831126213f40c2897f02a60e5c05e897705f210b4164852b07a2160c0de836d0aae01fc007882900c902f606481d50a7606140028757017a1ac40ad815f0cc2199c23887dd0b8a05dc27f8806817f06341e640a381ee003a03ac003001200a40258007130601d44bb85471d42079c0fb807f067a0ac41b683cd078e003a03ac075131219ac1fc8757136224ac49b8933126a273443988671166239475081c703ce07dc1dd807f00220704178834d000a074c7488ccf017e03341ba8231046e36cc24880a30c5618b438940a381220bfc0d140758a720912014c0a312d6253c06f8009008a1b5c025877500060024162802912ee0be42168ea10e3e07f40b281eb12fa0a34158873106da0f341d681730d3e00aa014c0090006001c025898312fa03cc4be81c1069a0b1429d866b0f0624c44788937106624ac4e6800500a203e40e380f501da0b1472c8231052209941be8029065a0dcc03a40f980a207043ab82c50a7619ac3c1893111e224dc419892b11ee27341fc8c0b029e02ec08d810704860e9404382650b8a183c30583a3133a10e41a183eb175a0c840ec891c81eb08540c840f38012000c16289830c5a021c04680e98486046a022c0451311037e4a780d70096001c29d87750006002406f897708fe14e47948ea10f06071c0b28937056220cc1e6815307f9) (ReplayFast.packedGroup 6 0x25ac0648003030624e40e9400192d60edc014800903aa260c00b80030cca00e4025862d0d5a0b1400084df007a217443188f7143a22cc5d482070876226c66580910ae60fd408682fd036d00f625b8769001225ac06483b70266005c5d88231088626f45778fa702e203f201bc22d12d600244c589830052000c71a893710ce0c244a7892b143a21cc49a834b0a7614743a880310b8a246c0008039002e013c4bb83ed021609d46518183193a0f0c5d386b302ae200c40380370fea215c72b87dd01a605ec0c0803d064612343ff404f80a2000c3328017058a00a4207858f0c86167413f8ad506fa003c1e680b514c100c64b88031129e000c3328017011a03a40434031805229bc116896b005204cc00180310386262a018c003001200a471a892b126e28744338309129e00c44bb8e6b064e25fa018c0030cca005c136811b011900260018665002225c402780530062005c0388069012a01743308003005208b4160896b0012000c1f6834d0052260c65086c312861244433887105c204da004c01700a600c40388003009e01a4014822d058234442b181330072002202fc05f12fd02560018029045a0b044c1862d12e23444112897e80bb00a4029804f002e00c42b180390f1e2b8416284850486022402e40718ac625dc3b48145085a1184044816705c6067a034c029002e006c4c485630761014e008898b12e200a40018983002e013c018822d12d60fe41db805300d2262404a8271010a022405081e703ee01c403f88290562059c1e640a184e201bc050835905720bac0c983cc80d3000c35689830c5a19ac2e280290ea2005c0da877907b6244450e8599198d014e0278017006208b44b583b70052000c4c180691312014c04ac97707da0a9c0e58527054a0254108892b07dd014e138845304da022402980a180de0f2c054845e813313f40144069802e0b1401486d700d2000a038c1e703ee0eec03f82b1017e0baa029c1e703ee0f4c03f404f805202f400d403b885a027c0374039898a00c600d8029805225f4001800112f602e401c8031000600044bd80170ea2070400882c5039a028c22080bb0076013c2a089770f0224ac49b8873106609d414e822700a6062c0e3840c807700e401880110272073201cc017007100c600b80310073000c000844912f500c60e080710eea00a400b8003000225ec01d80990142187479487370e760e2c4a78751130600e40be87791256287401885c50c5a06d2018c017000600a4000897b058a02140fd821507aa00c403785af023100e600b803b000600044bd80a1058a021404c80ab12d60d2c03887750c3a3ca439b873b0716253c3a881fb1306148c03784fb099a131c4bf803911da3de400b8003042a173439684bf019e10dc00740398006260c50e87e10b8a00c61ea839f1b1a1cb425f80390062003a055c1fb06be3fd4037855b0a96117c0a88e3c814301c43ba8003000225ec04c861d1e52253c4bb80a112d6034410540a1807604e2037c1a1033601bc036816302ce117c032800e8133000c000897b007607ec00b850680e3005c001800112f600ec4c586070aba0eba01dc1c1013200ec027c017009e35744b5404f929e000c3a8800112f602841848989136624c45388661012500ee4bb898301321504027896b01ae2764358885d0cce19dc439803b0381013e2a080030eba00044bd8017049e070416280a30f0224ac4e688731e2209d4132829d0726089c1738049009e01c2051c003000225ec00b89830cd61cdc1f9403b869a000c3ae801707da092c13a82fb007502664c58003000225ec30380170651021e16280868123005c00189830b8a1ab44ce80908077086401d40658ee210b201bcbe902ae08aa014c029000600dc3328051002e000c4c18a451816026408d8065074a099405540378006199401480170006260c4a781c1002208b44b58e91013219ac05084e103f600dc4bb89b107da167a01bc2c5006d02864c180030c8e0c2204cc98b0c0e15541d74037810a00dc044c0e50145021621683ab0ee61dc4037845e806f06840cd806d02c6003a014c0030cca26240148a45099100a64c4861d002e39e40e08011129e08b44b58e910696128401486430126144c06481011052052c38c8581038e25fc1838111089a00dc40c401b80360102039c07f00c30ac41e6401b80060184000897d12f6005c16287750006006c36b80698b1e103a00dc051002e09244b581c1069614cc4bd82c50006260c4c4859d0c86170c1108c2f04fe05d40078937062e219c00d81f280cb09cc1d2406192fa04cc27c8061042a01a44bf406189f2000c0008017049225ac03980d70a6a000c000897b00e6019400b8061011202144bf408981da005c1628003130608c439c826506fa394c173832d11fe23dc33080531066244458585a5031502160288003000225ec039801700c21ab4032824912d6001403a86610382262c03b89770ed2021419a8577029a01fc08f82b1079a1e3c28c8172810b0b1421b8171020501de5f48939030501d64c185c500061ab472a8f0911da23c447b8a1d122a2ea47018207161610ec2458491011101ce4bd80170141019600b8061130618ac31682c504fe11da030c989131609c43e1840e807308541ea8073087e112c25f80218092003a00dc0d706f5005e00b84c500ee)) (q (ReplayFast.packedGroup 6 0x5c4be801f12e2262c0128047129e0e840698215024610f402b822912c2003a012c01712fa00ac4bd801f129e021c04e80eb010e005c4be802b12f6007c4a7809d005e262c016809513120e844b8896b1322000c4bb82f9006a117c2ad803b0ce60c6c06a8083110e244c11c81350066102c1f181e3004a02040488eac806b00b4015897b131625c404380951312005c4be896b000625dc17c8991005e007c1d083bd006a19cc18d80d50106221c11c81350066102c1f181e30b0e00940408596806b00b40958034808f25ac4c8812e805f00b4239801712fa00ac4bd801f1316021c04a8989074225c40698215008e25ac4c8812f005d011e22e84590276343c1b480b8805f021c00b897d005625ec00f894f005a13cc04e854b0b72128c22e8459131602544c4897112d62644001897702ce247c398833d0ce60da403e80828057021c016802f008e021c02f802d0742005c0698215019a031c2b5802b09020172066c55f08e613cc2c14047810e011c02f40c7805a021c2af8631092e0d7202fc1cd129e25ac0168971010e034c10a805f083a07b443589ab0611017e00b817d129d00b604386650e0600b410a8072805b00b44c580cd0ea219944c5808700be2914063804680bf25c44b5801712fa253c02f86730ef62774312405f825604f2016c98b12e225ac1a587510e76199400b897d010e033c0a7894f039a13d42a5802d12ee334c27d805f10b9033e22e8459019a1b5c4b5801712fa262c3328971010e19cc1b48b2d018224dc4338625129e29140238051017e051a016c97112d60d2c00b897d029e073427a802d0279033633289890682021c39b801712fa128431c825b0202052c4a786b718b1032e2a480a0818f005c06980f300a2302c05fc3170205029e30381130ad100be017821501a600c403d847d012a157c1f9828f06d102561a282b5094202fc08584e681231a9c0b2408d8abe0482023c1fb00a20c5c023800f00ea15fa03ec231019901be08a807c80cf01bc0468519032e01b40338acf067902360728566810f005c4be84f909fe25fc053894e80e702446798a7d06c6026400740538056014a012c3a107920092038c6731b2100be01880cc805b059c0ce81f703ce01ca012c27701bd005e0048011005e005c4c58087004a00b40388105014101c60898215019e04fc1d080d301a22d9410e8070810f005c4c5802f074225ac08980d3042a023401880cd018e021c49784b91a1e055a038c11301a63b542cd845e80870db4021402f82de00bc0b780e1129d00be08c811101c6021c22f40178eea032c017816d002e05bc012855f051e034c03a8071042a0c3c2e48095040203da017c971002e00bc012c94f004a25ea017c017069607fc0b783a101a6032c11880e9017600bc0848379136624c40aa8075011217240f482150e6626240b085d081d308c44a781ff0742034c0aa8bb5136624c40b884fd03d225fc4c4838502c20d1429c80e90ba2155c2c2417182aa08c41a581ff0742034c08e84bb093e03a44c484d7051625dc3a78ff081d3034c0a580e882df00244c5801703fe032c1188971176a26cc4988cf5023105b60aa80ca82af055c007416580fe15bc2c34001848200020b1c5510001029e27b80008007000c053416184ba000200cc0190001057e155800082bb1c3c000415b8a1a00020acc2170001055e269800082ab22040004153851200020a8c20f0001053e129800082970e64000414387e200020a0c33f000104fe19c8000827b11e4000413788620002096c1a5000104ae257800082530b3400041279d860002091c2610001026e04d8000823b38c400040238046000208dc11d000104663248000822b080c00041138cd20002088c3b300010436375800082170bcc00040ff83ae000207cc0030fa103de4cd800081eb121c00040f38afa0002078c1a7000103be5a1800081d3097c00040e58c0a0002071c4330001037e241800081a70c6400040d187ce0002067c4b300010336211800081970f7c00040c99f260002063c495000103061028000817f12640004015802a000205ec455000102e62148000816f292400040b59b3a0002056cf45000102ae74f800081472d0400040a19c4a000204cce8f00010256587800081232e84000408d96aa0002043c685000101ee2fd800080eb091c000407184b20002034c42f000101961b2800080bb17dc00040598bf20002029c5ff0001013e2eb800080971754000403d8586000201cc63f000100de34580008063095c000402b884e0002014c42b0001006e3208000802f25ac32580008013066400040038bc200060088029003625c4000894f000619940188017006e00e402586ad045a25ac162834b1306171428e800900a200f44bb875d07da060c19b8943127a099443c88ef10721ce41d28275095608c408d829d1caa15dc1d68661005500f600b8003045a00c428e8769093a00f4216811b016e01641f4403d802e000c3328769093a06ec01c804b058a002426f803d11da013c4de878705720194015807b057d013e25b80170006199402882c513060ccc0a284d515aa198416f403d930618b400186ad0052199400b82c511ee28745d48e53040e10ec132889b0e72332c1188074800300c40018665006e00e402586ad045a147404c897f007a00044bb403d8012) (q (ReplayFast.packedGroup 6 0x122c3b083e4801b001c0068a890f0e008a006c00702261e3c05081670041002e0008003028225ac4b8834b13220554005805900260c444bb802d018205142218acf1859002e0aa81291512006c00a4009800e000c1518113131200dc3c540038002001c4b8899112d6262c006801700c2018c001897700120c6c339805d0106221c4358913046223044cb840b07c6014c026800b0dd2020401586f70072041c0188065009e06bc03f856f0389002600382f900c6151c004854b0ab6117c0528143004e003a00bc00d000e00744c4400d92e2005c000898b003225ac4c8806100190066000896b0696264402e8019110e24dc7c08d571182219c02f87e6801b001c00d898b02aa00bc4bb854700ca0034034872f06da007c007402f800200f44c8896b155209f414283d9125600cc4e688d1006a010c07c4017931626244b8802f0176005c01dc03f12fd00be000803d132225ac78789bf110e26cc0238931083237143be8783017a1d4c33d8b04802f262401c802f009201045a2811d002d002601d8008801b0034033406983de0022032c09f0011006603880188007000c00c4063813a0022030c12f0031017e181801880bb035400c40599ade006202ac0550031005e2e180088017002c098801680af1e7c00c40538016022a028cffd0011013600581e28097149400c40499c0e0022023c7e90031011613480168087099c00b4041823e002201fc4f9003100f62998018807301440044035818a0062019c0d9003100c60a48008805f0534004402b8c06005a014c00b022d009e03680f508bd008e025801b0146016403a804302fd00862ab84bd123d007600482b504f200745a281010c7100760048017056a128403585b704f60c1a00cc00d12f9004e00b834b03b60f647ab87f1110e099c4d58375137e007406180f8801b005c0788008801704cc004c013000300044bd40078cca00060048ffd001203b400b80090016291400680070002029a005c0091ffa00240768021003225f4004846b002e014400d80070a12044c1cb800b17be0a0c1868578804325ac00c8f3f002e0024028801b00421ab44b8801912fa001c08984df071200d4118811d03e607ac08f80d70066053403b837d016202cc08740218012262400b8039000e00dc3e18051068210242ce4019802e03c4004c00700121c0a006c16b000d00260208007009a05444de80b4800f262c0038009012e002400c8383049200a400640198012006400b80f1001100660768017000e2914010800180360002006c017000e262439b8019001a0c1a000c0511816000405f4019800e008415784a10072304419585150ad50026004897d129e316400c8023000e157c0928727025a1742011c0190046009c014c017038205740318976804f093c298801b00e5008e00c800700462622006c03909421b2c1988707001a1adc0a54023802e03fc05685b3061a0c0200cc009000e008400c894f12fa14a42a080231312009c00881cc804f25f44b58c590abe09ec1cb820912ee1ac40928673005a1742011c009129e25f400380190abe128401c84fb12fe09ec36586510b6e040401740198012008400c894f0a5200c200cc009004215044be4009845a005c00c83070042008c00480070aa6157c0888029003611142d4857508be194c0554023802e006418380210ea20024291877d126e219c01180b70092172409380bb0055002607b80c90e5a12ec0044019800e12dc0ad8019004e02d4291803d02b5006625b80190222157c13d8397031100f605d8031985e24dc433802b929e00440e9400981e603f2003c007005625fc0048fbe8057262c003802b0042001c004897d12d6035c00d814f07120704118834b06f626cc4988e3503d20112015c05106fe046a003c04d131601040158006804f03ec013402b896e03ec0ad802781ce058c018810c800f0044020815b017602d401481cd004214ec00d8007004e02644c4839701fa02bc506851b02f200b4072816912d608c4623402782b602ec0e68021004e25aa003c01b02b602ec05a81cd00420d044b580270a72001c0d48178804f38d449b8867004d0086015802103f6262c01e855f082100f60a7801703f6070400880350036014412d8c1309be0c5c4c48b2b023a018c14b897706fa0f32010c1390056262c4a7802112d6070401e89890ce600fc4be8625136624c459681ed02f900fe27080c90046022201ec1fb02be14bc2508093001a052c2de858102f900864b5894f007e19d400b803d13120704008808d076e0084356897718ca060a01fc02909c2056426e858d09a900f601e8092805700ac06d81f309f200d6028801b12fe0c5c08e83888067006c0dc402f8662037403f402b807e00aa010c01b058a05540168085002a117c3b9816700c2005c00d82810d5e0a541678020805700ac4be402d82aa006c0328052805708b4008898b039a00ac00d802912d600b401780ef131100be01181c1011200b4064804b0a4604341188286805b008c04481f5019100ae00d8155026e005422f80a902a5005e0088016804b044c3c580cb0135007e034825100f5005e00b808712fa0094381897b003e253c0438025005a023a012c02f1316021c0168095005625ec00b897d004a26244b8804701a604b2017c02d005e117c1de85d1010e02544c4802b12f6) (ReplayFast.packedGroup 2 0x510022001c001800108b60092000c03b000200244b5897106962644005831b00b2000c26f800512ee00340374005800200244b5897106962644005831b00b200141ec8997110a221c44689cd10e626ac4728079073a015c02a8043008a26b43ea81ad1026073c025802900b606ac2d383c3077e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487118 : (runProg 6 (evenMask 217) (s2487118,get4 s2487118 0) p2487118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h94 h95 h100 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2487118 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R u1 Z5 1),(R u1 Z5 1)⟩,Z803,(R Z1627 u30 30),Z2594⟩,⟨⟨Z334,Z3612,Z334,Z334⟩,(R Z969 u67 67),(R u101 Z1939 101),Z2781⟩,⟨⟨Z489,Z3795,Z489,Z489⟩,(R u7 Z1148 7),(R (R u44 (R Z2244 u36 36) 44) u60 60),Z2908⟩,⟨⟨Z657,(R (R Z4150 u60 60) u124 124),Z657,Z657⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2409,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨Z61,Z3443,Z61,Z61⟩,(R u65 Z840 65),(R (R Z1734 u33 33) u36 36),Z2641⟩,⟨⟨(R u1 Z389 1),Z3663,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1028,(R u100 Z2054 100),Z2802⟩,⟨⟨Z525,Z3841,Z525,Z525⟩,(R Z1203 u20 20),Z2325,(R u121 Z2936 121)⟩,⟨(R Z704 u94 94),Z1366,(R u44 Z2446 44),Z3237⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3501,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z887 u20 20),(R u100 Z1845 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z444,Z3712,Z444,Z444⟩,(R Z1072 u69 69),(R u121 Z2109 121),Z2837⟩,⟨⟨Z567,Z3884,Z567,Z567⟩,(R u84 Z1226 84),Z2348,(R u57 Z3015 57)⟩,⟨(R u71 Z746 71),(R Z1469 u30 30),(R Z2487 u108 108),Z3304⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3566,(R Z269 u5 5),(R Z269 u5 5)⟩,Z910,Z1905,Z2753⟩,⟨⟨Z470,Z3757,Z470,Z470⟩,Z1109,(R u44 Z2172 44),Z2869⟩,⟨⟨Z628,Z4013,Z628,Z628⟩,(R u121 Z1270 121),Z2373,(R u57 Z3124 57)⟩,⟨Z778,Z1558,Z2541,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,(R Z1631 u64 64),Z2615⟩,⟨⟨(R u7 Z342 7),Z3616,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1002 84),Z2011,Z2788⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,(R u71 Z1167 71),(R u37 Z2285 37),(R u57 Z2919 57)⟩,⟨⟨(R Z677 u30 30),(R (R Z4162 u60 60) u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2415,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z851 65),(R u100 Z1751 100),Z2646⟩,⟨⟨(R u1 Z402 1),Z3670,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1044 u5 5),(R Z2061 u103 103),Z2807⟩,⟨⟨Z535,Z3868,Z535,Z535⟩,Z1210,Z2333,(R u121 Z2940 121)⟩,⟨(R u7 Z714 7),(R (R Z1388 u92 92) u95 95),Z2463,Z3258⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3524,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z895,(R u100 Z1867 100),(R u37 Z2706 37)⟩,⟨⟨Z452,Z3726,Z452,Z452⟩,Z1076,Z2124,Z2847⟩,⟨⟨(R Z594 u108 108),Z3943,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1235,Z2358,(R u121 Z3039 121)⟩,⟨Z759,Z1473,(R u57 Z2497 57),(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z288,Z3572,Z288,Z288⟩,Z935,(R u37 Z1911 37),Z2762⟩,⟨⟨Z477,Z3764,Z477,Z477⟩,Z1125,Z2196,(R Z2883 u64 64)⟩,⟨⟨Z637,Z4025,Z637,Z637⟩,(R u121 Z1277 121),Z2379,(R u121 Z3138 121)⟩,⟨Z788,Z1563,(R Z2562 u58 58),Z3333⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,(R u1 Z814 1),(R (R (R Z1655 u92 92) u94 94) u95 95),Z2620⟩,⟨⟨(R u71 Z362 71),Z3620,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u84 Z1017 84) u92 92),Z2031,Z2793⟩,⟨⟨Z503,Z3826,Z503,Z503⟩,Z1182,(R u37 Z2296 37),(R u57 Z2923 57)⟩,⟨Z683,Z1348,(R Z2430 u103 103),(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,Z864,Z1755,Z2674⟩,⟨⟨(R u65 Z418 65),Z3696,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1051,(R u57 Z2074 57),Z2815⟩,⟨⟨(R Z545 u67 67),Z3876,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1217,Z2340,(R u121 Z2944 121)⟩,⟨(R u7 Z722 7),(R (R Z1392 u92 92) u95 95),Z2476,(R Z3262 u95 95)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3531,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u84 Z902 84),(R u37 Z1875 37),Z2722⟩,⟨⟨Z456,Z3739,Z456,Z456⟩,Z1083,(R Z2142 u58 58),(R Z2856 u103 103)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z3958,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u57 Z1245 57),Z2365,(R u57 Z3106 57)⟩,⟨Z769,(R (R Z1496 u94 94) u95 95),(R Z2511 u33 33),Z3317⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3579,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z945 84),(R u37 Z1915 37),Z2767⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,Z1129,(R Z2219 u108 108),Z2888⟩,⟨⟨(R Z646 u69 69),(R (R Z4047 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1288,Z2388,(R u121 Z3149 121)⟩,⟨Z795,Z1569,(R Z2567 u58 58),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3433,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z823 1),Z1712,Z2633⟩,⟨⟨(R u71 Z369 71),Z3644,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u84 Z1021 84) u92 92),(R u100 Z2049 100),Z2797⟩,⟨⟨(R Z519 u3 3),Z3830,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1196,(R u101 Z2311 101),(R u57 Z2927 57)⟩,⟨Z700,Z1362,(R u44 Z2436 44),(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z152,Z3477,Z152,Z152⟩,Z881,Z1765,(R u84 Z2680 84)⟩,⟨⟨Z436,Z3706,Z436,Z436⟩,Z1058,(R u121 Z2096 121),(R Z2830 u39 39)⟩,⟨⟨(R u44 Z555 44),Z3880,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1222,Z2344,(R u57 Z3011 57)⟩,⟨(R u71 Z733 71),Z1400,(R Z2483 u108 108),Z3294⟩⟩,⟨⟨⟨Z262,Z3550,Z262,Z262⟩,(R u84 Z906 84),(R u101 Z1891 101),(R u101 Z2740 101)⟩,⟨⟨Z460,Z3753,Z460,Z460⟩,(R Z1100 u30 30),(R (R Z2167 u108 108) u122 122),Z2862⟩,⟨⟨Z606,(R (R Z3977 u60 60) u124 124),Z606,Z606⟩,(R u57 Z1253 57),Z2369,(R u57 Z3116 57)⟩,⟨Z773,Z1554,(R u121 Z2525 121),Z3322⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3596,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z952 84),(R u101 Z1934 101),Z2771⟩,⟨⟨Z485,Z3786,Z485,Z485⟩,(R u7 Z1139 7),(R u44 Z2224 44),Z2897⟩,⟨⟨Z652,Z4075,Z652,Z652⟩,(R Z1312 u58 58),(R Z2404 u39 39),(R (R Z3179 u58 58) u64 64)⟩,⟨Z799,Z1606,(R Z2589 u122 122),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,(R (R Z1628 u30 30) u64 64),Z2601⟩,⟨⟨(R u7 Z336 7),Z3613,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z997 84),(R u101 Z1940 101),Z2783⟩,⟨⟨Z491,Z3801,Z491,Z491⟩,(R u71 Z1158 71),(R (R u44 (R Z2247 u36 36) 44) u60 60),Z2909⟩,⟨⟨(R Z673 u30 30),(R (R Z4155 u60 60) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2411,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z843 65),(R (R Z1735 u33 33) u36 36),Z2642⟩,⟨⟨(R u1 Z392 1),Z3665,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1032,(R u100 Z2055 100),Z2803⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,(R Z1204 u20 20),Z2329,(R u121 Z2937 121)⟩,⟨(R u7 Z707 7),Z1367,(R u44 Z2448 44),Z3239⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3503,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u84 Z891 84),(R u100 Z1848 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨Z446,Z3713,Z446,Z446⟩,(R Z1073 u69 69),(R Z2112 u97 97),Z2839⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,(R u84 Z1227 84),Z2349,(R u121 Z3036 121)⟩,⟨(R u71 Z749 71),(R Z1470 u30 30),Z2488,Z3305⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3568,(R Z270 u5 5),(R Z270 u5 5)⟩,Z915,(R u37 Z1906 37),Z2754⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,Z1112,(R u44 Z2175 44),Z2875⟩,⟨⟨Z631,(R (R Z4014 u60 60) u124 124),Z631,Z631⟩,(R u121 Z1271 121),Z2374,(R u121 Z3132 121)⟩,⟨Z780,Z1559,Z2553,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,(R (R Z1632 u30 30) u64 64),Z2616⟩,⟨⟨(R u7 Z343 7),Z3617,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1003 84),Z2025,Z2790⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,(R u71 Z1171 71),(R u37 Z2290 37),(R u57 Z2920 57)⟩,⟨⟨(R Z678 u30 30),(R (R Z4165 u60 60) u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1341,Z2418,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z853 65),(R u100 Z1752 100),Z2647⟩,⟨⟨(R u1 Z404 1),Z3677,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1046 u5 5),Z2064,Z2808⟩,⟨⟨Z538,Z3873,Z538,Z538⟩,Z1212,Z2335,(R u121 Z2941 121)⟩,⟨(R u7 Z716 7),(R (R Z1389 u92 92) u95 95),Z2470,(R Z3259 u95 95)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3525,(R u84 Z184 84),(R u84 Z184 84)⟩,Z897,(R (R u100 Z1868 100) u108 108),(R u37 Z2710 37)⟩,⟨⟨Z453,Z3727,Z453,Z453⟩,Z1077,Z2126,Z2850⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z3944,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u57 Z1239 57),Z2359,(R u121 Z3040 121)⟩,⟨Z761,Z1490,(R u57 Z2499 57),(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z289,Z3574,Z289,Z289⟩,(R (R Z938 u3 3) u20 20),(R u37 Z1912 37),Z2764⟩,⟨⟨Z478,Z3774,Z478,Z478⟩,(R Z1126 u94 94),Z2214,(R Z2885 u64 64)⟩,⟨⟨Z638,(R (R Z4031 u60 60) u124 124),Z638,Z638⟩,(R u121 Z1279 121),Z2380,(R u121 Z3142 121)⟩,⟨Z790,Z1565,(R Z2563 u58 58),Z3336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3424,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z817 1),(R (R Z1656 u94 94) u95 95),Z2621⟩,⟨⟨(R u71 Z365 71),Z3632,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u84 Z1018 84) u92 92),(R (R Z2033 u36 36) u39 39),Z2794⟩,⟨⟨Z509,Z3827,Z509,Z509⟩,Z1184,Z2299,(R u57 Z2924 57)⟩,⟨Z687,Z1355,(R Z2432 u103 103),Z3211⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,Z869,Z1756,(R u100 Z2676 100)⟩,⟨⟨(R u65 Z421 65),Z3699,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1053,(R u57 Z2076 57),Z2817⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,(R u84 Z1219 84),Z2341,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z723 7),(R Z1393 u95 95),Z2477,(R Z3263 u95 95)⟩⟩,⟨⟨⟨Z247,Z3534,Z247,Z247⟩,(R u84 Z903 84),(R u37 Z1876 37),(R u101 Z2729 101)⟩,⟨⟨Z457,Z3741,Z457,Z457⟩,Z1088,Z2161,(R Z2857 u103 103)⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,(R u57 Z1248 57),Z2366,(R u57 Z3110 57)⟩,⟨Z770,(R (R Z1497 u94 94) u95 95),(R u121 Z2516 121),Z3318⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3589,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z947 84),Z1931,Z2768⟩,⟨⟨Z482,Z3780,Z482,Z482⟩,(R u7 Z1132 7),(R Z2220 u108 108),Z2889⟩,⟨⟨(R Z647 u69 69),Z4048,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1302,Z2392,(R u121 Z3150 121)⟩,⟨Z796,Z1571,Z2574,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3434,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z827 1),Z1729,Z2636⟩,⟨⟨(R u71 Z370 71),Z3645,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u84 Z1022 84) u92 92),(R u100 Z2050 100),Z2798⟩,⟨⟨Z520,Z3833,Z520,Z520⟩,Z1197,(R u101 Z2313 101),(R u57 Z2928 57)⟩,⟨(R Z701 u94 94),Z1363,Z2437,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3488,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,Z882,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z440,Z3707,Z440,Z440⟩,Z1060,(R u121 Z2100 121),Z2833⟩,⟨⟨(R u44 Z559 44),Z3881,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1223,Z2345,(R u57 Z3012 57)⟩,⟨(R u71 Z736 71),Z1406,(R Z2484 u108 108),Z3298⟩⟩,⟨⟨⟨Z263,Z3551,Z263,Z263⟩,Z907,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨Z462,Z3754,Z462,Z462⟩,(R Z1101 u30 30),(R Z2168 u122 122),Z2863⟩,⟨⟨Z609,Z3979,Z609,Z609⟩,(R u57 Z1254 57),Z2370,(R u57 Z3117 57)⟩,⟨Z774,Z1555,(R u121 Z2529 121),Z3323⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3609,(R u71 Z321 71),(R u71 Z321 71)⟩,Z956,(R u101 Z1936 101),Z2773⟩,⟨⟨Z486,Z3787,Z486,Z486⟩,(R u7 Z1141 7),(R u44 Z2227 44),Z2903⟩,⟨⟨Z653,(R (R Z4076 u60 60) u124 124),Z653,Z653⟩,(R (R Z1313 u30 30) u58 58),(R Z2406 u39 39),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z800,Z1611,(R Z2591 u122 122),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R u1 Z15 1),(R u1 Z15 1)⟩,Z805,(R (R Z1629 u30 30) u64 64),Z2607⟩,⟨⟨(R u7 Z337 7),Z3614,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z999 84),(R u101 Z1941 101),Z2784⟩,⟨⟨Z492,Z3809,Z492,Z492⟩,(R u71 Z1161 71),Z2276,Z2910⟩,⟨⟨(R Z675 u30 30),Z4156,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1338 u92 92) u122 122),Z2412,Z3186⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z845 65),(R u100 Z1749 100),Z2644⟩,⟨⟨(R u1 Z396 1),Z3666,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1038,(R u100 Z2056 100),Z2804⟩,⟨⟨Z529,Z3861,Z529,Z529⟩,(R Z1205 u20 20),Z2330,(R u121 Z2938 121)⟩,⟨(R u7 Z710 7),Z1381,(R u44 Z2453 44),Z3245⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3505,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z892 84),(R (R u100 Z1865 100) u108 108),Z2700⟩,⟨⟨Z450,Z3715,Z450,Z450⟩,(R Z1074 u69 69),Z2117,Z2841⟩,⟨⟨Z577,Z3941,Z577,Z577⟩,Z1228,Z2351,(R u121 Z3037 121)⟩,⟨(R Z754 u95 95),(R Z1471 u30 30),(R u57 Z2490 57),Z3306⟩⟩,⟨⟨⟨Z285,Z3569,Z285,Z285⟩,Z917,(R u37 Z1907 37),Z2755⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,(R Z1123 u94 94),(R u44 Z2177 44),(R Z2880 u64 64)⟩,⟨⟨Z632,Z4017,Z632,Z632⟩,(R u121 Z1274 121),Z2375,(R u121 Z3136 121)⟩,⟨Z785,Z1560,Z2554,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3397,(R u65 Z31 65),(R u65 Z31 65)⟩,Z810,(R (R (R Z1653 u92 92) u94 94) u95 95),Z2617⟩,⟨⟨(R u7 Z344 7),Z3618,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1006 84),Z2026,Z2791⟩,⟨⟨Z499,Z3824,Z499,Z499⟩,(R u71 Z1174 71),(R u37 Z2291 37),(R u57 Z2921 57)⟩,⟨⟨Z680,(R (R Z4166 u60 60) u124 124),Z680,Z680⟩,Z1346,Z2420,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z856 65),(R u100 Z1753 100),Z2648⟩,⟨⟨Z410,Z3689,Z410,Z410⟩,(R Z1049 u5 5),(R u57 Z2067 57),Z2811⟩,⟨⟨(R Z540 u67 67),Z3874,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u84 Z1213 84),Z2336,(R u121 Z2942 121)⟩,⟨(R u7 Z719 7),(R (R Z1390 u92 92) u95 95),Z2471,(R Z3260 u95 95)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3528,(R u100 Z185 100),(R u100 Z185 100)⟩,Z899,(R (R u100 Z1869 100) u108 108),(R u37 Z2712 37)⟩,⟨⟨Z454,Z3732,Z454,Z454⟩,Z1079,(R u44 Z2128 44),(R Z2853 u103 103)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3945,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u57 Z1242 57),Z2361,(R u121 Z3041 121)⟩,⟨Z764,(R (R Z1494 u94 94) u95 95),(R u57 Z2503 57),(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z290,Z3575,Z290,Z290⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1913 37),Z2765⟩,⟨⟨Z479,Z3775,Z479,Z479⟩,(R Z1127 u94 94),(R Z2217 u108 108),Z2886⟩,⟨⟨Z641,Z4034,Z641,Z641⟩,(R u121 Z1280 121),Z2382,(R u121 Z3143 121)⟩,⟨Z791,Z1566,(R Z2565 u58 58),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3425,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z819 1),(R (R Z1657 u92 92) u95 95),Z2623⟩,⟨⟨(R u71 Z366 71),Z3635,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1019 84),(R (R Z2034 u36 36) u39 39),Z2795⟩,⟨⟨Z512,Z3828,Z512,Z512⟩,Z1186,(R u101 Z2304 101),(R u57 Z2925 57)⟩,⟨Z693,Z1358,(R Z2434 u103 103),Z3231⟩⟩,⟨⟨⟨Z87,Z3460,Z87,Z87⟩,Z871,Z1758,(R u84 Z2677 84)⟩,⟨⟨(R u65 Z424 65),Z3701,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1054,(R Z2086 u33 33),Z2824⟩,⟨⟨(R u44 Z550 44),Z3878,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u84 Z1220 84),Z2342,Z2999⟩,⟨(R u7 Z725 7),Z1395,Z2481,Z3292⟩⟩,⟨⟨⟨Z258,Z3545,Z258,Z258⟩,(R u84 Z904 84),(R u37 Z1885 37),(R u101 Z2732 101)⟩,⟨⟨Z458,Z3746,Z458,Z458⟩,Z1092,(R (R Z2164 u108 108) u122 122),(R Z2858 u103 103)⟩,⟨⟨Z602,Z3975,Z602,Z602⟩,(R u57 Z1250 57),Z2367,(R u57 Z3111 57)⟩,⟨Z771,(R Z1498 u94 94),(R u121 Z2519 121),Z3319⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3591,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z948 84),(R u101 Z1932 101),Z2769⟩,⟨⟨Z483,Z3783,Z483,Z483⟩,(R u7 Z1135 7),(R Z2221 u108 108),Z2892⟩,⟨⟨(R Z650 u69 69),Z4049,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1310 u30 30) u58 58),Z2394,Z3158⟩,⟨Z797,Z1572,Z2579,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z830 1),Z1730,Z2638⟩,⟨⟨Z386,Z3651,Z386,Z386⟩,Z1023,Z2051,Z2799⟩,⟨⟨Z522,Z3835,Z522,Z522⟩,Z1198,(R u101 Z2316 101),(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z702 u94 94),Z1364,(R u44 Z2440 44),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3489,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,Z883,(R u100 Z1799 100),(R u100 Z2685 100)⟩,⟨⟨Z441,Z3708,Z441,Z441⟩,Z1067,(R u121 Z2102 121),Z2834⟩,⟨⟨(R u44 Z561 44),Z3882,(R u44 Z561 44),(R u44 Z561 44)⟩,Z1224,Z2346,(R u57 Z3013 57)⟩,⟨(R u71 Z740 71),Z1447,Z2485,Z3299⟩⟩,⟨⟨⟨Z264,Z3563,Z264,Z264⟩,Z908,(R u101 Z1901 101),(R u101 Z2745 101)⟩,⟨⟨Z467,Z3755,Z467,Z467⟩,(R Z1102 u30 30),(R (R Z2169 u108 108) u122 122),Z2865⟩,⟨⟨(R Z621 u5 5),Z4000,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1265 121),Z2371,(R u57 Z3118 57)⟩,⟨Z775,Z1556,(R u121 Z2532 121),Z3324⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3610,(R u71 Z330 71),(R u71 Z330 71)⟩,Z958,(R u101 Z1937 101),Z2776⟩,⟨⟨Z487,Z3789,Z487,Z487⟩,(R u7 Z1143 7),(R u44 Z2230 44),Z2906⟩,⟨⟨Z654,(R (R Z4137 u60 60) u124 124),Z654,Z654⟩,(R (R Z1314 u30 30) u58 58),(R Z2407 u39 39),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z801,Z1612,(R Z2592 u122 122),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3388,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z806,(R (R Z1630 u30 30) u64 64),Z2613⟩,⟨⟨(R u7 Z340 7),Z3615,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1000 84),Z1957,Z2786⟩,⟨⟨Z493,Z3816,Z493,Z493⟩,(R u71 Z1165 71),(R u37 Z2281 37),Z2911⟩,⟨⟨(R Z676 u30 30),(R (R Z4159 u60 60) u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1339 u94 94) u122 122),Z2414,Z3198⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3449,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R u100 Z1750 100),Z2645⟩,⟨⟨(R u1 Z398 1),Z3668,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1041,Z2057,Z2806⟩,⟨⟨Z531,Z3866,Z531,Z531⟩,(R u84 Z1209 84),Z2332,(R u121 Z2939 121)⟩,⟨(R u7 Z713 7),Z1387,(R Z2459 u64 64),Z3251⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3519,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u84 Z894 84),(R (R u100 Z1866 100) u108 108),(R u37 Z2703 37)⟩,⟨⟨Z451,Z3716,Z451,Z451⟩,(R Z1075 u69 69),(R u44 Z2118 44),Z2843⟩,⟨⟨(R Z593 u92 92),Z3942,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1232,Z2356,(R u121 Z3038 121)⟩,⟨Z758,(R Z1472 u30 30),(R u57 Z2493 57),Z3310⟩⟩,⟨⟨⟨Z287,Z3570,Z287,Z287⟩,Z932,(R u37 Z1910 37),Z2758⟩,⟨⟨Z476,Z3763,Z476,Z476⟩,(R Z1124 u94 94),Z2188,(R Z2881 u64 64)⟩,⟨⟨Z635,Z4019,Z635,Z635⟩,(R u121 Z1276 121),Z2376,(R u121 Z3137 121)⟩,⟨Z787,Z1562,Z2560,Z3332⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3401,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z811,(R (R (R Z1654 u92 92) u94 94) u95 95),Z2618⟩,⟨⟨Z360,Z3619,Z360,Z360⟩,(R u84 Z1008 84),Z2027,Z2792⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,(R Z1177 u95 95),(R u37 Z2294 37),(R u57 Z2922 57)⟩,⟨⟨Z682,Z4167,Z682,Z682⟩,Z1347,Z2427,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R u65 Z69 65),(R u65 Z69 65)⟩,Z859,(R u100 Z1754 100),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨⟨(R u65 Z415 65),Z3691,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1050,(R u57 Z2070 57),Z2813⟩,⟨⟨(R Z541 u67 67),Z3875,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u84 Z1215 84),Z2339,(R u121 Z2943 121)⟩,⟨(R u7 Z720 7),(R Z1391 u92 92),Z2475,(R Z3261 u95 95)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3530,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u84 Z901 84),(R (R u100 Z1870 100) u108 108),(R u37 Z2716 37)⟩,⟨⟨Z455,Z3733,Z455,Z455⟩,Z1080,(R u44 Z2130 44),(R Z2855 u103 103)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z3957 u60 60) u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u57 Z1244 57),Z2362,Z3105⟩,⟨Z768,(R (R Z1495 u94 94) u95 95),(R u57 Z2506 57),(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z293,Z3577,Z293,Z293⟩,(R u84 Z944 84),(R u37 Z1914 37),Z2766⟩,⟨⟨Z480,Z3776,Z480,Z480⟩,(R Z1128 u94 94),(R Z2218 u108 108),Z2887⟩,⟨⟨Z644,Z4035,Z644,Z644⟩,Z1282,Z2385,(R u121 Z3144 121)⟩,⟨Z794,Z1568,(R Z2566 u58 58),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3427,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z821 1),(R (R Z1658 u92 92) u94 94),Z2626⟩,⟨⟨(R u71 Z368 71),Z3641,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u84 Z1020 84) u92 92),(R u100 Z2048 100),Z2796⟩,⟨⟨(R Z515 u3 3),Z3829,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1191,(R u101 Z2310 101),(R u57 Z2926 57)⟩,⟨(R Z699 u94 94),Z1361,Z2435,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z141,Z3469,Z141,Z141⟩,Z873,(R Z1763 u97 97),(R u100 Z2679 100)⟩,⟨⟨(R u65 Z430 65),Z3703,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1056,(R u121 Z2093 121),(R Z2829 u39 39)⟩,⟨⟨(R u44 Z553 44),Z3879,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u84 Z1221 84),Z2343,(R u57 Z3010 57)⟩,⟨Z728,Z1397,(R Z2482 u108 108),Z3293⟩⟩,⟨⟨⟨Z261,Z3546,Z261,Z261⟩,(R u84 Z905 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2736 101)⟩,⟨⟨Z459,Z3752,Z459,Z459⟩,(R Z1098 u30 30),(R (R Z2166 u108 108) u122 122),Z2859⟩,⟨⟨Z605,Z3976,Z605,Z605⟩,(R u57 Z1251 57),Z2368,(R u57 Z3112 57)⟩,⟨Z772,(R Z1499 u95 95),(R u121 Z2523 121),Z3321⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3593,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z950 84),(R u101 Z1933 101),Z2770⟩,⟨⟨Z484,Z3784,Z484,Z484⟩,(R u7 Z1137 7),Z2222,Z2896⟩,⟨⟨(R Z651 u69 69),(R (R Z4062 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1311 u30 30) u58 58),Z2401,Z3166⟩,⟨Z798,Z1579,(R Z2588 u122 122),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3439,(R u1 Z45 1),(R u1 Z45 1)⟩,Z833,Z1732,Z2639⟩,⟨⟨Z387,Z3661,Z387,Z387⟩,Z1025,Z2053,Z2800⟩,⟨⟨Z523,Z3837,Z523,Z523⟩,Z1202,(R u101 Z2317 101),(R u121 Z2935 121)⟩,⟨(R Z703 u94 94),Z1365,(R u44 Z2442 44),(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z178,Z3500,Z178,Z178⟩,Z884,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u84 Z2686 84)⟩,⟨⟨Z443,Z3710,Z443,Z443⟩,(R Z1070 u69 69),(R u121 Z2106 121),Z2836⟩,⟨⟨(R u44 Z564 44),Z3883,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u84 Z1225 84),Z2347,(R u57 Z3014 57)⟩,⟨(R u71 Z742 71),(R Z1468 u30 30),(R Z2486 u108 108),Z3300⟩⟩,⟨⟨⟨Z267,Z3564,Z267,Z267⟩,Z909,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2748⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,Z1106,Z2170,Z2866⟩,⟨⟨(R Z625 u5 5),Z4002,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1268 121),Z2372,(R u57 Z3123 57)⟩,⟨Z777,Z1557,(R Z2537 u97 97),Z3325⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3611,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z961,(R u101 Z1938 101),Z2780⟩,⟨⟨Z488,Z3792,Z488,Z488⟩,(R u7 Z1145 7),(R u44 Z2236 44),Z2907⟩,⟨⟨Z656,(R (R Z4144 u60 60) u124 124),Z656,Z656⟩,Z1322,(R Z2408 u39 39),(R (R Z3182 u30 30) u64 64)⟩,⟨Z802,Z1614,(R Z2593 u122 122),Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487118 ok2487118)
