import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2471599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1753174) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 15705260236) (lf 132507057823949)) (node (lf 10805715081) (lf 16040583343) (lf 122610110881991) (lf 1859795)) (node (lf 972878684850667656) (lf 105015642841239) (lf 123710025195735) (lf 3211529)) (node (lf 123705863954585) (lf 35738356162593) (lf 4353927054535982596134) (lf 3342687))) (node (node (lf 13221601413) (lf 468400752277372964) (lf 8707854109071898083468) (lf 13503584176538450182190)) (node (lf 15944596496403) (lf 106114751783081) (lf 6510288921) (lf 17114783959)) (node (lf 120957017759898) (lf 106115288703129) (lf 436900847076180048) (lf 3326231)) (node (lf 2885984291) (lf 1153027619828400288) (lf 62129454243913) (lf 105563317338136))) (node (node (lf 92918464454789) (lf 8560118005452542083208) (lf 123709085524113) (lf 62129722499121)) (node (lf 10256632915856673923090) (lf 3557187619) (lf 8255152219) (lf 572024230805094494)) (node (lf 12819112095) (lf 4094074909) (lf 9445746397715736690848) (lf 3326257)) (node (lf 10773348921001831055364) (lf 179226167279687) (lf 132506789404873) (lf 1376296))) (node (node (lf 918820095555379332) (lf 3288719399) (lf 14564352197) (lf 974947)) (node (lf 13745439023113) (lf 29140413874196) (lf 14832853149) (lf 141304358904001)) (node (lf 35736342732825) (lf 8523341871) (lf 486445941139456068) (lf 3342667)) (node (lf 15369281669) (lf 128107668906183) (lf 7449960491) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 1835104) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 7315529805) (lf 1080994218402152652)) (node (lf 14027071633) (lf 62125695688745) (lf 9076770979996205891734) (lf 2023543)) (node (lf 1946378259) (lf 9076653869361651925158) (lf 123710025162911) (lf 3211535)) (node (lf 123705863938201) (lf 35738289045536) (lf 9076870068535266394310) (lf 3342701))) (node (node (lf 22541129293829) (lf 92919941079177) (lf 62128917192781) (lf 132507192058031)) (node (lf 29139004497941) (lf 11879653521) (lf 14564384921) (lf 16577650871)) (node (lf 2214846491) (lf 833265998702641304) (lf 436899747296051232) (lf 3195173)) (node (lf 11476983971) (lf 1459208065542299652) (lf 57731273269289) (lf 105563585773596))) (node (node (lf 92919001391241) (lf 11745452195) (lf 1008921229187940496) (lf 508966138500743216)) (node (lf 118207768879251) (lf 3691405331) (lf 16846135515) (lf 572022031244836926)) (node (lf 14966579355) (lf 4362592311) (lf 7181475939) (lf 3227973)) (node (lf 125905424130211) (lf 14362935495) (lf 132506789388457) (lf 123157382692916))) (node (node (lf 1433745) (lf 7449468971) (lf 14765719762) (lf 1007667)) (node (lf 396330512580509704) (lf 101167217918116) (lf 1008927827197264028) (lf 141303352131776)) (node (lf 53330676293661) (lf 106115691372719) (lf 130307497681093) (lf 3342673)) (node (lf 25841275035683) (lf 8560262142083443769540) (lf 15906726059) (lf 139650862661696)))) (node (node (node (node (lf 1409359877) (lf 1867876) (lf 1409359877) (lf 1409359877)) (lf 819750800968704162) (lf 14027432133) (lf 62129856929839)) (node (lf 1543675923) (lf 62125695639569) (lf 53332287348809) (lf 974903)) (node (lf 120407060603027) (lf 9076653868811560468630) (lf 140202699579551) (lf 3326223)) (node (lf 106113677861009) (lf 141300197744801) (lf 9076870068535266164902) (lf 3285391))) (node (node (lf 22541666230281) (lf 97318121808009) (lf 62127843385361) (lf 140203773452463)) (node (lf 1237015) (lf 16174686353) (lf 15101272265) (lf 1040507)) (node (lf 2080595991) (lf 279256165601591322) (lf 141302345474265) (lf 3227943)) (node (lf 1351717) (lf 15369576645) (lf 7047258153) (lf 139648446742556))) (node (node (lf 756688309946753156) (lf 128654538793122) (lf 6107619411) (lf 132506789224625)) (node (lf 100615985488019) (lf 12148170899) (lf 14698569883) (lf 140204578693311)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 15504023779) (lf 3227975)) (node (lf 12148088997) (lf 40136939708425) (lf 1049465172316979368) (lf 105565330604086))) (node (node (lf 2214731785) (lf 11879702695) (lf 1761367) (lf 549504032302579762)) (node (lf 101715631349911) (lf 34638307680279) (lf 53332690034719) (lf 3227907)) (node (lf 53330676293649) (lf 140200686117023) (lf 1062977070778040516) (lf 3178845)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 1941613) (lf 126457259802696)))) (node (node (node (node (lf 4630683653) (lf 139653412798566) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 15906480325) (lf 69826438324327)) (node (lf 10403111059) (lf 11216124835161333678096) (lf 48934106505241) (lf 7986798679)) (node (lf 1286173) (lf 106115288719529) (lf 53332690051153) (lf 3162391)) (node (lf 7084274890716363292816) (lf 1153027620231119024) (lf 7047274597) (lf 3187075))) (node (node (lf 9740061028098951421956) (lf 128104447385737) (lf 123709085556937) (lf 1974385)) (node (lf 47830836387863) (lf 132504104607889) (lf 1008925627905540248) (lf 17114816731)) (node (lf 6375858207) (lf 549472143243821082) (lf 9445746397716005191888) (lf 3178801)) (node (lf 29139809902597) (lf 15369543813) (lf 7047028777) (lf 109962437656616))) (node (node (lf 10537279629) (lf 129754184630412) (lf 1794259) (lf 9445818464107209818288)) (node (lf 963870386419859607) (lf 33538661834773) (lf 53332555816989) (lf 9445881521099197104318)) (node (lf 35736342749209) (lf 69823350956063) (lf 15504007331) (lf 3195211)) (node (lf 125906229469349) (lf 3837319124235667931144) (lf 7449976939) (lf 1490998))) (node (node (lf 5436088337) (lf 12819226795) (lf 4353854988144777773126) (lf 2023603)) (node (lf 119309428007049) (lf 531458844581576742) (lf 69825364451415) (lf 3293443)) (node (lf 88521357631641) (lf 1144019871287591070) (lf 1062977070777794724) (lf 3342685)) (node (lf 10846928735012546469922) (lf 181426532859980) (lf 1639370194860933196) (lf 123159664394326))))) (node (node (node (node (node (lf 286739) (lf 139652339056726) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 1679437) (lf 16175177957)) (node (lf 11879456905) (lf 8781505959783715651750) (lf 9076798002144061571270) (lf 1859763)) (node (lf 7969822190145161576584) (lf 105015642742935) (lf 140202833862875) (lf 3227913)) (node (lf 123708011454623) (lf 35738221944865) (lf 4353900032388126785574) (lf 3178861))) (node (node (lf 13221798021) (lf 468396903785332744) (lf 1712209) (lf 132507192090855)) (node (lf 29138736029715) (lf 132503030849705) (lf 5973286937) (lf 17114783927)) (node (lf 120956816408716) (lf 101716973658265) (lf 3579091739248066953248) (lf 3244315)) (node (lf 3615787041520735256611) (lf 1613893) (lf 62129454243881) (lf 109961363914776))) (node (node (lf 92919001325701) (lf 8560118009301034123400) (lf 132505178546321) (lf 508967238281003088)) (node (lf 10256777031044749778962) (lf 3557187603) (lf 6376087635) (lf 572024230805094462)) (node (lf 14966595743) (lf 35738221977629) (lf 9445746396616225063072) (lf 3277117)) (node (lf 10773348927598900822020) (lf 179227241021511) (lf 132506789404841) (lf 100067638165556))) (node (node (lf 253969) (lf 4228259887) (lf 14832787653) (lf 974899)) (node (lf 18143619768329) (lf 32988905898004) (lf 15101305037) (lf 141304358772929)) (node (lf 53328528777241) (lf 8523341855) (lf 486445941139456036) (lf 3178833)) (node (lf 125906229436549) (lf 119311039013061) (lf 7181459499) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 6241755205) (lf 1957999)) (node (lf 14027202705) (lf 62126769446959) (lf 9076798002144061472918) (lf 1040503)) (node (lf 10404368998033204142098) (lf 9076653869361651925142) (lf 140202833862815) (lf 3244303)) (node (lf 106113677893777) (lf 35738154827808) (lf 9076870068535266394278) (lf 3162479))) (node (node (lf 22541666164741) (lf 128104447402149) (lf 53331750395921) (lf 140203907735727)) (node (lf 29138736029701) (lf 16174686377) (lf 123709622509769) (lf 2056315)) (node (lf 2214846487) (lf 864792845495894168) (lf 123710025212113) (lf 3227941)) (node (lf 12013854883) (lf 1459221259950268420) (lf 7584161893) (lf 117658213859356))) (node (node (lf 110511187435657) (lf 15772016811) (lf 1080978823225868432) (lf 141303419363561)) (node (lf 100615985504407) (lf 417827) (lf 14967070931) (lf 141304358985951)) (node (lf 12819095703) (lf 4362592303) (lf 6778806307) (lf 3342661)) (node (lf 12148056227) (lf 15436677319) (lf 128108474212521) (lf 131953475846196))) (node (node (lf 1433759) (lf 4228243495) (lf 14497235140) (lf 811091)) (node (lf 396334361072549896) (lf 12148162724) (lf 1826911) (lf 3162371)) (node (lf 35736342700049) (lf 106115691372703) (lf 130307766132933) (lf 3227987)) (node (lf 30239321546787) (lf 7969930299079227113608) (lf 16846282987) (lf 117661166649416)))) (node (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (lf 1035923583082487970) (lf 14832771277) (lf 69826572574823)) (node (lf 1812111379) (lf 62126769446929) (lf 6510288983) (lf 8523800679)) (node (lf 120407194820755) (lf 106115288719541) (lf 1008928926708973726) (lf 3178773)) (node (lf 123705863905425) (lf 141300197695665) (lf 9076870067985174806694) (lf 3309935))) (node (node (lf 40133852274697) (lf 128104984289445) (lf 62128917192721) (lf 1080995317913796782)) (node (lf 30238247673875) (lf 106114751733905) (lf 15101272217) (lf 1007723)) (node (lf 6375596059) (lf 549473243426603050) (lf 141302345474257) (lf 3309863)) (node (lf 29139809902627) (lf 13490495621) (lf 7584161865) (lf 98967321215016))) (node (node (lf 900803498022609028) (lf 96768433094796) (lf 5839151123) (lf 9445818464107210014928)) (node (lf 118209782145171) (lf 12282388643) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 1318945) (lf 35738356211743) (lf 15772459235) (lf 3260743)) (node (lf 11342749829) (lf 44535120453641) (lf 1080992019110232232) (lf 109963377180726))) (node (node (lf 3288473609) (lf 12819243183) (lf 52232641470487) (lf 2056439)) (node (lf 119307817394327) (lf 30239992635415) (lf 69825498701911) (lf 3252619)) (node (lf 87045020344130017658339344) (lf 140200551833775) (lf 1062977070778040484) (lf 3195229)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 62129722712165) (lf 131954818023496)))) (node (node (node (node (lf 4630814725) (lf 1966192) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 13758931085) (lf 69826438291503)) (node (lf 12013723795) (lf 11879702697) (lf 5973401625) (lf 7986798647)) (node (lf 18143888236565) (lf 106115288719513) (lf 53332690051105) (lf 3211543)) (node (lf 8265006124671624741008) (lf 1153027620231119008) (lf 57731273498697) (lf 3219847))) (node (node (lf 9740205143287027277828) (lf 6789194545579406164104) (lf 132506252353741) (lf 62129856946257)) (node (lf 47832447000599) (lf 1466419) (lf 1794139) (lf 139654822969562)) (node (lf 3468267126628559306774) (lf 549473242755448858) (lf 8302034753247350751392) (lf 3211569)) (node (lf 55528894308389) (lf 1026932878649892996) (lf 132506789404901) (lf 117659019165736))) (node (node (lf 13758505101) (lf 129754184581260) (lf 1728659) (lf 9445818464106941382832)) (node (lf 963870386419851410) (lf 33538661720085) (lf 53332555702301) (lf 9445881518900173848766)) (node (lf 53328528793625) (lf 4228309039) (lf 15772442787) (lf 3244363)) (node (lf 125905424130181) (lf 3837319128084159971336) (lf 7315742819) (lf 109964048269376))) (node (node (lf 5436219409) (lf 16040452267) (lf 4353854988144777773078) (lf 2056419)) (node (lf 828750302635278472) (lf 531458844581576726) (lf 69825364418591) (lf 3326211)) (node (lf 106113677910173) (lf 1581121) (lf 1892455) (lf 3244383)) (node (lf 10847144907794660253730) (lf 1794253) (lf 132507057873125) (lf 125358687682646))))) (node (node (node (node (node (lf 141839281831940) (lf 126458870415456) (lf 141839281831940) (lf 141839281831940)) (lf 100617059377319) (lf 5436448837) (lf 16175177933)) (node (lf 14026940553) (lf 1450033) (lf 8191327264458147414166) (lf 1728691)) (node (lf 972878685320454280) (lf 135802505322647) (lf 123710025195679) (lf 3326217)) (node (lf 88521223381137) (lf 35738289143856) (lf 4353927054535982366758) (lf 3195245))) (node (node (lf 882795696314450053) (lf 468400752277372936) (lf 53331750395977) (lf 140203907735787)) (node (lf 29139004465171) (lf 132504104607919) (lf 15101272279) (lf 16577781975)) (node (lf 120957017759884) (lf 106115288604825) (lf 436900847076180000) (lf 3178785)) (node (lf 11208532131) (lf 55530505183301) (lf 7047274569) (lf 117657945423896))) (node (node (lf 110511187370117) (lf 8560118009301034107016) (lf 132506252353681) (lf 508967238281003056)) (node (lf 10256777044239291965458) (lf 450611) (lf 4501428942933745877018) (lf 572024230804963390)) (node (lf 10671579287) (lf 1423172670715232284) (lf 1859683) (lf 3350935)) (node (lf 11342749859) (lf 179227241136199) (lf 128108608430249) (lf 105565196386356))) (node (node (lf 148437157003280) (lf 7449485359) (lf 14832836805) (lf 1007715)) (node (lf 18143619751945) (lf 101167217918116) (lf 15101304989) (lf 141303419248833)) (node (lf 35736342732817) (lf 69823216672815) (lf 468429893160960036) (lf 3211601)) (node (lf 8412526037914533249156) (lf 114912455598217) (lf 16040960235) (lf 131954281152576)))) (node (node (node (node (lf 10872832132) (lf 126459138850916) (lf 10872832132) (lf 10872832132)) (lf 127005875298467) (lf 7315497029) (lf 62129856929895)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 9076798001593970114710) (lf 974951)) (node (lf 87421711769747) (lf 9076626847213796245654) (lf 140202699612375) (lf 3260687)) (node (lf 123705863938193) (lf 106115691389089) (lf 8781695141208057757862) (lf 3211631))) (node (node (lf 40133852209157) (lf 97318121824393) (lf 62128917192777) (lf 140203773485287)) (node (lf 29139004465157) (lf 12953460881) (lf 123709622509721) (lf 8523833451)) (node (lf 4228128799) (lf 4228358187) (lf 123710025212065) (lf 3309861)) (node (lf 15235080355) (lf 13758963909) (lf 62129454227497) (lf 123155772080156))) (node (node (lf 110512261177481) (lf 15771984035) (lf 1080987069898653840) (lf 132507192074449)) (node (lf 118208171548823) (lf 12282405043) (lf 16846151899) (lf 141304358887647)) (node (lf 14966579351) (lf 4362592287) (lf 7181492323) (lf 3162439)) (node (lf 15369281699) (lf 15436792007) (lf 132506789159081) (lf 1474612))) (node (node (lf 11678236816) (lf 7449468967) (lf 14765670596) (lf 811059)) (node (lf 396334361072533512) (lf 12349513892) (lf 53332690034775) (lf 3187075)) (node (lf 53328528744465) (lf 140200686117047) (lf 128108474179749) (lf 3277139)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 16040943787) (lf 123158724870216)))) (node (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 1035927981531652258) (lf 15906513101) (lf 62129856897071)) (node (lf 5570207763) (lf 11215908654132681310224) (lf 53332287348761) (lf 8523800663)) (node (lf 119857371906203) (lf 101717107974313) (lf 1144037465621479582) (lf 3227925)) (node (lf 123708011454617) (lf 141300197695649) (lf 1908841) (lf 3342703))) (node (node (lf 40134926016521) (lf 101716168319113) (lf 12396644407632368042000) (lf 1144046262788374702)) (node (lf 47830433718291) (lf 132504104607913) (lf 14564270233) (lf 1007707)) (node (lf 4228112407) (lf 549473243426603034) (lf 141302345474209) (lf 3195179)) (node (lf 55528088969251) (lf 125907571875973) (lf 7584161833) (lf 100066832859176))) (node (node (lf 900812294115631236) (lf 129754184630436) (lf 1522266157846519826) (lf 9445818464107210014896)) (node (lf 118209782210711) (lf 12282388627) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 35736342749213) (lf 69823350956087) (lf 15369789603) (lf 3342663)) (node (lf 15369314469) (lf 3837319128084159971396) (lf 1080992018976014504) (lf 117659958689846))) (node (node (lf 5435957257) (lf 16040468655) (lf 47834326425623) (lf 2023651)) (node (lf 119307280507017) (lf 34638307581975) (lf 53332690001951) (lf 3260675)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 1044961022799544484) (lf 3244381)) (node (lf 56628540137507) (lf 876621) (lf 62129722662989) (lf 1638472)))) (node (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 15906611405) (lf 13503521126143666995246)) (node (lf 12013756563) (lf 12953460911) (lf 6510288969) (lf 7986667575)) (node (lf 51131384602653) (lf 101717107875993) (lf 53332689952801) (lf 3227927)) (node (lf 1335331) (lf 1153027620231053472) (lf 57731273498665) (lf 92369177608216))) (node (node (lf 9740205152083120300036) (lf 8560118009301034123428) (lf 132505178579089) (lf 62129856946225)) (node (lf 47832446984211) (lf 3691421747) (lf 6376104027) (lf 2089087)) (node (lf 10805829787) (lf 4362575925) (lf 9445746397716005191840) (lf 3244337)) (node (lf 55528088969221) (lf 1630279) (lf 128108608659657) (lf 123156577386536))) (node (node (lf 10537246853) (lf 1433647) (lf 14698602707) (lf 9445818463007429755056)) (node (lf 1253401) (lf 32988906012708) (lf 1567303803656044572) (lf 9408965512754617893054)) (node (lf 53330676293663) (lf 4228309023) (lf 1876069) (lf 3260747)) (node (lf 12148056197) (lf 3837319128084159954952) (lf 7449960547) (lf 117660629778496))) (node (node (lf 9731940489) (lf 12819226791) (lf 4353827965996922093590) (lf 2056403)) (node (lf 972865490711134344) (lf 531454995955236886) (lf 12913288357932669026334) (lf 3350935)) (node (lf 123705863954589) (lf 35738356260913) (lf 61029808136231) (lf 3277151)) (node (lf 10847144912193109418018) (lf 1925325) (lf 16175177963) (lf 126458199326806))))) (node (node (node (node (node (lf 1204357) (lf 131956428636256) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 6241787981) (lf 15906676941)) (node (lf 11879587985) (lf 35737416622121) (lf 9076798002144061571222) (lf 1126035161941164210)) (node (lf 1269787) (lf 7010591510958326464662) (lf 140202833862871) (lf 3162383)) (node (lf 106113677893785) (lf 35738289143840) (lf 128108608413863) (lf 3244397))) (node (node (lf 1122313) (lf 468400752277356552) (lf 62127843418185) (lf 140203907735783)) (node (lf 15944596496389) (lf 12953460905) (lf 14564384969) (lf 16577781943)) (node (lf 1302559) (lf 864792845495992488) (lf 436900846807679008) (lf 3178789)) (node (lf 11476967587) (lf 55530236715013) (lf 7047274537) (lf 1245208))) (node (node (lf 110512261111941) (lf 1342130966160039970) (lf 1080987069898653896) (lf 508967238012370992)) (node (lf 100615582834835) (lf 3691405347) (lf 14967087323) (lf 572024230268092478)) (node (lf 12819095707) (lf 1564735) (lf 6913040483) (lf 3178821)) (node (lf 99517145063587) (lf 127008023060679) (lf 132506789388489) (lf 117659824472116))) (node (node (lf 1302673) (lf 3154468903) (lf 120960776290500) (lf 1007699)) (node (lf 396334361072549908) (lf 12349513906) (lf 14832738461) (lf 141304291786976)) (node (lf 53328528777233) (lf 69823216672799) (lf 486445941139210276) (lf 3244369)) (node (lf 1368103) (lf 128107668906181) (lf 15906726115) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 131956697071716) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 7315628109) (lf 69826572574827)) (node (lf 1204243) (lf 62126769446953) (lf 1777753) (lf 974935)) (node (lf 120407194837147) (lf 9076653869361651826838) (lf 140202699612319) (lf 3293455)) (node (lf 123708011454621) (lf 141300197744817) (lf 9076843046387410583718) (lf 3244399))) (node (node (lf 40134925950981) (lf 101716168335497) (lf 53331750363153) (lf 140203773485231)) (node (lf 10182728842672787832836) (lf 16174817457) (lf 119311441666201) (lf 8523833435)) (node (lf 6375612447) (lf 4228358171) (lf 123710025179345) (lf 3211559)) (node (lf 8338730055520019054755) (lf 112713432342661) (lf 7047258185) (lf 1277980))) (node (node (lf 110512261243017) (lf 129204361715875) (lf 1728595) (lf 132507191877809)) (node (lf 118209782161559) (lf 12148170915) (lf 14967070875) (lf 141304358887615)) (node (lf 14966841503) (lf 8523358271) (lf 6913024035) (lf 3211591)) (node (lf 125906229436579) (lf 1646665) (lf 1080992019110461640) (lf 139650057355316))) (node (node (lf 1187857) (lf 7449600047) (lf 14765719748) (lf 679987)) (node (lf 88520954929289) (lf 1499191) (lf 69825498701915) (lf 3195139)) (node (lf 53330676293657) (lf 140200686117039) (lf 130307497435301) (lf 3342675)) (node (lf 30239724216359) (lf 8560262138234951729288) (lf 9224444023324234498218) (lf 125357748158536)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 14832738501) (lf 69826572574767)) (node (lf 5570224147) (lf 11216124826914795094032) (lf 5973401673) (lf 8523800631)) (node (lf 119857371898002) (lf 101717107974297) (lf 1843297) (lf 3277077)) (node (lf 123708011454609) (lf 869299194036617376) (lf 62129454243941) (lf 3252619))) (node (node (lf 40134926082057) (lf 128105521160357) (lf 12396716465226405969936) (lf 1144045712696983726)) (node (lf 30238650343447) (lf 132503030800529) (lf 123709622395033) (lf 17114816747)) (node (lf 6375596055) (lf 549473243426537498) (lf 123709622460577) (lf 3309867)) (node (lf 55528894275619) (lf 15369609413) (lf 62129453998121) (lf 105564391079976))) (node (node (lf 900812294652502148) (lf 1062946280492531852) (lf 1761491) (lf 8892402629997261095088)) (node (lf 963857191877664914) (lf 1482805) (lf 1810525) (lf 9445881521099733975230)) (node (lf 53328528793629) (lf 69823350956079) (lf 15772475619) (lf 3162443)) (node (lf 99517145063557) (lf 3246987285079943315464) (lf 1925227) (lf 126456051843126))) (node (node (lf 3288604689) (lf 11745452199) (lf 52232641372183) (lf 2023635)) (node (lf 119309428072601) (lf 279253416822489110) (lf 69825498701855) (lf 3285391)) (node (lf 87046201075363972919820304) (lf 864796144030826654) (lf 1062975421309026468) (lf 3277149)) (node (lf 56628540203047) (lf 876635) (lf 1639371844329750604) (lf 139651399532616)))) (node (node (node (node (lf 13221568645) (lf 2080894) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 15906480269) (lf 13503584177088541573166)) (node (lf 945853788618670227) (lf 16174686383) (lf 53332287234073) (lf 17114783975)) (node (lf 87971467575436) (lf 106115288703145) (lf 53332555735073) (lf 3277079)) (node (lf 2617548835) (lf 9445602264933327044768) (lf 7584161895) (lf 100065759117336))) (node (node (lf 84122371432581) (lf 8560081976655523119240) (lf 132506252353737) (lf 62129856716849)) (node (lf 47832447049751) (lf 434227) (lf 6241869907) (lf 69826438225983)) (node (lf 10805829783) (lf 4362575901) (lf 9445746397716005126304) (lf 3309873)) (node (lf 55528894275589) (lf 56630687899719) (lf 128108608659625) (lf 126455112319016))) (node (node (lf 13758603405) (lf 3288719403) (lf 14430134419) (lf 1007735)) (node (lf 18143619768341) (lf 32988906012692) (lf 15101305051) (lf 141304358904033)) (node (lf 18143888220177) (lf 8523341879) (lf 59930162520101) (lf 3293515)) (node (lf 15369412773) (lf 119310502125765) (lf 8255299691) (lf 123158187999296))) (node (node (lf 10805715085) (lf 16040452263) (lf 4353854988144777674774) (lf 2056371)) (node (lf 972878685320454294) (lf 531458844581478422) (lf 12913288357382577635358) (lf 3178761)) (node (lf 106113677910169) (lf 35738356260897) (lf 4353927054535982596166) (lf 3318163)) (node (lf 96218610196643) (lf 1925339) (lf 15906726117) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p2471599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a941e385888e1b1c3403248df800a237c38d49d385860b040dc86f293a302ec17e46ef8dde00124e7c0410475273630986c2939707cc11149c9849a0952450c0871141271e2aa81ae8f1b19b42b1472381a60c2a375c00503821bac3cc8726853f0ac414f806c8de309340d7410b8216001437887228eb30fe430e87590f361e324e2c6a901aa0c2a4e1c4c9098e1b5a4e0c67f061126fe0678484937b013c08249bb8c0615e20d6c1ad03561a1a4dcc329074126ae4d582fa936f13ec27c887a936b13ac29049b38aaa15da392c72500c926c6305859282e701940b987258e0e1e6439249af8c0607542bc448b83e6184c2c24485890a19dc24547298f361ca24d6c6a5078e122a4d5c0b101fd26a63768746934f02c401380fc8e1b1e4438649a588ee160a4d1c4330522191a4d0c329072d25ce2f8825a91cf189c4738972933f0af4429499d8d1e1a443ea499b857a0be24ccc6050cb1265e1a3839c932b1704313865a9327054c1ce4991804e0fc24c7c1bb05c126361858309019622f23f8c36b06d201b23dfc7f10b7216943df47f18fe21ee244cc2b31131262e1b9837500d91b6e06781028db31b6c33986d8931310b432449878cc60b7a4c2c0b1090d260e2a88972930302c4275848692ff0adc4bec04d048525ee22884ed08f125e63cc86eb00091d263cb874892ef02ec0744975816211f2381c7970e0525ce34f86270b11229618c88a492e31224245845d0a2925be236846f08ae12e24b6c31f05d91d863b083f88b5b06ec2d6822692d70afc19e82de92d30af417e44678cee119a4b3c0a9128d08be185822f0621259622b84a708d1227e21783da84fb0c34185827d113d258e235868505d52586174895f8d0a11aa4aec0a901d9256e0d8823a92b319cc18449578a9a153c41c494f804e253a4aac0b70166210a4a9c1bb10792546275848c929f079c112494d81761a7417d494b877e160a4a4c2ad053a01b241ac295106a0192490c49f1241251e1a082de8e131c240324945877e250e2a3857e92830e8c1ec493d8cfa24f249fc1bb11c524f62a1841108cd24ee0a48116927307cc16283490d220be249bc2c506920be249ac209061124ce0b4838a9263077c175492f8b7615ca496c42d0a5124ae069830c92530cfc425475b8eb60fe2425c161070d1d5e1fc884b0ead249e2a38560921f0264487452389d6148a492c0cf0615248e1a383089243058c48fc03701d924762df857292370a141cb491981de08ea48bc20106111d761db85768def0fe437b875c922b07bc1ad82f8922719f41d684a708cd244613b81a904a1243e0a28116921b00dc25180e892170ed42ba49098cca158a483c64707aa182c1de8592920b16dc21683da9207033c18649018aa21a941e385bd0b1d214e34d885291ff16fc11e48fd8b3a07cc11048fb83e616a41114713800a02bc37587990e2523e61db846691ef15441d885bd0ae923d60ed83b90ae923ce31185570b1123c6280845d090523be065806c91db0a8c03648eb8bf6154c2b848e9808a0ecc1f748e78cf61b52152c2b9054a01b2376c6ed0eae0fe2472c0cf078e1222471c2bf067a0b72470c5470ac5237e3cd86ee91bb0f342e283c88d9317642ee85608d8f052426785148cbf1b2432f86c691b71ac419948d98cc619a436248d78c560a8c32d48d58d2e0d7c17d48d3876215c2468c6130c85233e1e3848c919b1d641fc48cb859a0b9a464c5070d421b5a463c45708d1231627986c4918712d407e48c18d0211a245fc243034a091245ec20500d922ee15581d5048922e60e48240916f15442b848b583960baa459c20904811d4e3c8875291630f1c3528488915f116c23548ad876215d2455c20105a60c32454c36d0d461b52453c5470b321592172c2cd05c9107e1298255083e0182452c205113b22741b488a38cf20c3a450c273113f0504036489d86d20c1a44dc2a1040a090a44cc2a100d9225e16782e4912b116423448938d0211aa448c6a1090d223e15382ab0fc91cd63cd8734911b116c04f488b856a1952444c7b90fde17243f94887896a0402442c32106461eda441c2b50cb51c663cc8718910319e4173487f86be1b1243ec6150c1a21ee03283f90e121e6c3ac44e987fe13a243cc3a308d5118634084610ae921de272846890eb115c244487385a20b9a438c4f30a4921be0b0838a90db115c243486b828e1352434c1f30b01219e24d87ea90cb115c241486388b611a23f8c5a70fe121860c883a090bf009c075485d80ca00f438387990dfd216e34d85810cda0bf242cc085047d1c463aa86fd80ca1bf438848578352085242ac183032e01b2429c1f305f1214630181df0ae520be34d882e909f06ec16e425984b609640d38250909b05bc1c3484b8dda1e0c2fb484982d20e1a423c31f073121162e482b7048a021432e4843800a0194377879b0e111bce00286f18de61bc2420c2bf05b920fe15e82de907b0af4170483b80ce01a41bb4839800a0fe437887970eb520de19283a0852f019414b88358e0e1e6439c4833838e075c00648318b860824121482f83e6160433682f8905b1a7405d849508f920ae0fb86150b0120a605f84f506a6209e23d866f05f5209621484db0a51208e26c84ed0a49208624984a10f4920561d88466901b2054406859f101d20562d585991029) (ReplayFast.packedGroup 6 0xb7259cc2bd12992cde0348052966b0efc23f4b3382da03aa598c1ef03d6210a597c2fd0b0602c41de848896571a6c05d8499077e2caa596c9990e112cae17e866f08f92a4654880ea9653266417e4b2786aa1a5c4cd4b258aa2155410a4b23868e054c1cb4b21851a05c41c54b1f82a603ea276c4f509da21ea58ec0a905c52c6e38486f90dde1e5c05182de96331e3416e4b178376159a58ac1b105c52c4e1d8846e96230e8c2364b078b462c1a4e9c2e313a60b7a587c42d0b422342586c5e904a12c2e0f38584961300d42188b04960f185432340c181220302582c5a1077e0f6a581c5970d26184c4a149d98b2e27624a2c6950c262512580c2d30d4e08341884aff83620baa57ec42d0a4d28261a1838692e32734332857e8c1f0e2432f88c502ba05c430b860f0d5e21ec50489f1081e1482242c4eb0a4d053e242848912e21a140a789c495f70efc2c24af78d5a2bda515c5f314552be630989cd0cbe1ab45004af78d5e21ea57ac02707b52bce058848495e319ac2bf4aef88d6007c0804aed8d5e1b02575c3b308d527c621989f0924302a44904a1983762862574c3bf0afd16de21685b70c8d2b9e279852095cb05bc1c44ae385660e82570c82b12a92b7e1aa89cc95bb0a3c4fd4adb839a07840064ad98aa2163a56bc0b109d61e6a56ac68508d12b4e253846a95a312d42354acf86a62b360ae83868deb0bf417c86f5026a1c7c0614acb82a60412564c6ef158f1d3c1e04ac5837e0b82561c697158523b615b88ec95870af41aa82fa95830f043a8875a957f16042bf81f10e220f020d5c1ab0421029e01580a701d92af633486c295770c6c3f883090616083c4774ab988a2114c41c40b985a60b5400640b5817202d44214999858e0b24377443d81760bfa158c2b1087a266255bc3b1112615d255ac50710c92ace0f9822495630d5434b86c4955f1a5427986c0955b09fc1084aab83be26ea554c0d308be22c2437c28f10dd17762ee867090fb19243228433085221f2553c35f14212a96162835f10a52a8e1ae835b0df121462a8885095430f141ed4785825604dc2924129869a04a41c342cb85961e1254fc26d04ca088254ec1c3044504a60948334953715242b04915858a245254cc2c5016e297a54bc66b0b051c9e4bc8726952b189435b86d295271d6c2a586f295230bd41124a8f850e0d5c1c247358e6a1c22546c5c115171a9c2ac820d0b152a260d986ee950f03140754a85858a214a541c35f0d852a0614c822494ff0a3453ec16b071529ee0ad80b701d529e630786c294ef03841114a7585a20032529c54b14a529ce22e8686919f1a9446747398e720a62538c2af0739278e17c89e305f51c9e39381c294df19fc1754a6d82d61be2535c02b037a089a534c159070d299e113819f044929960b180e694c707f41124a61881a192252fc35d05f529761a7833d1099296e1d1857694b30a3c52bc16f071529561b383650e11294e0da85629413192450484330e11294619f8848949f08840098224949b00dc1114a4b8a9e160a524c2d105d5291e166831305cd13c62788524948b0bac17682cd0655290e377872e94830a141104a3f82b228f61a6838694770a1c1a5838494730a340b58388946f237c0624a218d6204dc5104a35825a04bc36241778e4a05da519c6b109ee2882504c6490c8a10a45044a318d620d8430b86c2945f182c2c549b183ce26c2516c1dd05d928ae2fa875a94530d3c3624a278eaa0f12512c6130d261b02511c5f30a92158a510c3630d89287e1d0839b06d6252250ec1e701620c4250dc35706b21be250cc5470b3a158a50bc4370dda1d8a50ac6b1069e2312509c0b101d1284635888c4941f1ac44e64a0d8746159213ac2750c65282e217842514012826307876e940f0ef41ea48c58d2a23124e6c6931399281637c87510785280e34d81f30b3a151c2c14a0189de13dc43d49ff806227f60b680ec93f700dc2db822693f300ac11149f780620a4411349f58d2e07bc17c479380ca1e4c30e49f3859e00324f8c42910f527be27583bd090927b62f08737800a1cdc12349eb8d02120a4f4c5f10c91279e1478388920b00dc48249e5806e127c48249e383de07ac4aa49e18e220f124efc69705f1277634f862d0b1124b60a2809901b5219e33e84688f4b0a9c19283968f471e9443387a28f4b125c25187a4919b128424e87a28f37121424386a507951e662a986868f2f0b0416186f28f23107420c846c8f171524338476189de13cc3b086f70e161bec3c2c54b0ce11dfe342846c8ee70af417d458d8b1a19d42c84745893a24b237dc7450df51d063a287408e431d1439047058e8a1c121fcc77f07f101963bf8064800b1dfc00246f58f221bd222ac79708a91cc63cb87308e571e5c395471d8f2e1c7238ac7970e291d463cb87508edf1e6c46646ef8f361bba3b6c79b0f091dae3cd87728e0f1e64383475f8f321e2a3a6c7990e9911563b584548e1f1dbc22a470b8eda11521fcc75f07f1019638780648e0f1c1c03246f98e160192002c6f900091bd637a80048df71bec002498d863a2632414c69d105124f6271893c90571a6c415497f8b9a25fa474c4b511d123862cc88e0916b0b3c45a48d5858a235245dc5c91175226e18c889a90af09dc42b49db86da1b841cf49d98c26275e2a3858093ab)) (q (ReplayFast.packedGroup 6 0xfce36f881a80a31f4c626868f10021ebc22b84a510ed00761d8843f0b8e0fcc1f4801d184e0f3200ec8f7132a007402847d38f821f9c3e9833d17a3198c427881095a7311c23449fb876611ba3e9c80918ce1f4c3f3495d88ae0ec42de84a7078e0fbc1f48aeb17a11f4e3468817094205bc56986910d1e1a242a889fb08ae0cf43e987f518da00dc343895d0d6e311a3e9c45702de1284348868918de1f4c3438a730d6e11b4638c3b7080131be347868d0b7200dc1c5828d050e11b41c380eb074604d44f083d88fa71f4c16982d5001a0ee42364c6d8fb20b4c16a838b001a0a3c1dc81e1189215da569c68f0d1a0ec463687fd08ae2b4a636c5bd0aa2234c19e838b051e3122621c347188531ae2dc85b50fe527ee0b783c90fd6260c3ff828f13f60e2c16d8b8e98d3129c22b8bce98cf1a2c40f4c65826a03aa631cb1b02722bf2630c55103aa15d262fc263163531760f38c5b868e0c1a108c1a5042113fe29484bd09fd31662f88572989f0a3c1c54b9988ae313a1d7c5510c06234a023c047075e2e6262bcb7f0f5d31561d1846e98a7074c11f801f08dd2f0e2df855116fa23d45e14c51810a022c12144cd899a1a1a627c4a71029263e331898e989b0d0c4374c4b87fe311a624c6031035101e29284070a4d311e3d784e709c21002622c34f18870cf41c34c41877e2f3253ec29314f930fe1498388987b01d43234c3b82e230e6149838a986f061c3d24c3587a203a2619c0a301561bea618c319060d30be0cf8842985b0d241c24c2b96620bf24a3c2bf128d30a60c383969807300c1714c2788ae11aa612c1cf03c6308e22d800c9843152c0d141a9835208424aec16312b9307e058847e983b031c1864c13859a304a60dc1f104492496354892498330d2452848498686212260bc03b0e061be24f5c9eb0b2530560e882ec98270c5c1734c1182e21bf2607c1f301052c8e27988c516461492606c1bb0445302e04882fc98130c5446549df862a0b9217fc2c901660bf217bc2c513bd020e17f866305ed01460418050980f19b433082f89303260436248df91be03023aec1cd0c0e1d72602c5ff0c0e100244fc035113d277e1af89de89d30ff42744c03815a1e5a600c6ef0e5e07f25ffc3b90efd2ff632d84150ca929d61678a7497f71b1413786c097f300c40754bf78cf61b5a2fdc5fb0ae508de11b865497eb1c3438f80c497e706e40d986f28e4b0c6c18541758e4a05d25f8c1cb17df07740064bed91b2214a5f5c2bd0d3607cc17e4a2f83ce28ba5f4c6050bfa10025f3c8d317cb0ec425a889297c716ac3234be180622cca5d9c0331765239635488e48c1f13cc3074bdf868624ca5d9c49f113d2d3e34a8bb2904f1a74413443d8d3a10f2578c69915e12c762dd8b4e960f0d0c58e48e5895e239244dc319113525161448b068b2f165c4a248e78d3e239a5eec2bf12cd27262ff89c8939f0aa44e74b978dc22e5a5d3c6a3174d2d263508b48925f1544497492b8d5224aa5ddc6a9177527762ab89dc939307344e44bdb870a0e2c1a581710df12cb6018802b16592f6635a867097af075c1744bd596c6036a5e9c08100a92f460428050979f0ec42354bcd885a16841ea4a8985be0b740568a8897970e9c0df8564889710442254bc98b420efc578caf108f92f1e33a8572978b08243538ad8939f074c4e74ac189e613bc5604ad98b7e2b6244dc89b040a0a845e2801d04792f160348053113527163f889c500d92f0e5c0805304812f062d0861316f52efe2ac82030b152ef61fe83ba9777117c069848c977310bc0b88528929710bc293459b8b36151c4a54bb7885e0f725dac3a5074e20e25d9c4f3118a199c23c414b861a052c1844bb1803e08ea5d7c2d501ad2eb622d88330d0a0ba25d5c46b08d2105c1dd4ba985a20ba25d3c20506e60c225d2c23d003a090a020c2a900822e8e0e98244922f0b4c48b4ba18d0211b25cfc45b08d92a5e54b847c971b02645c643578d260d5c30d86c2973b076c1224b9b8ec610da5ccc3c707dd2e5e1b7862b0da9276634989d8972b013c1224b93809a09125c8c17107020ccc0d0825f10852e3e0b78b78971b051406b43e18b160f842c94b8b896a11ba5c4c0ab005a03b25c3c5030d721b5a5c2c2d3041a0c322c3c58707952e0e003800b03c92e0611e808304812dfe1a187e692570b544954b7d83b6228e0e4800c860f228c1834b7b877e1a54279857f0cca1b022c8c6a50b8a0f1c2c84b79806e127c0764a738d721a845394897839e225a5bbc2d106420b9a5bac3b312c52dce5b882e100322da25b8c1bb0586028c1704b6f89ae14a2549c54915250c3e19282b305421fc403680cb061d2db6063888696d7033c35484a910e92aee3538aba96d325e43a383a891670c744594ab5878e2ad25b3c5cd03ce08fa5b2c31d0196040a5b1c105027e04025b0c2630a52149403d81390df12d7e13282610b012d76336884e96ab06dc0df879716a92d6e05282de96b30b74336856496af06dc3794b5585be029437748518b762142128c25b04a617f41284b5183162d425a9c6230aae162a5a8c17b00d92d3e2a8860303aa15ca5a6c07300ea19225a5c0150755260e2dd89829693141c36f86d2968f01d40388526968b2a5c23c4b43821e13525a0c3bf08f12cfe15e82dc967b0aac32a4b3b833e) (q (ReplayFast.packedGroup 6 0xd1c1c3815301f62a86021800c8f53123c17780dd15421f143f487b70fbe2dcc58387a9095212d43ee87db09e6252c51980c1967a2d240608bfb0df1252e0b3894a81832cf4334866705be2a2423d871b01812e16337845305be0b740dc81b30e252dce55087c518ae2c1e55087df0fd21edc3e2848f0af6046425484b507921f743ed84f30b722c1c57e8525080e149c21786b1155e2fec5b98a330df92dce3bc879509ba0fdc30e4b078fbe1fa43ee84f302321a9c06e86b1155e2fec3058b07146605ca583c077006a089c11281bb03ce1f842a8859295432a843e4880b0f7a0cf45478b070f5a2cf45a48b5b96a20e2c1c38a1b851a286a5a8c15502ca1be25a4cbf315692cf61618b5a960f202c3de8a8f01ba046415f86b1069e3114577c129070a01dc0ba4ad3867a1f22566c35915992ad660182dc955305a46224a7394e61f3a550c81f095228544004a73895229c650a87c6941b1a9c5c2498392021f324b3c31d04121a9c2e1858f0d060c340a580f51305257635882bf067a0d3c19a48c988be034c04f86c71775075e17481d717551b2e2ac89668903224c3018570801f1204348800f0fb11a2606787a6801f1b2c10488c90d12003c067831d12b91b2e36587c092bb24ac186868505a6246e06784a915de0032159c683056602e2472c1b111c522a6049895c8d971a443ec800f0d96319c344836d063623240678725060e227433f868503ce22a44728c6b01f6009c48d82248d97232436584a9001d1b2e365890117a127be1e38b6a9387021432b46cb9192003c348868918ce1b2c3ec46d1851e2f7a365c45703561544067848701721a1c35b86cb0da2270a4eec5ff0aed003e00787a6913b0c6c4ce820f11391f5e18e82090fae02e418649db863a0824183430f84120c3a4e1c46b08d2270c63849c58d72143436e49c1832205fc079806d041e0c1a4dac3b903c215da4cec19102fe01b24cac01f1755263e2e18b3c931b0614036498781261c4a4c1c8ed106125be31889048117022c32a4967841a163a45cc98b131921de10088b88f331e64638403f807e0412025c04b10ed25760ae8b909143012c0364877830a041242ac28f0b6d1f5e021831d04120c1c186893d114203ea159c5bf11e900760218100801f1a2400e800f10ee1a343488c670dc6215402387d70a0e0db418c86d70db219fc35b82b290ab1a44344801d10ee319c00780dd10aa1b8c283895d0fb12156371868912ce2672159cba7138a18cc42a82b313b5259e104836d0632257418383090a162eba4aec20906da0c644e086d6920b164c46e858a90ef2404464800f0cc60b7c22b84a5015221dc3d74901867a1f9a3fec0b113dd003e00784818d1a205a023c68d0d1e1ff2007c8090d221f64344801d18ce1204464869112021284238857b0cc608241b6804706320c1c48b892b061202c406a867f113222a44078905001a1fd4408881b001e10b416f80a305ba06c40db823b0df6009c3aa8aa0927b08245d280b8920b203c2508661072e054c3fa88111036039c3a282db09ae28343bf49018b7e154447a87d904120db418c80b90611011e1048457094e2aa41e385c50906163c4ee850d0ab20034023840087bf11a41ef846c89031f9c3468901102e1a443ec801d18ce232422b85c30c4e0cf4344820916a6162c2c6867b101205bc4c380a9188e0e1c234834709021b72480c68d11920cf440b88090d221f640b784a118ce198c480893d05be0e2c055838705ba098c0b7881b10221fd414981b718c5203e482880f0b5e1fca49ec01d04121a2425383c70b8a163c4ee88c1130e02a46234901803a082463380dd0d1216fc2a8890111ea162c05c862d130e29cc0548c71188e25ba482c5b30b561fba464c68f10011f4e6388574803b00743e041ab877211aa00ec1ab003a1a2463386e30d1a1a3c34887d9102e20041b6850711922e1c36c86b70c62100442a84a5127912ae1a087ae835706ac5ee87ae83571a3440b87d30232319c0d586b70cfa19ec348868f003a1a2440487d91002311c255836d103611a437086270db212042c9820f16a229c23e9cc6703561adc35c867d18e204643e941ab98ce1a44346801d035620243ec8817102222a440d84ab131e02a43d748a98dc2189c45444ab823220442d881bb0d1e200422b86910fb2128434688170cc218e42b285630746103425587f50baa24141de89dd0fa7311c23644ab874606ec33184570d120f3c25383c716e622c44328aa908de0674275850d09ae0034292805d02a6243c08f41ab98ce007433181ab12ce1eba0d5c6910d1e1a3406e8689023220243ec881710020db42a8895d08ae1a1c3fa81ab05aa0b4c40d800d085a0ee423684d7188e18b436e84a113690fce2aa868683572e5c37085510c4e16ec343858b115206aa028c3b70c0e15e200ec7c10d1e1a343e98c670d12014424784a3003a1f8c3ee8ab50fb501463e98c67003a1a3c3ee85070d1a1f8c3448457094a219444883bd078e02c43ed80370b72243405487a909ca31541ec401d80a21a44347868d0fa6319c06e8689003a205c400881b1022115c252862703762d2458386b715a500761f9801d0956141c3ec88171036115c25285510b76189c44886d90606162a255c3c90ffa260c3ff401d87e62654255801d103526563ff84b10039) (ReplayFast.packedGroup 6 0x275a5c2c26104ca2af655e82f8930b19e44c24b7d8cd219b416382c90f1a1b0c2b285d91769261615d8685130a0bea5b9ca4f007527ae05889ea936326c417c49eb8d4a020c17d81e70cd2236436184eb0c1627aa5adc1f30b352d3e0ae8c1092cf20244b387e6942b0b7c00c83aa92cf01143e08a15169213cc1aa848f134a20a641488c5169e236432f86ad0d5e259c17c4a15895228524b3c60f0f2707bc3c9817112cd2d262548800960f00841dd4a15942a1f52578cbb90f0a27841ec83d5043a10941c48af70a3a1b12577c40f0acd2ab62c78589034a2ab24d2c1f30b4e2fb46078c0713490d5e03b83569417282c1ea47939562197c35687929597169c1aa8aca839f078c0e7800c959707cc4298c0f105e0b2446c861b09ee030c38d871f13321c341468a4e947b2eac011846a942320140064923833e1c4a094c2c105861c4a022c045103d03060ae8a3c808b03040948045115f0b3418e8923115e2392491c04f00860ba40e381d918462eaa472c2e917ae071c006480b8b021994512480584022012022c04510111f965658386808b04a418e80c1101601145778922808b04a406087e3008a0f343ee831d09e6124c3ef87db11ca02c406380cb08f628443338a250fc92396027831d020101160608044916716fc5be88b29017030409488e510162bbe10486a7063a033c49588ab003a0032508c04f0b9a23b44748a1094e3013c1d885cb07dd284645f800c91cb04a40608045101509f6027831d0b9621dc1f883ef076a003405c80c70206022413e48df809e0c740678886808b0c7402248af818e04023efc5a5077e1f7a405c8a914e11f7e60f8b5a8f93113c23c41299826202c3e481290fbd202e40587e6903304d423d480b9826201e45487cc8fef2cf45a4414f915e0032022c6a9019e053c0408101008a0f2a1f4c3b10b8e0fa23f6c5f1162d011602280b881031aa4067810101fe020413e47cf8b8e2f9a39ac40d16d10d5e03d852685cb0a3437c40c186ae030418e873505ca1f3a39ac3570fd2202c39a80c10952200c40c848f096a1fdc3f6848f103212d43fb83bf12f6169418e80b1018e032c07a847f08fa2bc427a866b0b06079c46f81d3100d237e40c87f7077e169411d8241050a23b440e85cf085a21f45e6860d0aba2c1420689a916951fb61df897b0b4a0c7417780dd0fda1ec40b48343167a0e1c1a3830703ce160c336866b0a9e0b7c23c847d015a13d446f47ed877e037408c87ed004e0f641ed88e312d6101400d88e5130f114c048847c91cb255c38988c9833e160a403c00d100b071411d87f985360aa403647ed863a2b4c07d815302f2310c56647ad840a08ea1abc0c111960d5a172c1d105c90d5e50887df0e6a2014060831d0f920d5c05880cf019603d425a87f90fbe1f2424787ed0b4a0efc23e8af10cd6184c2c1880703ce23b4472823a86af2014464831d06ae013c57743578ff2123c18e821705de1fb42d283bf130e1eb41a18b3d16b613e427d8357160e0e1c1c2815302ca03ec01383db07b2101400d89570b062d7c6174b07868e1afc585830686af0d0c59e82e305ba02b4334866d05820d5c2c18a8f8dde1cbc0fc498781ba0464358834f057e0cf4471833512d60ccc0d08986919312bc1e5831d0d5222ac4648a8f0019284650880c111970c744654a11960e284427984a90fb9284658387350fc6123c50880b1019e1f7425a8b350fb52d6e23c86670cd61b1462e858294232c1c39a87e301820c7424784a9096a1f743ed85a5077e28441a3830703ce2d1258fc04315a603ec0bc806c960f252c27984a90f8e22a615f833d05be0b7400b833d057e0d3c3588335188a22a41c24aef81f6054c6224ad38092061407d498d82f22632464c2d511912b3645e8306951f0cf4021834f14532c7c1c3494b8d6228a2060cc1301810d66301829f04b503063f3880905de0d643e68c57103e1f0424784b5095203744a58acd09e61ebc06087f486b31f343e0881f0e6a12a425a87bf091e1cd425a88170232037440087f509e60efc5bd8b4f12f611e444f86190c360d645c2887b06fe101a3dec179023d04a63de8129151d2aa627a847e951f1eb4539c343167a2d245478b5a82531ef406e81190251286e038817482531ac415f833d188a28ec0948175069e01dc1c2494b8f8e1eac0b48343167a24cc1c38b49143503064a580c092cf0e242038967050e0efc3ac49678712101c293828d142d183e14785b50c1d256e35886c48e6b304c39a47a98cbe13cc40047358f520c7439a87e90fbe12a4491c7dd0d622e1a39ac7350f92202c49187ad18ae0afc358834f188a25ac08d833492471cd440587c90f52037408c8ad312462c1c1e48967100e0afc358834f188a28c457747358f521cd4539831d04121a9c2478c57160e248c1e48ad915521ec440187f71026259c0b485af103a0e2c1c3882515fa30ec1458285068e13b44ed8a2301ea256a554caa916e51cd653981190f520cf45b9881e848f19c419a83390a920d2c39a824696e7248c10486a701ba2c1c1e48ad9142a2dca5c8c0910e252e1e27982090d4e231436083470c160c24341890496e71fec15f86b1069e238c4b58335036e261e00b898692470c7410486a7009e1714459824303620a1416e83850576248a583c31d0412033c49589db141a)))) (q (q (ReplayFast.packedGroup 6 0x329e02e8124994b30144d94a1b870a0884113812d04d6286a0e3c2cf038e0baa5f6c16d006214a403d82269717139c1d68b8a975716e434781f3077e10ac642897b0b0a13d4336854f0a9a301c17e826f017a2eaa48ec0a317d923c625f867088bb154448e4045801e117424188f10a1a011249dc4cf12751b1e00782bf0d8d32662e1893d1269122614482910e19032622f80c909112eae44f887b0e121094377802f07b5236e5d5846b000e3262061c2fd05f204d406143359926005c46d83350d8617840d080930e6d27b6649801706be235417b88db0d8602440cf89ec97930eb420048a39792172c47a88a2895712ac3e64b1587622c542bb47a984361ea2651c73303f525d6342844f12ea0c32650c61503e2161264fc291044913a61af84e895071ac45414c9d89d62cd2599c0331665326e1628a9918552e962d48ba49933007c5ea4c978886196a099c363066a04cc3624c3f8c1a30fa64acba10aed324e1b0833304d21b0a648c63d11f92bbe2e48aee991f0c8c4394bd597aa04024b7c20712dd323601182ea991704fc06b4c8986ba04dc3b94c87832626740224c858d1e0efc2d2858299070b341898308990306ec1134c65825a319263fc40b0ac129a61a98a6889fb13f423d4c7d8c02197263dc209126a1a0c2c74c7995fa1fd25d7c0bb10012ac62ff8ab08e470b5439149bb8b9a07541d889ba97032e045d7823c98ef02c463ac4eb08fd310e6388c4292a3254457e4c73839208f2637c19f0dd52d5e0df8b569687143c5a149eb837220f21bbc9eb09f905060a08376809b01341f64c6d8b3e1602630c2eb18c20b9a2f6c5ed04f618ca635c3490fb1319e351891698c700c4146822686870d0c3e6487185f20bec0fb81f512a9125624a887098c307441954b9b880e2e6c2934c5d89d6261262bc2c51299315625d8c70989b07b41114c438c0215c261fc54d0afd30be054896a8b4316842d187b8945f1a5c5174c2588b62eaa274c6b109d2235260fc27708dd30461d383d88bf7154c2fd4bc98b962ada579c3b908dd1b2e2a885bb125e15c43658abd804600324b8c02f12e1236602780431755078e0f182e88d131a2440046178c2e07bc55e4131826604c446c82fa825f0e1c1c28077025d259e16d896682eb0d0c0ba49a58d362bca3ebc6a70fad167634d859c91731a8c45c42e586860b9220bc00f082d1a5634a89a488571a6421549f586ca27d2405c693101520a6349882883af0c8c0eb491b88ae246a4e0c31b13811f5e2df87d6970f1a645e4459d8b3a2e1a5adc69d16b50c3e353830e92d3003c4b44b9385aa2e4a607c4b515d5166e34c859a960f16fc63043af8b760eba3aec5550eb91dce00787729337003c4cd49c58d422712365c6a70d95106e19082ec84ef106c58341a984ee06a2601c04904752fb616182de97cf16d411244358c8a191c204843497af03540364bd1852605960b2838a941305845044bcd93320bea5e3cbf105d92ee605880fc975f0a6c0364b2782d630fa50eca1d01d529b63c185f892071aa448148e582b22c9a0bac385070e0a4c14588e4825f04bc0ba4a6782b229b2531ca6714c52e9601b8224972f17344768b7d040a08f25c9c0d1021a027a5bec5cd11da2e4c0364b5590e62fc24dbc427136d2d160248104926b1a9c49a4b2782d61c22517c2f7145e1b0a578c7d9062b0c543e0435983c20d62577c6030cb92b5e01b85b9044d2b2e204852887af0f5c1ee85a507892b0e30586568ed31c143b444558f2e11543384ab583ce009c11f4ab18aa615ca4f5c6fb0f0126c635784ef0d8926b62058aee808b011440f4967802e1dcc04889669307078c17649818762260447b49638762258c4c0cc2508d525c601a8b3092cf0e141c3899b00ee098461742e587161fdc1724045808a20224a1c68305d123960aa87d09053184c4b84807838a080c11f4045808a1f9a387c6fb0e1d011602284c7100d075e472845b05d207640eb47e3898e1f1a3e8c7090df22d5455a47bd8b32250a3d4c19f03f51b1e35886708c1f07545e344c786463052022c045101111e619e8b3e885712442d483bf1689105e4c08772808b011420b87b70fa2259c26387dd06be124c27989a508f2209c46288d90cbe11a405f86ad0d5e0be426b81ef0856148223cc677089e1a044d2847911b2197c3f183bd1361131e20b87b7008a1f444b3835f098d13a656b86c4898f115c02287d10d620b1446a86c510a602c427587e3135a1e6a20bc045082e1f043ec80dd158620041aa84f3092620a2215c9f10c3a1d643ca842b0df9105e3e0860f12ce011422b80dd0fb20d5456186c7023205a43e688170d4a11a423584d709d2105c20084bb098e120c24383c701621fd42dc87451036214404182fb0712204410c8b7c8d8f1f343d787a908ae03745618355102e260c5d5845708d213840ee805d05d6261436387bd0a29260e45883c713d51ea622b81ab03be24c452489f28f2710243ab460f808a260c3e080dd0fb20d54561880109e6124c55887730cce1ab435780bf0c1e2c9c23c87930f512b0e1aa89a51595260e02289670f82115c23887d915860b5c40881bb13062cfa561c0dd159611a423584d707460ec41aa87f5093a16e45618b2703de2bc2405c61310152e460f58b9095e707cc2d3858510b60ef45794b8783e6) (q (ReplayFast.packedGroup 6 0x33c643c88a699df0b3435386868ea71d4c3be4ced89d62996352845714c933ae4d483a890870efc2168b0508fa11fc016845309ea210a674c60b0b11339e21d8542899b2f14104892b07910bce33682f30b05132e26584cc89a313442698686937f12b44df40f181e20ba25d4c1d91751339622c8ce389be11a2670c43b09c614e2469c5bd0aa2234a532c3c714c9022629e80890a712a5635085071529337e21f865c99bb1a2c3604cdb8a72150c0a1819719ab01b415286290cb5333625b81950a85284e2e18a1290e31a6c43847df8d261f7a4b7c69312dd324e3588c9282671ac40994ca98d3233524e5c5a91395185e34b861698870fec62141318d2e04c248cc325123129c625a8a7082ab0cfc0aa4b418d322d02650c5a319412cce24f8b32968b0c945a24c87895e3332541c69715051b6e18d86da93f70c6465449af80d2321a404c5c9135d1b9e25a89fa8a2f145c373419b8a2e066a25cc51709711ba628b86e88893145c224444d8a2e1132223c517088d145628b85148a27145c28945418a82202229dc53b101114fe29f88088a7b14f440445398a7220222a1c5431011064e0c98808832f065c404417d82fa20220c0c1811011060e0c188088a03140440445358a6a202226fc4df101106560ca8808894b129440444ad895a202225bc4b7101114ce29988088a5f14bc40445378a6e2022222c445101111062208808887f10fc404452d8a5a2022295c52b1011142628488088a17142c40445058a0a2022281c5031011141e2838808887710ec40444e389c6202221cc43910111b7e36f880889cb13944044189831220220c6c18d10111b9637288088a6314c440444b389662022371c6e31011063e0c78808896312c44044cd98d4a0f1c2c7445d83aa11724c9c3471325335e22b846c99ab125c5a0493f902224fc3e04b158a52149403d84ec945f0d7c51748fb8aa62c5239ec0770e7a299c14c43d1914e23ec1e88a0299a712645824919933a081448c88a4908f0a9c423412b857a003c59f82df02560bea5cac5cd172924464888256983b0b5460e4cd18b8e22b2667c60b0b25242e2e5890a968b06445a24981896a2602138c2710421309e0248244956f19fc392497f84120c6415a897f0fe23262538c3b114e2309c1e6446187622adc230846c82ff05fc1524ccd878e0322616c33f1859078e18b82cd03c516362e1858c9997129c45848a3896a228a521c2f711aa07ec0598a4291bf237c1e58b6a999306ec60bc2bf06820b725afc547001e05543e8834b16be0e120aac34d02aa0e1a509c2090d4e24f4418830d004e284a58fc0b10ee50e3e192838f11322c2e065830692df184c2cf83bf161625ba4cfc613001e2a0a4b3c8ef163d04ae0958966810f0e6c138813f010e01b247ec1f3057a003c17e899f026a23f4606826300e6305a663c6a70621292e1e08a4a98b7080c2c64a3589ee28d42924a65894e120a221c0a914c901362e68443009925be1df85a50c262e1c0588c5b105115ee2e186a70412163a13ac57b04e917b62bd85ec902f25bc40b445d88ba205a64ccc99102d31ee63d8816945f28bc40b48f391e6205a365c6cb102d2efe5df8816926b24d440b4bc5978a205a4c0c981102d201e4038816916722cc40b4aad955a205a4f7c9ef102d28365068816861f0c3c40b40478af6011a159c2b3102d24f649e8816931f263c40b49db93b6205a44ec89d102d27064e08816960f2c1c40b47d78fae205a482c905102d0ebe1d7881697872f0c40b48cf919e205a2c8c591102d0f861f0881695b32b6440b485190a2205a58ecb1d102d27564ea881691cf239c40b48b7916e205a580cb01102d2d4e5a98816925f24bc40b4abb9576205a546ca8d102d2a2e54588168f7f15ec3df48f791ee205a47fc8ff102d241e4838816916322c440b420f841e205a103c207102d080e1018816841b083440b43c7878e205a314c629102d18c631888168c5b18b440b46238c46205a2acc559102d082610488168d3f1a7c40b46a58d4a205a2e1c5c3102d16fe2df88168b8b171440b45d18af61742353c6a7102d16f62de88168b83170440b48578af6215a109c57b042518ce2bd8632842b15ec10a45938b26205a2c6c58d102d162e2c588168b1f163c40b45898b12205a406c57b1019189e31388168aaf155c40b45518aa2205a1e6c57b079918de2bd86368b9f15ec2e743cb8af60f2a418c831102d16ee2dd88168ba715ec2e94cc5868e0e62542c3471509330e1ce839b054e0ca2095c12b070d330605d88d4997f08840398222939700dc4e54cad806e2b5c47d8cad044527760ef855313b92b160558ac4997b02dc0ad80e69977135c5894a1b94360e2a19ac33d069e1ac415f800f12d60cd447146db809e033c36d88a5133927b635889ec929f0c6c1cb82851292032c07d894f060d32e60dd8840996f1ac419a4cb38df232cc43d40f3933a03cc4524a71896a29c265ac04f064a0912659cb5714451b6e25786da99630a242db4b9d80862e72639c20118e5317e22b84a908d10ce615f833888ab003c22a401385be0b04171816f01ce03b41c3838b026a01cc0098c5e995f171c4694bf985a2223230bc3650c2d21fe34886b110fd057e0af8bf897ef19d45fb4cad84c22782655c6a10da92f1e4398bc699530e841cd836b1131) (ReplayFast.packedGroup 6 0xaac4188b9501e6151c4b98560809702b402587ff045a170a0c9cc1d0019012e09786a3063a012c1048c1d02961a0c1698817001a273c4c5806d0196276a0a5c12f063a1a8c60e81131172052c4e78a108097012c60487c68097012c0268639015a173c02788dd025e0c7425b83eb088222e415d82dd03622d8c0c9404b8c7202b402685cf096a18e4056804d0b9e013c46e831d07d608bc3d58b8b00961132117c0ef0fba01343fd810398762d7a056c12f0d7a03bc3ee831d020608bc45c8067009208e440282a90082091400681d1015908e609788b900920c7411c422f863a0b54169800d0082040c1e4812f0d460c744c5822d18f5040e097822f020622e2117c04f063a08bc11cc2090552090a117c04f079a12d41f741038d0a0b541698c0f00190136097831d045e013c2e587d710ee0f3408187ff0472013445c868305aa242c0064239825e1a8c02787d7079a09f418e85cb10ee0ed405c83e3001a22e45d380c700ce0adc1858b7d0ade1b3a081c0ef0fba04bc18e804f0fae0f342e5859f047209141428283076a02e4081428387da15e421189e8847306c40ec823391c61f1a056c0ad0f8d08c618e8966845f0f241168bc4825f131c3e380ef0fba0cf411780ef0fba200c06e84c70f8e0afc1a786b10d1622a43628c93025d08be1178c130f8d08be07787dd100631144ae811b12d508b646f880083270c740828193034a01b2114c26d151d02b63fa80dd042e023c16a8229117225ac47180ad002e1ec41168803124608aa116c2d5063a240c22f820515a502b606382d5011e03bc18e82ef042e02b446f888d100608ac0f3819f060e2a3c0a3825d06f108ae642859b0a9e1baa114c68d0092031c18e8229135e03ea114c049018e0b5418e86a306160cf41a38a28834b0a6c3d641138086012400682d31171040e15488b881eb010c5d140f3863a16542cf85a50b321fcc3f788bb03aa010c079800d018e0b54024831d111a03d41178acd0cea044c3e940f580920c7407a8147117a08f207ac0c705aa0c74476822d0296051c33b809e81e70c741558c7281df040c0798231063a08a4077823881e703cc0d2810303a603d20d2c103063a069445f8899034f0dac58540f585420032079c0f502060c7407986db0b9a0f3418284b516da069c1f5822b168a1fc4226800d0826119c48b422b81ea1b6c1e684b507d60c745b6819508821fc4181853308ce245c00641a7863a2db42e58103045608cc1d18abd034e0c34141836d18cd0a0e36d80f5020606c41878191133a1fc4141860b114e204c3fd86b1155d0c3e18e8d0a861b0c740e44305879a008c25a86e703922d141f584130899076e228847c83930654259810481e7040c15081c9001a076c07941c98206072407942a1818e0a82079c10304660c741868677054228f418280f3072d0c36081822b063a307418681c500190c360e9810285430c74452899d01f508a6081831d045201243f883068207040c4fd82a112310c0e18e839f16ca2262180c68d152d08e6024830c82070c0411c8205133a0c741818103009208b4186c7f1072d0c0e11c8205133a0c74065830311320e5a11cc31d071e08ec02487f104710c06079831d060222641c780cb045a03ea180c0f3063a0e5c3f8804904760c0c07d423992320e5a07ac31d04120c3c11c823b11fe012455d87f10d0a276c07a88d884730c3c18e8301009208e449e8aba86030714104831d06021a9c18680c703a60032180cd2103220c74691830101f5348e6908191061e0c741cb4d21861e0c7455d87f10d0a0b541698abd072e03cc235444b88de112c0338085020a03f44318c5f0636036a68fc6b1069e068268ec4a508ae1a8467f44618b96118268dc40d08120f5268cc193030201b20a0c6d30dae262c14081409a2f15641018cd89a2b079c05889689a2712c4688c43f0a8526f625b89bc9a1f114c05e847a8f930c9468743df877a1f241ef4d0f856a0e5a614c32118510a86150899c8f4322143d0831f0f39242e0ed890a80f301e42924d0d8aa215ca39cc7070e710bc633782f108f5342e02784b5020901e603c85209a031b940ca839e993f0d540954ab3851a2aca606c319056a30343728398981b1b9468046f78dee1df2445c6e511152f36301898e973b06e4055883c949702ec05b86f912aa1d445254b9393322f3417c80b303d61bba4fcc1bd13f12d4e0188c9e934f0af460689a705f922b62e588ac8547129446342418b8608245a941e383b20c8c0048043173a078c12082a304292b4e0638ad3172601b261cc01b00320b8a5d4c3231751089e5678b210df20a1c1a8838480530a44014822691670cf4095433396ae299c61c86f883430cf415f8333070a0e1c471896b123a097c0d08a67002e1bca3ebc7d7018e22ca683c33d1a0d34262d28ae89a0f0d240954b5f867a16645af44118ae210443294c27984e01b246bc5cd11ad341603788709a0714f420985408fbf125c27987de9a031fc40cb89fa890b108c2424cff8a0e120a437c33f10dd33be2b188e10a8a33ba67ec1f30b4e02ec42d4cfb853e196267cc183032e01b23b8c4dd0dda1dc267bc06908912bd60f38af50475337e2e68cde8d9f1974367865699eb1e3c30e4995864228f4082899512c133563728197030633523e9c5fb0fa533ce22c84df1029))) (q (ReplayFast.packedGroup 6 0x6c06e82c3017a16dc1318291043e1bf43aa8789078210b432182830bf116de2db8647078210cc3aa870502750b0e0dc82a90a9a153c33685a7105e07cc2ce801b01ba1bbc1614711844232fc13187388957109c2d3882f068e006c3f38711055e0b5c255839d0dc2239a255c1870955109e45e82a90a9a153c336854503e6169c417859d0d22006c06e87ab107e0c1418686ef0e36030c5d58691107e0c1416e82c31892206c65787f485871a44213826305851eae3f38711917a006c3e6832116ee225c4c1800c8837106c61481b11481109e2db82250c8a191c03a8409027617e43b6870087af12a422b86a110ea2f3c1e5401b8f4e33f41eb84a1117a07cc2d3869105fe216c1548585105e02dc2a2854f1172098c45f83c1006e272c0d8801b1892109c52d8bb6884f098c05b88ab171e1ce21ebc7a711be0f5c251871087af237c00dc5a70f4e07cc5a98639117a085c38882a910b60f3c01b8ba5139615142a680b70ba60a240d886f90f561d4400d83d7084e15d45588c5510f51c462d381f316a61a4417f82a90b0a216c2a788b9078202dc144871091bf22f446f8801079e0f2c68e88e7954a207a46fc7f51002206c2e383b109162e6447588dd89c6100245fc74f0eaa1bbc37e830d13fd22f62ce881091732e945278ac89157038406f830d1522098c4aa48a9861a0c1438946f5860a1bd23a0c2d112610a562a386130d2e2c0c41586e707821d543a887411456190c32284330529223e2bc879c90ef0bdc36181e7199d21a6611886585aa1a1a421c4f30d622892418cc3b018220665ed828b0df1205e2f889888f7b1fc41cc42b381e60aca085c1550215104621f85c119a90d6e1df865e861716ec3008410810f021c1854267877e227a020c35b1336099c02047ad8c920994321465f8d1a1ef2307c43f0f59168e2e4860e8aff168c309842d086610a437388171016197c36081f10cca199c3568af70afe1dbc3eb8ac6902f168c309842d086610a427984f7157e15345008ac11941204e256819508ae2652402c3db16960f52401c43f199914fe3728cd50cba14fc28282a48ffb2f3c5898459083a100234dc69b165d021632d8bfd0892314403480850fe722fc10a47ef867e311a3f1c20f00d90ace15989348faf13d440c47b1887e1b7c29c47ad9a32150203ccbfb00f21c22266c4cd04122f0a1b3c69706ce29545988b288f5707cc34d886910b6153c4aa4791877e2ecc34c8b2b017607d40fb88428e6b26a41d54723894a219237fc7bb16d61e7225ec4bd0a511b9e2778aec897b12f429346db82ba05c438446cf84d607e233acaa31335022e04584488ab303fc5e9810080b7156410686a7151a016a2efc6a904bd17763588a2e886310c43244579863e2d544b643ef8b6a184c1f7456f8b3e184c34889cd0cd220a417d87fd0cbd0fbe0f983ee828b1a440a2413182b60d9c09844e982c61d1221ec457094a13a206dc45b08ae036a178c43d05e20bf22b5c5b10d2207cc2ce8a0305fe0f043a78b930dde266413781b505fa32fc52545698c72223c2e686548a670e8c278c46f19ae12e2150c6ef0541105e22b86a5082d135668c853a895f1b7c54a448b896233ca233c5df0bb90e0e41581f706a2301a09dcb7317cd04ae1c18381025504c605b813109ee04ea22fc3a900320054076445187461dfa226c3231a15110608d8040883318b436e4413963e03ea1f9c45709521e6a1f7c80b09d626921f6c64304ca20d2163c49d0b5e1a445538a0106ca13bc361875b04da186c3a882ff05f20f1416386f3176a00b41ec43eb82b613c21f3c7a90e621be21c7c46d0f220e3a01cc42d0c8609941ed8b4d043e00e437f8707017e2aa21f1c5f10ad615a46748642876b158454d85470c410e3e64683ba86f313ac65443378d2213a2198c6df0c4e170c36c88e70a0e0f22187c26b03f50c36008801704450c161648c0a84fb191413e864286070b1433842c38e360a4410c8709018602fc17e42a98d22169c43442a194aa278a14dc5b91499021e043839881e708242e280f285271b9466f4283881a10241ee427d80f620d212fc2d307e508e6152839c846729fc58d423183ce275c104422f8c3e08b61378265070908062bf858304da07e20b5c91d151e0b0459d416585ba2d6458c82c1058630e439a414b98de08aa085c34b0fa1010e51f82bf05be028c0558a0903421ad41c3838502d62c6c0858042828f171468b41458b46122a097c0a3166104563728cf9073d044e0a284d48047008c5d840f386320dac3f8889912f902b609986f881030aac5ca405b8792164a026c317059a12b4040404b892e25ba021c25f00830cc433483368043008418e86a9019e22ac021800d05aa24ac3918081040a082425783cb0081010e067831d008612a40804041863a033c22f8ad3013e2eec0a384cf0229008607787dd00420cf43f1402180420b4c100814a8043012c026812f0d4603bc3ee831d00420b5460e88b900920aa402d804103620744119405b800e2db41dd404187fa106402d89108043012c097831d02262af400680210476273c3fc898b1615008609781130042012c18e81a5009a082405687ab131a08c4082804107ce173a056c12f022600843ff8209009a1fec07787dd18121f1c5af829302ca2d7a010c04b00420e8c02687fb063a) (q (ReplayFast.packedGroup 6 0xe5a393c43b19f51c864f089e502e51c7e359878a8e230a1c60d470583660b0416e44398872150a37ac6e510051bc600d8c9111c108762cc868d0c2627642bf86e703e22f8c4688291043a17cc2fa8af918ca21ea36dcb5312a910be217829b15ae098439c46a18356303c2358a3d04ee096a1ebc3d708d51a6e1ab87388533169c0f98691153e088c65f822100560a645258b290e75199667b86568c7f073465246018c46222a2fcc3a309ae0fba2f1c9b50d0624c22b5c5b10ad607cc4fc45b788d22b5413c45a9887631f22cec2b50b920c6444d81148ab7129426f88c68a9b0af43ec450980421f520a0c06d0a1605042a044ff8b522ba2262c24b00d912ae3f98242884f1bcc0ad86f886730afc00786710bc60ce2126c55b049a17ba20fc5c90bf5106e162878514bd0fbe3bf827908d90fa60ee8b7487af07740e58c2284f322d413c82ea87030b445f7437f83ba072c6118a3c84f30774611427384f209cc129437d980a15ca1aec1cb15790d46305801a849f2f8464d41ff8ab61bc20d7c55b03fe093c0d7401d864a266c4b48347016230dc3d28191003a107a186c23b047a013c2e742a984da09bc4cd412b83e604ac4a941478d4a321c1e385c5028e23a400642258c26006a0e1c6ed14d901de3568a7880e3077c1d88be513ba1ff42bb406583860194473807705520d4434885a70f5e01c43fa8bab16920c32038c071096a0c32038c1f3058a0bf405e8853068e106c0c38939122a0d7406e80710162230c013822504461f3425a89a717e6204465d8b6086a31a442d3848f09260c3640086a103e60b1417e80b108ae0f5c34d854710210aa649c87e680ef019403b89390f9a1f9c0a2c321145a22d45bb800c80ef1a440e1806501ba07cc1628c17068206ec03a8493175620443fa84b5028901960f982f7103e01943d3407182e601c403b822480cb0aa434885a703e6070c162885306ba0d1c17e89151272006c30584a106fe1b64275835103e60d74293840706fa0c3403287070e7e1d8c21b803715010dfe34881f3058a0bf405d80b110a60d1c00d860b06fe13ac40086a10dba19f4448848d094e0f2a1bfc1c30d2207cc15482c510a60d741a382fd122a24e43f386e106a2169c16281c309421a440f982fd122a006c186881a86fb00c41ab8a9086a31f9c250801b03e6169c177815302da038c032822504461cfc0d88299050a085c31f852109ae1ebc4d08ca7068b22d4197ca4900190c360f98b530a4e2bf431f8a4f14950aa649c87e70d22169c0e182c510a60d741a381f305fa245400d860b042e239c3d380bb0942058c40080a7138a0aa440d86e10db232ac27585110d6e149429382a50802135c211865b0cb2244c30085d08553058c0f9860d16a62094525887b051b10b425e41c3858a214c1a381f305ee24e400d860b0386207c34882c505fa0a3436c8507175e1e9a0e1c1f3058a214c17b89390036182c3f38347032a207c14686d90a16070a146c6e30fcd08e62588b12838725241ce413b857a265c4294075857a0a340d982dc80370c3400d8075027612b434881c3068e0aa44d2866509d6141c28486c1103a24e43f481950dca08e2186c01b00ea04ec25683ef134a089e283881e828b2f941d882dd036215dc2ff87fc827701d42ce82270b4e07cc09d8225051e200419782890522088c0e1801b10b604d405e86f917e605143e287db0fc212cc4b1413b844e01d400d80dd03e6169c34883450b0a0c3432383d302761da421a4345844e0a3c3f38145803601d40ca822710020a140e1834703e6169c1ce83970dc60c8440f87cd028a2fac23b880a865f07cc2d3869115f50c361488c3c851b0af416e883f03721bd2113c3cd00ea006c0f985a70d22200440d8afb0fea12dc21f859d07d22042095c1bb061a23f203ac2a90cca1a4403a848f0256269427586c103e6169c42d858501620ef443a81cf8d42207a095c1f30b4e216c03a8493055219b4348801b01ba12742c283c10eaa1c840618091011e070c09a85450b3a04ac24787fb0fba1fac1d881cf0f8e20f40d88cd10b6e1ffa0e7c321039e25820e1c5a7105d04ae2d38349105d04764008b990fe901d60f985a70d22216c1548585105e04d42a7811d06a201d45d580bd08ee04ac147828d07021c1c5cd412b949e08943798b470df101d62d3882f023a0aa42a7866d03e6216c09a86910b0a167400d80dd03860d441aa813503e6169c348812b00ea1c3437e877d0e3e1d5416180c3078202441e9883f06fa0892095c69102560dfc527822705be0c1437941c386a20d540f9832f07021b6c1108a4f0e52070a197c1f300ea1c3403286fd0efa1c7c39687550586030c1e0800107a62a7203acab300ea00d4161875307810b0e27f8526823b109c45e82a90a9a153c33586650cda169c41781f310b604d434885850036037416181b1039a0784110871109121c7c08e80c3011e003208ec135017a11dc08e42c38956109c45e82a90a9a153c33586650a8a169c41781f310b604d434885850b3a006c06e881b0b6e02f423b811d0442293c1618726823b098c14884890df21d0c19786f3061a04744f884c509b227ac1a2411d8a42149c08e81728b6f169c10b85b704c60a4437e875507820f3c21685d318b2190a161c2a90a9a169c41781f310b604d434885850b3a) (ReplayFast.packedGroup 6 0x207a286c50d103d1446288881e8b4718c440f436d86da207a2cec62b103d15fe312881e8a0f189c40f45058d9a207a281c6e1103d13fe34f881e89fb1ae440f44e58d6e207a270c6a3103d1336253886c895f1c840bb449f893e20da03cca3500f1128e2dc8cac88e71a4c2bf40c181822f6a0a0c69d0281045616a811488330d945c243ff8cee25d21fdc00710b90ce6359833886fb03bc2ce435780ea13321a6c6991a110cce2508cbc86631a6427f430b8b661d0a179c31d0fb501c625a807085e3154418542e3896e183a15bc1cd06f9078e2e481e28567198c17942938946247a120c2b70ed1082e0e6820a84670c64159422f856a0a4a116c69d1a1d08ae1558aee83f303bc44d41c18aa614120d3c6030b45068618d81a682b31a9c120414b89461fd20a0c49b01760bc203dcbe50fc101d60108bc508e20f22039c00f00e9010e15f8013067a20c416f82dd0e2a1cac00b81c08027010c0a5833d02de0e2c009814110360e1c13188e3018208cc0d887c1052e1cfc4dd880900f601cc3fa83a30cc9052e19e80130282206c48e855d0ca61fd415f88e312d6347c44b81b1103e200439f81590156052a0acc1411036004c32983cb0fea00dc45788c309ca010c6248d1d10020efc1ec83a311c606c464a4141867a050411981f882830504021800f067a29f41c283870516056437e8781057e25ac68f81a1112e037c33386b509fa20020fcc0130f8207540a0822b02c21ebc2728159067a29f44b5834f06920d2c055881f03f21f62115c7c1067a0d34009838b0516050453e81d517ba25ac62283490f5e02ac40f87d909ca07e623086a30fea247400786f916361e5c44b82dd10020f240cf89d104561f641048ad8828325ac19e8043109a0d1c52b828b02de296453e863900260dec05483ff0dd21f040ea814109ae11843fa85b3085a2bf425e84eb02721b64384860b0ed6190c20784dc828314943a284eb0fea2fdc45640c58a06207a021c013091e128c25082e30fe9004e40883fb185e1ebc02180c508b2138435c8b4309420cf400980ab02de0e2c1c38263068e247406088e3069206dc19987d91636206c351806f06ae01b4275862b0db90316250800f067a004c055816f07160e1c1318347123a1af406082bf11c60d240db833316ae1f6458d87750ef61e3c5b086a300f601cc1ab82c3097a03ac275847708e6137438f8403045e100432f86b70831010e15f83fb045a30bc3d784e5067a0dec16f80ab014628fc11988e3127e06dc37780430e361cbc1a38349069607e43ec88e516360ccc351838b00de01cc40d80eb0dbe031419884b1087e219c46b814086631fd4115833087ff297440f43fb9a3e207a171c33d091630141718814845b128c3fa848f067a0fec116881509160b8e27284e30f5e100405488fa845b123c251849b0fea204419e880108ae347417183bd0b3212bc40d83ff0cbe24740b2822d0c7a2d5c533838a895f141c25786df0f623384304c4df08010ffe2a38599067a003c40d860911c10fee25187f50936123c19e800f0be20fec60283ff10022fa422b8d1d05c6206c40683bd11c2151c304c1bb036e06fc32f8583123a08b45478a6906650ffe24784a30fea0fec602881087f70fec1ff84df0916140c3d88608918730bc3d748bf95ba1fd2043c313059a021c64148bd87fa310a45cc33d018122de2a78c6c91631a2c4a548ab90ae095a171c69f078e33fa094c2e302520b72435c2ab0b8603d241bc03716f203ac0488bf48813101420485668ce71b7c40f46658b4a0f72329c48b09620ec42e388eb0802310c34088aa8c9f129c22b85c114ca0f1c45884eb0162149c0758423132118a615a86e5106d188e33f895883cb07941298b0d04b5022e045865284f31a1413c45ef88b212cc6714125824a1eba29fc1e7198d048609087ae88231b9420845058bfe26d208ac0d308ae17ba068c6e5116e0ee468685510c52188c67c8c7108b2137c29f84450c9e01b4282853d096612941e481150d4e02e436580d10bdf134404f4115955a0ca4339886b022909c61388665042106a60d485ee87af2a9c3ec435d86ba0f5a02fc05f0f5d22be2dc87f490ef19dc34086b110ed06ae35380ef007e26740c8820f15761a0c34285930b1e06ac31485d4807f0c6c01f81051576007c4af443d8d2210f2455c4e311f1225e44b82de9147153c4644815902a216c340845b136a003244bc0a911231f74151486b8a0a21aa06cc13f05460362445cbbf18b61a941e44837832a20da34bc00f0d2e1f0a43ac6290cf21a0c10385c30b152176063855890b70ec4245863e8af715142a3857a905f2fec67a418983121eba40ec7f517822002405cc2308d1200e0ea88f68fff217407447fb82da2d3407647f3836607ac41e8a7712d11fa63c786f90c42268a3f0c3b11146116c56844138092104a080c1011a2a08ea3eec4e50f5d1f6e68c810501fe0124477420b841609244e34491892231023eac7f7189e28ec5a8405580aa019c06d441189621044688418f831e1eba3d5c7a718ae20023c5c37b064a22143d9477d85521914130826313351da62e68c9687c70e8c50383e28ec712d4457423391c606e40d98a3b147e08ca3a9c83f03e622a23a1c42d093a0f720e0c1c1000602ba39fc603125d1cee3458a308e5b115c6654729855a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac03a80ef004220443f384f5187624cc1458cb280671f343fa842d093a00cc1b287e716fe004c61d8169126621243d38527051604e407640338f9a1fd40b587d900661f9c5bf8013187605a41c18acf01da1e9a019c7cd0fb21fd410b816b06f600cc60b82bd06820b7c0088b3d001e100c0ab8167023601043e886f90dd61c742a781f5080d100e15e842d093a05ac00784bd104a100c0db8b57107228ac3064403893a10b425e882512ae1e9c20186eb0e8e07d438c8407990a030a076c7d10dfa1d2c2014033801e127427481630152110c19984db09b22e2407680b312ae00cc4158ae1106a21ec0fa88b70bb221f2201c42d093a05ac3a2882509ae201462f83bf10010d96077829597ba1e9a0b5c5b302d61fd20e4c50d080105ae2cf85b50f8216ac4018810826720441a7813302ca0afc3f382a7036e06c400782df03921e9c0548c330eaa0a5418c816a852b003c16f82a706ca0f040c78295072d0f0615381b10fea003c28b85cd047a079c1e0817b072e0d1c1b5899b0fb10f060f387f516fa2e5c10387d90a8e160c55383c086cb0e6414ac347196d07263fa82170fce32d40778325009e2e542e287d90392206c553829482d727b43ec4133857e0b740b5836508e220440df83cf08061e9c48e81b70df61d541e2834f0fce0b7c05483bb1766003c649813316350d960b584030f4e003c4088217069e1f9c40083650fb20afc16f82dd04120c641538cb7068e24d4183839705aa322a1b2c91d057a2cfc4a680bb158a06dc1b28969000a328a201c00f069e1f9c077840282d7003c0b584038fb20af436e43bb8fba12940c78c1f024905ae00788110a8e2f2c10b834f0fce0bbc07787a7123a0eec15f8c9302660b740b581b713b228dc58d881b166630321ddc5470b360d3430d816a869f007c1a743558cda2f2a1a7c3350f990b1e35d86b680ef0cf464f404d85ce11b407b86ba805b03dc176401f805a1f0400f87f500ee01341638c19062f304c3ec42c7896a1ae460987d9154e2004552869c809b013440085ef096a09b4345834f0d620cfc36183850c160a14147881b087e1ebc5f483170cae1f6434a85c0809b01343ec88b1127233b203bc01f005a20443d387f50f8201dc1a784b10f4e24a4136c7dd0b6d02f622f85670aca176c2fb4077869e05bc25087f51472279c40d80bd1002129c22b8aeb14ea2bfc03b40bd8d1626c42798407118901de25084a719e2193a00fc68b005a1f041bd83cf003e1e9c03b816f069e28e4572828704f2291451e8bf109720b442388c6105de127c27b895a80ef00b434585950f82204400f87a7079e0dec1a786b1125222c436187dd148a09e4151846d0362077440083a307762b7414d88a709f2100c136401f879e1a2c2ca802d0f82204403b84b30f02007c18b87d906aa0b1c40083c9092e2d6c45888d505ee21dc27d80bd08ee11ac4b88940858f01dc2598781003e0c5c21e87d880ef304c3ec8aa7100212a422b8336805b1ec4016816106aa0e2460a815306461e9c0b78076805b00b41aa816198121f62016c8110b2a1ec4016407782c21f7434186bb08d900b63fa868b042e30541918af10f4e1064016881b00ee1eac54c82f7150610f414b857d176501de10b8c1515e20c8c2e185dc805b0c8c3d3814b0d16085c57884190fea2c9c03b802d0f561ac44588cc1153210f44f082c7074a282a016c59715be2004334856f10e212941d3802d06151ec610b8c1506462bc41aa8c090fb21a2c1bd8c610f5622c42538c5c8d071a1422d883305d5165640885950b3216c43e08c1506462bc42eecc0906f6318434186790bb91ebe439801f89661e6c34282cf08d612641a7800d003e0cfc3f2479b97e20ba23c0c00718491dae5ee87cc8ed305843ee475989c20dcc3164743844e073c3184735844e073c391472b89fe18b220ec5fd083a1822390c7c100361f62255c2810c6e12ac024871f86e20dbc03647158b9a10fc37288828dc319cc37046e38b86082411e46e189c218c236fc4e106da18ba0a6c4fd09ca1002089c14d0225101e29384070d5a285a34ec72d0d3a299236ec35f107e32dc59f46d9864a061c1d046c9823e096c5c1811684db09b436487588daf170464b46d586320ad464c46d388ae12940e78227099a1e6a366c4eb0162233a35ec05902491aee13b8124893312cc3ee846880230064008830a83ef0efc24c83d882ef07dc0bb46b99896225235bc7dd08dd1ad62f4825a8d6712644bb46a38e6a21ec016801913f91a7e13086468c1b1834321469d829a145234cc5570c4a18c42c98227079119de0d88b810ff2081c6134185830a01b2295c52b0a5f17f467d4199896214bc32c81990cb90d6e305835b0a0d199e2ce806c8333174428340398d3a00e208cc1190331018608c8060823f047c3d7412382461eba0bec17d0f5d06360c687ae82f305e43d7417b82f61eba02cc0590f5d017602e87ae8317062c3d74185830a1eba0c3c1870f5d139e27387ae821f043c3d7410d821a1eba088c1110f5d145e35e85168ccb1af435d45158d7a145231bc6bd0c6d18d635e86348cc71b7440f46318da6207a317c6d7103d18b636a881e8c571b6440f450b8a16207a313c6e3103d1896316881e8a1f143c40f460f8c5e207a1b8c371103d0dbe1b7881e86e70dcc40f437586ea) (ReplayFast.packedGroup 6 0xd6c085881b055619cc08987f5079215ec42081b1036e06fc371896b190a0d34052822882170cf40ba8bd1067a042a1adc31d09661f741798ad502f90c5e259807f06462eb446c8469020a048c68c85350a5a139430788810c610b9e3e68d070fcd0b8e23e847f0986114c1bb42b18c16198a0ccc5070b86196a089c2ab096e10fc0898cde831b131c68387cc8303300c036417d89c208141c44119801e0af44a6841901760d1c0f3862b193a1632066c507131d022644282ec80ff1f0406687a70fce05f403f867310de206a03fc811019a1e9c3f3817d10de206c0448801023215fc1ad807f0fe904660be87e7019a1e9c0c0886f1036138408c41818fce03340c687a7003e318208cc181019a05f4316862b029a142c0cc84e319ce0ac408c407f896210fc03f8ce10c1214e20c0c37306ea01b4222852b018a0e3a03fc0c511ba01fa0a1c5e10c3d03360a1831702fa1f9c0a183651036114433982ef0bde12cc4088be9019a2004173829f0302142c1718ce10a821fd41e484010ca22d6c27f88f285cf19cc32c8655087e10ec1e485d105ce10021b2c365062d050e40887e702fa1f341a18cb8819b14bc2568227039e1d0c33e84fd090e2fa420080cd0e4d044e20e8be9018a14e203fcd13087e050c08c80c500fe14ac2bf8401179218142104089844e1b4c22b84a519c214bc20084fd09be044c29e8089023114be272857f0e8514ae29782b108010e3e370862b09fa13941ba838e8333142c062829f17d206621c7ccfb0c0a1002195c57f0a1614aa18ac67d0e850b9e2ab811a85c701ac171426d8c1e1d620bec17d0f6e09b43ce80130f66007c1738315065505f613687e70b0605f40c6c7cd00261e9a0bec6730fba16dc0d58279116a2914258853702fa06341c0838f0cce33ea2c1c81104da1f9c2c187a70fba206c3e685b7148a12c40d888be8b0716c419e81bb1036004c2cd426d8f82160c259826d0f99160e40887e70b62037419e81bb0b36160c40d459b851e286a2cac4ff09ca1a622c1c7dd031219cc68982c68afb14f407e8227125915be28185c10dae060e5fe813e81af0db4313831901de13840c18cf9040a2294184862305aa1b7c11380d68ad712cc1cf8b450e3d153e2d186628a630c6c68042e38a160b8a293c0cf0da509d633f84e504ea24d2209c34708261c7a27dc3a1073612be1b8894881ff0a9c18c839681331f7425986b7058e041407f812107ca026449d853a87571af43f842c78fba12cc16340b5894227fc37e874b121a055c5bc80b5075612bc2068b0e81e70d1c50780f289b3179c2f289d489470a9c36c4477818a1b7a220c0e10881118e152886088bf0bec05886d286a3197432c83510b811146305801b0a0d06ae13687dd03560fba226c06d03160e72221c4e700be0492220c031165a30aa20cc69113a1101e50f817b031625243de4403831601b21f9c19715c50e261b9830886cb0a3c616434989262b9a183c36d09c218b2167c463077202e43cc42698aa607344da886915b504fe27f871f029a09a2078c68f0d2200843ec40db8646013c3b1844d00f6221c25a813f1022036c2358aeb074629d445381b101e10b363e082cd0f4e004c3e681d113be31aa166c68d093a15741a787c1068e0b342cd83bf03ce197c3058c6b09c20c74311830718ee198a166c7c1004231aa15dc5c707622aaa0cdc7c10d2209bc15d81bd03350aee01b80b3016e02ec11184a318222cc2137c0bb1002115c05887f50ad6332a0cdc1b5122a25520c8c7c10b622f8401880b1017602cc09e8191044504f605d80b105ea07cc5c9874f027906463e085b1036a1bec3aa8065027b200439683c5113e1fd2091c4df11b9007e13782cf05a200340ee8123003e0b3409e8c6b12521fbc1c4805d050a1ad4129412384de0b346358122827b05bc3b44123803e213442587dc803f09bc16782d1001a1dfc1d98bff003e20442d787f4803f09bc16782d1001a2ffc408826f059a037416782d1001a1a14234801f17fe1dfc1d98123157a09dc1d1837b06ca2912091c37b0dd212940c887d8803f09bc167837b01ba0b440068bff0efe0ecc13b868508d20b3433f86790576007c3ec8349129a24a440081250246129449d813d033620ec317436585560b3c12d82510be2249c43a428b87661dfa137c0130f9906ae25886ba83231eac1a487e682af00dc185411b89fe189427281a90b2503ee623812480fb0db418d803f03221ca2020c2b90a060e7a01fc03f030e1fc418d81ab072e055c4a480cb00f900fe55d82d305aa003416687cd0d0a037408d8c0f007e12cc07d8041103509a628385030c5906ae0c380ef0f820c6c50f8503103605ac4a7415782361fc418d8a1f072e0abc28b411b95760b4c16a800d0d0a1fc444e89c1019e303c1e481aa81f703bc3e08cc91022305c0d8873e81db0db4313839e80fb227418d8a0d143e03fc298807d001a0174092407d913a0c6c16a80fb024a01f455d408789c20db404340418f4e1f343fa842d02d60d04020815702ce05a43f380ef0f821fdc37c82890c8e09bc1348441128d01063e687a706821fd4216849d0a4e13ac08d84f50fea1d1426b849d0f9a209421684bd0a4e05ac02087c10fee313c3f3875b01da1be40378035157611441ee411b8f4e200434483f281db18446584041967a)) (q (ReplayFast.packedGroup 6 0x141428685930aae1002040c8110f9a00b410487c1037616c40c380dd02161f64116883d01020d1c38f899b0ee601640f58091024a1c4c62580190fda0632040c18708860d6c1ce8c47080202044a44241868e0dc41b7877311422ee2116c10b0fb206ec2d880dd02570f440954209830e03bc19287a508261f620eeccc51671071e66488108357106c3f441a3868e341438f41a197d2096c12a805900be1c7c2008cc3049605ec03641938a0e0abc2b7418d805a0dc438f894900b21b220c2c0b101761cb4400418382f6100a0c0c5070f821fd415a856e82ff141c281817b03160a940c141798cfe13f4492851282df1c7c0bd839a82cf1bcc0aa415d856a140c2e682410cb61c7c21185230c5505561628aa310e1044e1cc83a103161c7a044c37b01110426084839902fe0e6a084c37108c61c7a081c59d00830c6c1b684e1133a0104065806c81ef128419987fe803f007c17540f182f2020608781208047008c3bf400586820afc24985ab167e2cf40df81b716ae00143c7873301021df401c81fb12d20be405f8aa304fa059c1da882516d102062f985f50abe28ac55c8bd8807310b43be86490c8607ec01c862112d211d4233405b8a8e0af40db81f503460cb417c402d80b61f9c00987cd005a074404089df0fb1020602d80dd02261f9a02dc7e7005a085c03f88110f4e03dc40d80f10fb20c7401088cb0f9a0cf402d859902061fd40b281b10101040e2a382cd069a0e1c1c2826502e2057414b405b804211c418e84e10a0e016c104886b032503c640d8c1905561e9c0788217098e1f3419e810308f220fc45981b1037e06dc16687130fea0c140278b6682070af419e87a701e2170c16f8479036206fc0db81090e2503de3d386390dd205bc3ec8155067e232c3e6810301ed05563ec802109260c742d584c70f9a0cf407b81550fea059425a804f1a1606c45b181a5030905561df815481ef008424987cd067a30ec18e84e101e2082415f896b1172238c0d881b701ee02540498091048e11ec35584eb0c6218bc14083750ff206020b7c18d0f4d055615f833d001e30ec16f82dd130e03da084c4ff0a0e2efc047830503ce2a8411f40f791720cf45ab8818817b0fb4324404d838e0cba012c05d03a6008c012402d8f8203dc01687e700261f3400f80dd18c2138400987cd00fe20442d884a102de029c00f833f14a205546278a7f14760d1c37c86fd15fe1d243c4804d01f202f426d8aca81f300dc50e829a809b16c419f8a3b02aa1c24484878d14a6158c02686ee81ef00b43f380130f9a037400f881118c20bac2d881b118c6204400987cd0b62007c17581b100fe03dc2f88bf109c209e407c87f50212135c1f783a3075a15940a681a0821316c4250816f003e14a42048109086e1d9c3b287490eda02f2084c5b10a521024292828f13ce17cc1108347069613b40f3831101a6200207cc07f094207740d884e105de05bc00f80dd079e00dc56b829b06fe03ac142828703ce12e4058847117f20c4424f810d06e61e1403684d700b20fbc5de825881ef09e4677856709ca0e8c62383ee809b19843358109048d00b63e087e70f4e0134609807f0fb230643ec8691005a09e46258c4709ca31ac032893709fe18942ab81e70d0e162c2c982d114ea2fc402e8a2d181e03dc2ea83c917d226143508511053d01363d3807f10221f34007833d037616c45ae8165093a2f2c4278b59025219bc3cb83a302d22f7c424828716c20b9426b87d7169211ba016c8b504f216dc23684b504ee01340928381005901362db84b504f2013207bc0f701f204942328024834315142a384ff0d0d03b62d1872a81af20442d5881a80ff01fc31381a103560db418c80d701da0ad444c850b0c5609d436f41ab845a06ac03f81a10c4e0a9c42382e7073e1f340ca8294845b06ac03f81a10c4e0fcc38f41ab80fe06843ec831f064a1e9c0d5876b045906ae03f834703420c7c3e682bd064a1e9c34881aa845b189c109c2a705cd06863e0881100fe189c10980870f9a06ec0d086df09fa139420082bf05ba0d040c78442834301fc3138213010e1f341b681a10a1625245ee82e6842706843e088110b6201fc31387d902be084c315860b0e4213fc1ad85a30c5e33e433d84fd073a10041428949058a049c1168a6b1a06114434887c1034213fc1b280bb0832079c0f582e3077a163c25885d486cb1294400422d891e0d92109c691068e0b140d5c94d08be20020afc7d90d221f0431384eb0a16089c4a48801093602ec413822d068e0b9c1ce815f02a6029c64d41a1835601fc31387a70fb20654270836d06360e7c1568949053a00fc065c0cb0342084c1698724845313841b6831b032a08a2173c18f073906ae03f88110f820b9c0d5436586ca048c29e4365844e031440084970fea1004271843886b713fc27286250c590b9e3d382e7062f33243e642e78c4e065419084fa83570bbc0d540d9894a0362114c0ed1292142c0658ab70dbd036611386d301b214f20d5c07f031e06ac31382290652330c25783a084531f7403f818f0c4e12cc16386b70a8604841f2857c82eb0abc4dc416189ca18ca085c31b080d01fe3f3807f0216004c0ba81610f9905d63f3810b01ba044e177801f002631843e6410b8f4e1f9c03f831705ce1f3419e8811042e1f6418e80210a4e) (q (ReplayFast.packedGroup 6 0x208a027c1fb05521a7a00ec7cd00fe206c01680ef0fb20c941538025061a00cc0f38857096a0072002c7cd036e06fc0d887c10f4e03bc3ec82bd064a0a9c007837b0682013c05587f50b5e127441f80a50dde1d3c38d80671036001421680c3078a2bd2033c3250a0e170c5fe867700ce04fa055c5c51969013e3e687c10f4e0c940d880ef0fb20a9c027803310360c94084404f809e12d408040818f9a305c012c8110f9a003c016807f01021e9c012821703762dc405787d909c20db415f8ac505c202ac05f8503103602dc1e7829b02ae27942ea81e707460ef4120858f188e2e8205bc1bb0b62003c51182e1158a1f645b884a10fea02dc5f080cd0442088c07280e101be152c52985650c8212f467540e1885226b429440df8376288c5b48839162e190425e40cd8fea079c06f81e90de603341fe80fd031a200206fca231802152c52985650bea33ac1d487470e0e0fac26088f0816f06ec05880e101be02dc39682231902135c40082610a5210a458a40bf8fb20db427084a106b6038c14d8ad7050a09841ce80bf02f6062c07c806d0cfe03b2071c7d906da0d6c62385b109421fd405b8be10326206c51180e301ee152c52985650bea0e8c67583a908de1d1c253874d10020f0c0ed40f78b621bbc379872f019a07f43848221024e0a1422640e389c2083c2d180ed0cf60f8443340cd988e0a2454f86470c8a108c2f88a2b09762f24200805f084102de05880e11602088c0f38cc705aa0a2c00640ab8f9a1e9c00780af0fb20afc5628b71037616c425088e1114e103405585031036288c05b8b690dde20e414d8ad7085a07c414884bd02b61c2205bc1ed116e18f411040ab8f9a1e9c0dd88a707460db427080ab15ae0a141ce815302f6062c07c806d0cfe1a14236826d188d02ae3e681bb0f4e238400788a7081a151c5b885b102ca02dc06680ab05b20ea45b4874703da1d7c11085811842099431e8142819b0b8407482c100562da205bc7cd0f4e2dc40dd80b7158a0b845b480e1189902de15f87cc815f1f343d3800f16e206ec2d8821709420dec1778953173a0ca401e80af0a06206c087826f049d02be0078113050a25246408127122a110201ec2ef042e1c844e586f10531009604087a700fe128401687c1054e00f43ec84e106da0c6448b80ff02a605ec0c5806d159a05f410280b105aa03ac0068027004900f640887cd00fe02043d384a1015e00b428180d710360af4562803d019a10b407b80a3021e06dc377872f016e25a41878772816f02dc071410f885a03dc05184a1001e0af45628a23021e25a43b98b3303ce09ac1a381190e8a2bf425e89ad191221ea08cc15b01ca02fc37e83db01fa289a087c42d094202dc05d80e101be0c2c25e82c3074a1bda07bc4a1057a2b1441e833301c603a44b48773166609ac1f340e3836e02ec0598b570dde1dec3a782c3078a038c1ed40cd8f8212843fa85c5030a25a43b981e704d6090406680e702da03da066cc47054e028c05f80eb004e090c11f8807072a074c00684430242044420040bf988e054c0b6815b0886049409087090802017408886ef033a003201ec7cd102202043d3807f094202bc15e8ac5005a140c06b881b0f820a9c2a3882b007a0f3c3c885cf1002115c05f81b1036e033405182db02ba2d5c59981551636322457e40cd821e05b44aa80e9156a25a205fc1cf079e0f2c21684a1057a2b14453883d1446028c031896903ea2ed437981550979018e05880df12a100f62a384a110560af456280bf036e03340518b570dde1c040ae8155023203ac031803c82ab05b40aa415d816e037c08c40cd8942043c0b6895501ed02be01687c1054e02043d3807f094220440898319015e13fc066881b01ae05740a9817b03160e3403680ed0b46081c33d862b120a13ac2c88c7882bb1f343d387d9057a2b1466183470e3e1eac3b9806f00b202c439687f5085a057441e81b1036e096c4aa85f10ef9057625080df16de0492066c7c1054e06040cc80cd0b860f3c20a8be902fe112462586bc815f1f34153811306321f6415e87a70942003c2a38599158a068c661815302f6062c036825d153202bc40d8119167e229c41e8a23017e016c051828d1769046615e8ac5094206dc08780a305b630cc3798b1b0ef210cc25e8529145631fc26e410f81ce02cc4aa86f30ff610cc25e8a2a817f0af4562800f167e2384453883d00b617d40518b68815f1f3415385470b321e9c08983190fb20af456281a31986062c0bd806d02a612842ce862b015e1fd41e58119100214340d08be9046d02be1bd856902ba17c45f484d70ac211645884081805a1f34408818704121f042d880810fb20db44a74081805a1f3410487c110220204281881b037616c40c3844301ba01fc41e86f109fe02fc2ea87f5002207ac1a380af12d2079c1208c4708020494090810f09fa08b2120c4ff0aae18942c540af85ea024409a8221015e122438b41eb93362e443b940bf84121f0400781bb0a06206c37884ff0b6220f40c3844306f612d44d3824103ce07ac0f7818d1002124c05f80fd188e100443381250242043c116c059099e05ce2a7806c81fb13fc27285570c4a164c33183bd18e902fe0dd8a2301ba02c404880bf01fa1c4c0138019005216b458b81730e1217d432084bd0edd063627f8a65078e) (ReplayFast.packedGroup 6 0xa43e082bf158a1ac434582ef09ae00942a385990d8e12fc03584dd0ee21dd430c87310b021b0c55786cf00061152035c40f18fd00ae40880290b6212840158a6b18ca1a6a033c00100562a1a02dc3551589009600280290632101c28b86d50fe20e4435e401d8052001427789b10a4a0d1c0a980fe8017001c014800510221a2c25087d900161f3415e8ac5003a16c40dd8b71014a2f8409e8cbe803b001c40887d900161f340028029057a2b14553868b0f8200742cc81331022151c014800506be235405b805b136202f200ec00710221f6400587cd000a00a415e8ac5154e200422b84a10d161a94358835f15060bdc46a887f015626c415480b1016613ac3fa8a43091a16bc2a5819f077a158c22a8d1b0bb21d6a005c579003a002c40885b1000a00a425088d50166066c03381bd17d9002e40885b1000a00a455388010942135c4b283ef0fea0e8c01b8bb707ba066c28f80ea800f1e9c0128029000a042c0c3831b01de145c52382af072e0da43f8836b00b2049408f8c4b022e001c00581e4804b1e9c04780050d2600a40c3802500d61f6455380d7057a1f0440083250f4a12a41a389aa81af061c3d9878b0f8e12a422b88d90209009604788110fb2051401287cc811f023c3d38029000a042c0c3831b01de291c28b82af072e0da43f8836b00b2049408f8c4b121e045c5068b8304a1026625186390a2d023e3d38099005200140c387d9100212a422b808f066d026601483d7000900c6397870900620a4453140918c1633ea040c0ef0f8100a607b80d7102216c40028081096603ec07181950fba026418d86970d6e0e8c07286f501ba03cc40d87d903760afc358899f06be20f44fa841711aa07ac3628801162e2884048802909f217d465940fb86422ddc1ae82ec81c7020407180f3828a1f32074ccc7021a1f8a073c2910861020e17e808305920d9a040c08101ae1f3452380e90fb2206c07982af0dca039c21f841d06a103ce04087cd000a291c07c40e981021f3452387a701d2035c0028a470fb208940c288d4817f01643f84081810203cc40d8295017d03ce04087a71022035c0dd80e90fea2b5c14280f301521f740c7812500b2206c3f886e505cd03ce40881bb05c220442d881bb0cda2b5c14d8293179609843cb873c81031e9c40880d7037616c40028b71144603cc25880fb05de038c3ee818f0d620afc39d8ac508de04841d181070aca229c2a58c010e6e1bcc5a98081067503ee07d80f39022035c0dd80050f4e03a407187dd031e049409083bb04ee01645c688010fea1dfc3f885970a7e0a6a074c0f90009038e0e380d78f82035c071800501d2065419289bc81c703dc0718005054e035c3d385790f9a03ec5ee831901e6063c1cb40fb800a12c43ec835f133e1ac420b87aa81af035c07bc00501d30d3c3f340d781c603a431c880f01ca12cc06b87cd068203da074c005069e1f9c07485790f9903a600287a717ba1f7407480f9819a1f6207bc133000903b64f682de81d3063c1d580fe81cf12c41f480bf0dca0abc689880b19f2065c0e5824904a60954302806081cb062416340e3903600141a787e70f8218a42bc80050f4e30343ec80e301ca039c660880081cf170c25280e90ab6039c5f4860081d31b94271843b19b5039e2ad840081cb20443e687a70fb2001434587f502960af42a380e5100202ec1df834d129a1afc23f40e597ba0eea071cc0d0fb215e43e686e5055e001421f80bf096217341178715083a2fa430285fd0822150c29c8637032e140413f827b10020f3462981dd07e2018411a825281c31ac400240df8fce03bc3ec40d7863e03bc0eb88130d0a236a066c35f087a1eaa061c9d509b2336413f8634817f1b940c787dd1a2502f6059870e816f1ac418140af895221e2055c3c706be21fc46a88770d99029634582bd0fe62e74150408f8d3a01fc5324089800a20442a4854b15261d84379882f0dcd02061b186f880ff312c267812080d70dec3d0888f16aa0222027c15b02da147c05e40418e1a1c2a01cc113055a05bc4a4402d8a060abc0894025837616c409540198082040c035830702f218aa002c02d00fe2044002802500722f1c25083130fb200640b180a7007a0284033403d894216c410b89ff0336039a00cc3130fb200f42818393072a206c22188b5009e023c16882eb03621a4425085b1042e245454c806500ce00ac01489f90336079c0748019002215943fa8a050cd60634416880080cf1a4425085b1042e06440cd8c9a809f2fc4006805d04b6094c2f480fa807b1f6434884a10b62085c162803d1036013c0de802b14d600a4142819b05f6264c075404f916a01941628691094216c410b819113c6066c1a38c9b06b6023c623800d07de0e8c1d981570fe900f63ec8691094216c410b837b009e07cc01e82ff13f206d40c88166809f1f6445a8451055e18e43488a99122a12842d8821706f613fc0c987f5006e013c16882eb03622b5c217873907ba0e9c0c8404f97e20034537805d0c5a09cc1284039805a00140a287a6804b0014016801d8af21f02002c811004a0c5c01287cd17ba00b43e082a7004a20443e6800f00fe1e9c07787d9057a02040d881bf036e0014281881b01ae007405587f5093a10b41a08b3d16ae1bbc3c7871b0e5e013c17c80c3068e00e451587a502a6)))) (q (q (ReplayFast.packedGroup 6 0x2fc0c2812701aa06c402083a30fb21e9c3fa87c1029616e401b8131000d07c635381550b1e162410785eb0c69000e592800283df0b3c00141eb8576000a002c0050d4502d600280b483d309a400141e5917a000a0e0c1c10005078e329800283c3177c0014043800a010a03ac0750005077e1f1800283bb107c001407b80f6000a0edc481000507662d4800283af31a400141d590b6000a0e9c37d0005073610580028397078400141c783aa000a0e1cbe5000501c60388002837f2b6c00141bd83be000a0ddc0051009069e0d38002836f117400141b5936a000a0d0c2f1000501460288002833f00140e1419b856e000a0ccc1cd0005065e3fe8002823b04740014193979e000a0c8cb070005063612f80028313234c00141858e7e000a0c0c1e3000505fe5e6800282fb122c0014179915a000a0b7c461000505b6538800282cf23ac0014165995e000a0aeccd1000505662df800282ab15440014149800a28520a3c5bd0005050e47b8002827f2c4c001413d875e000a099c5bb000504ae31f8002824f2c74001411f980a000a08cc22b0005045e4d9800282272ac4001410f9012000a086c5fb000504265798002820f0d6400141058f9e000a081cc7100050406624800281ff272400140fd8eba000a07dc8f5000503de45d800281e7001444440ed8bfe000a074c575000503962e3800281c7181c00140e1876e000a06fc56d0005035e1dc800281ab15c400140d18ae6000a067c5770005031e2aa80028187154c00140bf8c06000a05ec5c9000502de1d880028167172c00140ab908a000a053c1490a29028600186a70aa216ec45e83af0c060f244da86cb017223cc063888d09a2100204bc62709fa11da02ec2a3031e04840928b8d00ba01643f88b01001a0b540744069800608cc18c8356809b000c2a8804d0f9a1e9c04b80a10f821fd407980a700d21f9c40d828f0b7226242f8800303be26d41a240a790a2000a050c9810005025e00181df0aa216fc47a8323175227cc174408f800613fc2a885bb0c06141c39f88bd04e2162a044c0030aa215dc6868c710236161c2ca4083832a12cc3ee812110c624ec225853a80f3115c254833700b7000c2a888d30b7a0ebc061404d8f9a016c026406b80062ffc53a405b80061f3442881df0af2206c47b87c10fea019c02d806980061d0445a8931001a07042f18bff0c0e1822033c0030e8222d4498800d0382311c5ff405b82ae17e4274404d81ba016c00185510b7e23d40ec804c80b7000c0ef8a448083000c32986e50b76180c15780d10ca900f631380388063000c3ee8238804b0f144f0875102da1dec161402383de0a245f3401d800615442dd88bd09fe141c281813f029a162c2c4863100d20ae436b8211079214343e940058aba000e001834f0009000e00e881100060094177802318261f1466480df0f6d008e00e8025004603bc408800319921f02014c0ef063612a44f780cf07f6283448d4025804a20440018cc9004a00a400e402b868203b460b40298fb2001440880030052166401587c080531f040028029154e200400280031022051c3fa85af00570d04099402581ee03cc00ec01d052a000a00ec7e7003a008e52387cc803b00a4002868b1022000c3d387e70fb21f340b184a10af21f0409885b1014e00f405081911662066c041400b9466001e21783dc800703dc005800700520014408868b0942291c3e680030b6206ec0118bed003a087450c88a7081a00941fb86af09de17dc3b68078804b204450c854716e200a400280e1146a1d5c30c8581155e07c40f68abf0df2016c379401d8052204400185b1000e002c52387cd094200140dd802317da1a2c177802b004a0fdc35784ef0dce0fac5fd85210dfa00743ca866b0c3a18ec2b1402b902216c401484a1000a1024290834909d6200453287f5006e0e941ee40258052204400185b1000e002c52387cd094200140dd802317da2dc434580e1146a00942a485630bb21b0c55786c706c20102012c76f005220442d884a1000a2fb43458a3500f221ec27584f3153e20043618a6504c62b5c3fa40239022002c52387cd000606ec2d880050052001c34582ef06f626b401283f70d5e13bc4d884bf004628945fd8547143217dc01586710f2e1e1a012c811000a00a40dd85b1135a2dc425084dd0ee21dd42a486ad0e3a158c2ec8cdd155e13dc28d806708a9008e40880050052001c0058a470f9a000c0dd85b1135a1a2c17786af09de12fc5fd801d90222dc4014800514660afc16586c7158a1bbc01880888007001401480070016128434588110f820a9c18c84070a2e1ac40358b2310021aa404780250006175c30c8c470d8608c41a3892b0612245c011800c80072044003800b0f8200942a38029000a0c642038517011e1ac425082a700d62c8c40086a90d16007431c8003012e23842b081b1080a0e9429087f509d6133406a8b96812f0a9c0038029094220442f88793081a14a44538153036203fc05f825a804b00a40028319080e145c0128159188d023e2cc85af12fe1fd2001c00b000a1a2c014800709421f0452387cd00d6007440882bf158a0c6420385170c721ac415382ef0dda0fe43ad876f0f061ccc3a880790bee1d8400180a314260b842a3859907821b1c2b08201012e30d2035c0071022002c52387cd000a) (q (ReplayFast.packedGroup 6 0x1f60cc8116808f001c0eb804700ee1e9c410807b148e001c3e088010fb21c8400380bb03e600940b181eb0282206c17e84f501d61854596407b80ee015618f81d11286015203bc7a70ed60092032c79f00ca1e7202ac1d102f1007600382170fb21c84305801d10360894313815f150a18aa01ec62706da0b9c14e89490a161b7c0b0862a8063001c3e087d90652089401e4025804a00c200ec0e50039009602a802480eb01943ec4069872e0a74065894880bb039405b84b5020a059c0cb4055830e02dc25a81c30326110c35c845b009b06fc03b4025804a00fe0038579148e00a63ec80650f8100960148007016e0f3c01280c7033204ac0ae84591896206c08e8843007d009600380b703ae00d44008c47018607040768c2302ca009440d884309c21394343403f89c213f40c6403b800e11cc4684029800e00a43d387cd0fb21f0415e81f30832075c40040398186100201ac46d0d02116461181b5038201a2015c0070f8601943d940298166071c02881130802312c0b7402585aa06fc06740238dca05d200ec6e5087e0abc05f865c801f04242348bd500aa1562005c2bf00561ed2003c023001e007400380250052002c02689010fce206c3ea87c08017002c25986b70932035c05c80388053003c00e800b009a008c00389010fce009417780dd10361f040b5828f12d60e2c0b88a3b0182238c5a787030e622fcc00b879514c6024c04a803b0672188442a402589fe0554283813303ca02fc0c28a8b0b1205340da81e9004a0032011c00f000e01f4005400f809a001c00581550fb2003c25980750052341c3f38627032a00fc08f81b50112039c0cc80df029d003e02687d9000e002c0aa805d103605ac68387e7004600a43fa849d085a003c1a08187088600d4200862509ca03b40e0811b049a308c1de83c9015e0f5201ac00b030e13fc27e8c4b01e201fc09280590e3e05ca007c05d103605ac3ec8d070fce008c01487f5085a12743e0800f057a13fc00580dd02aa20fc16e8705006a061c454807b0886086c20083db01da0ef408d4035801e20fc008849d0e0a0af416e89150fee2cf454486fb0e5e1d2c01a830b02920fd420581aa806b003c48a80350f5219d203dc459001603740aa88a91896079c10c846d0746241a03ac00b096605540ac81c719ca029202ec127027a023a01fc0c509be14f2014c00b096a051c0a180e708b2064a011c4ff00160554192815901f6071c15380a5048a08f422c84fd0092081c10186870e3e01b44ce800d013a026c2878150803b002c03d8074800f001c3f383350099004e6118192800f001c026800b01de1f0401f806f0d1600a4050881b0e76004c08585170105004e15f83410fee02b2005c7a7009a004c3f3804d001600741b68023012e189c1ad805d00d3038c200405d820604ac0aa81b5080200342718b9e80470074034800b0f82017407180ed0116008c3fa84011242055c6258532811703b407186a702aa050c0cc81cb1846100400684fd10c9017603487c10d4e05540c481b500461fd40ab83a3019e24840cc800d18460b54236868709ca311a01cc459184603f4106819903fe1002005c00b0f4d009635381550312035401c83c880170134005801d00261f9c5ee87dd00b9002e3d3804d00261f9c00e8069009a004c012800f0f821fd4490800b01da0404623853302ad002e3fa801d00d21f0446686a702aa06d4005881b02ae27941d183bd019e06c40cc829b001a079c16a84f10b26308c34385eb188d016e16a845700b6034c5dd80a7013d002e0aa85b9006e18e4099818501aa06c41d1800a80f3035c278405b822a003201cc115020500963d384a10286051c0c4800f003a1a9c0aa805b027a038c07681990396308c4008401001a13cc16a868703e213241ef401d80f2013400e87a700261f9c31382d70fb200940d881c7107a0ca40548038804b1e9c00987e705ae2f7406c401d8f4e013403c80b5019a00743fa402389fe055440d85030a0e04cc0d0814d011618c42c4811f0a1a0f2200ec04d00261f9c3ec82bd09fe007440d816b085a03a43e08b9d13ca00dc53d8023004a02ec20c86b3166604ba00ec5030a0e05fc00e40cd8f4e050c0d887d9107a02a406640bd817a206a06cc627028613fc0aa87dd0072036419483c902b203ec088858f04060032074c1b703be0642073c1c702aa047c06a810309ca18940d48240819b072c0cc8c23016e062423680e301da312c20040b59042075c4664077819e03b42004007809a001c3ec80770fcd01e600387a7009a010600987e6800f001c3ec804d05ae01e40208083001e0af40154079954e01e4400408389661f7409f8082814b03a408981028083049c0204007809a001c3ec881b0f4e05ac05a81b1038e20f43e080a313ee029205ac7d9009a1e9c40d80cd17ba02d2066c1430fea206c026816b0f4e05540ce81210f82185c5ce80cd0be2039c052895501462432066c7f50f4e033c1d18157019902d63d3814302961fd4026816b0fb20dec0bd87c10c2e1fcc5ce80f9154e04c44f280b510020ef44f084570d4a018c5f0417b828605540ac80fb02220032090c00902b20a9c08981591116201c59b8634822306440ac811302060a9c0aa80fb18960444090817b0316014c0368207047d001e026837b05ae055431c8133027a) (ReplayFast.packedGroup 6 0xbe4037817717110076001802c803300f4003400b80260db40e94005800e0f2c39a87a280070004001800b000e001430982170d1a004c1e587f50e420c6c358804b0d82200427589be800b1f3440d8007055e1b940ca868d00321f6429886b10009006609d80068017000c0008009000e004c3d3814b0b4e1a343e687f500322f740054019800e00dc30983bf19a600945848c3f194226da005c891100100260008013042e206c37282af0022063c173802306d61fc42228059011a041c02b4005817e1b941a3836b0fe21b0c2228090800700040028007000600743e6400390361f0400382af017e1b9405e8119000603bc19281c701ea0764222823d00c222aa002c7c1000e004c00284710f460024346859f0c261e9c3fa83bf170e20a42c280b101760d1c0f38c310fb100260008013000a11c43d18009003100163e680050016001c00ec0810099002e400800b00230a543e6400b80022242002c0070002206c37287cd017e0abc00e819500161eec05e81c701de0c9432a8005073d002e0038011032a037440d86e50d1a004c1e584ad004e1bfc0054027800e0abc05f8013079602f40d381c701de0c9432a80f501920e7c11e84ab001a115c2f581ac8023206c00180110f750076003881b055e00043728013079600740a587a30f3a02f40d381c703b21c8c0ee8501080100260048006803b001c00c80010013206c01d85a50f82001c15780bf0dca02f40878119038e19540ec83a3084611141ee802701ee08fc18c885704fe085412b800900c1006640d800100061f02008c7dd18bd00160ee84aa80071b9408c8445017a128c10987f10039000600380190006001400983cb005200043e680110076001c2cf849d085a1f0460b8341128e2cf400b81b312f22dac3a38801077e124458281bb043e2982008c4e106da001c0c3831b00d10006014801300f6001c00988cd000600a431c85d3003200143e680070076004c27082ef07961e9c00382bf085a1f040ab89e5128a0e8c1df80011002115c0158011121a0b8405881b1091a044c02881c880570b7423681b10226311a008c007006e028c16d806305362f8407581ed084d00060008011052624344ff815b17e900a60038003002600cc0018013003203bc4668005007610b418c80ef06da004c0e382a7072e054c0c581830a52069426b807900a500660018005005600a40098083003100ae3e68003000a004c466802b009201940034049800e167c01587d90e421f0430a81f317d62e743f986da8057004c041803b0f4e001c21682a7038e085c2cf863900260dec024871f00de062c02c825b0be2038c32487ad0056111c41a808d02b604dc42f4049800e10b415381c70b3e18e43ec87911002073c02485f1023e190c27e850d0561012600381cf04b6095402c805f0bda01240a686628093143428884c5080100ae003842d0b3e2bf402785208033001c15381c7064a061c3d2871f0092016411d885704a5000e00280030056206c003836d063603bc28180188057206c003800500061f3401580dd002601543df87f50fb21f0424e82bd03e60d0442987f700e6099c5514055800e140c0098325017a0ad402a80850b3a2672015c02b1036001c3ec854d030e140c02a82af073a0d1c42987c080ab001c2818013064a02f415a839f010a15fc255402b8f96140c251802a8007206c009805b000a000c3e687f50a06015405f8013063202f40e3811901560144224405b800a000c00988cd10360db428180bf055e0e740a981830b3a1964242862a8007004c002803b00b61f3440d8503055e015405f80bd038e0464028865501a211242ce800310b1016e002802d903600b419480bd003900ee00987f4804b001c5a0866b06610016012805b00fe00143e68025000e1a4c30986e70026168446686390ba61fd43d3881d0f8200ec01b89210be20a0c0448087033e175c6234005804a001402dc00700260c6c1e58b6b0fea1f7c4004005903601fc3e6801300ee001c012807f00261efc46687c100b601b43d3800709ae1a4c00987f51002311c01b83bf03ee2dec24a83490bae25ec30d815b084a0012036c01309720abc03c880b01fa03fc35c840080b7001c00980bf07961aa4036808709ce312c01c81b500b60032036c6a908ae02fc157806c810f004c043406d818e0b4c0cc81e101fe073412d86650306016426984cb0fe201b45eb81508113031c0cc80d0810f001c3548457079601e4278800d01c202e402d80d3177600e4267809e80ff01fc0098025063218e428b8407010700cc003407f802600940778319103602f415a81f9000e071c08780f7017e077406b80530c6e270a012c025005300a4003407b8f9a01de3fa80558f4e24843e0402580aa01dc01280bd064a206c15a807a80ab009404c802500aa1f3203dc007017e071c12a88570479015640d82b5017a061c19287d90f920d1c4cd81e7038e08f2012c7cd00aa009203bc007002600ca02ac007009b267c3ec40258f9a0a5405e881b003b001c15a8013017e043c0e3825b01ae095402c885700a608fa009c01d004a070c0be84b703aa047c0da8012803b00943d38077009a189c03d87c1010e0072026c00700ee00940f180551036184c5238720808f030c0264025808e051402387cd038602dc0128c1703622b440678459023d))) (q (ReplayFast.packedGroup 5 0xc7424b83bf040a012c1ff84e509c207bc235401b800e000c0b687f5000a17bc259886302120a8c237846915aa003428483a30206113c0e28497077e0f5465481af084613ac26a40178006001c00d816d07960024009859f0d1a00141c187cd067a11e441f80170fea327c459873506a6200424b83bf1146261c377871317a21c22009c7c10006001440d85ef017a004a00ac025021211a446085d30336308a005c32b0015003e00180050966218c151800e8027000c00284b303b6071c0ee8102800b001c0018001002600143f38169003a1f0400a80db03a20c8c3fa82e90e8a135c035401d8006001c0028019982601d200ac0230f81004e0338005800a004c00c80090da21f32002c00700260064004828f0b4e005400288170fe9005600180b7096a009456886b9188e139c22d80468027000c003800910360064346805d020200140b487cd067a0e2c1c38287003e000c003833d02d20f2c3fa82e5159e04e409a87d916d62cd44004005800e000c00d83cb0032169c34687cd0fea0cf424e870500261f645b58801002a00741d18c39000a04a462381b10186033a00ec00700360efc1ea83d90a3a00bc215821b02510056003801b077e1a3419e85a7093a1c14590838b070e0a1c00a8425003a2d844e988e3130e06e4389401d92f6146426e847f0eee04d4386401580360f541ed8015043e04a200cc003000e007400c87c102da00ca00ec0070006000440d805d079604043e687c10fea02f40d3810f038e127406880e10072007440084a90089009600184b5027d006600c800900861f3200cc0031036017400c87f50f8202f40e3810d188e007462f88008047001c001881b191e060419189f30f35007e24e87f48033123c40d80bf0032001c001881b00ba0f2c05f848f0926127407987eb0f7202240d380c90019007600383bf0b4a02fc05e82ab021e071c1d180d107aa15142118ac30699006e06e80028033035c44981b480071e9c00181bd003e0022009c753000d002e2bf84e50dc1002600087e68007000c3d3400580fa00d2001c00100821f32000c03f0002000c00280090c4e08a2004c0070002000c00983cb00161f6439a86270026001c3fa87210f82200430581f30011002e000800300160012008c00703e6006c30580091002089c0e784ad062a120a005c325032a189c153856a8013001c2d2868d077e125c18082b305f232141a3866b06f218aa002c00300021e9c00287cd001218e45ee80188013001400180010012206c00587c0800b004400380010d1a000c00980050f4e1f343fa87d9057e2a64011801d0c4e084c0184023800e0dec1a3871f0346) (q (ReplayFast.packedGroup 3 0x1c40de80150ba6044c091400b898e000a004c003000e004c00c8001800e005c2d380090d1a0014000828f00161f741a18bd107160e1409687cd0fee1d9c37c8615128a328438883d30869002e00b80010c72085c00a40018006001c00b80050bde002440d81e3079600043ee84e30f9a1fd453984010ce6004400587d88003000c002881b03c6005c10b85ef0966218c084886708de2b54460800d0206000400185fd000a12cc0e6819b049a3464325864d0a8500060008327001d005e00b87c0802b000c00380050bde12cc00a40178006001c009859f0d1a00142f784b302da005c3fa801b09c610043ec802105e6) (ReplayFast.packedGroup 0 0x380030002002c0048639000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471599 : (runProg 6 (evenMask 217) (s2471599,get4 s2471599 0) p2471599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h22 h28 h29 h33 h58 h60 h62 h64 h74 h93 h94 h106 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u86 := (R (R (R Z4015 u22 22) u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4145 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2791⟩,⟨(R u71 Z365 71),(R u71 Z1175 71),Z2201,(R u121 Z2942 121)⟩,⟨(R Z596 u74 74),Z1379,Z2409,Z3352⟩,⟨Z791,Z1614,(R Z2616 u179 179),Z3757⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z992 u28 28) u148 148),Z1957,(R Z2832 u39 39)⟩,⟨Z441,Z1213,(R u60 Z2242 60),(R u121 Z3037 121)⟩,⟨(R (R Z701 u74 74) u94 94),Z1432,(R (R Z2456 u64 64) u176 176),Z3430⟩,⟨(R u1 Z817 1),(R Z1658 u94 94),Z2653,Z3945⟩⟩,⟨⟨Z179,Z1020,Z2055,Z2875⟩,⟨(R Z514 u3 3),(R u57 Z1244 57),(R u37 Z2284 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z739 71),(R u29 Z1506 29),Z2486,Z3551⟩,⟨(R Z887 u22 22),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2679,(R (R Z3997 u62 62) u126 126)⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1135 7),(R u106 Z2145 106),(R u57 Z2920 57)⟩,⟨Z548,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2362 106),Z3299⟩,⟨Z770,(R u29 Z1568 29),(R (R Z2562 u58 58) u178 178),Z3670⟩,⟨(R u86 Z909 86),Z1852,(R u37 Z2716 37),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4151 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,(R u37 Z1908 37),(R Z2800 u126 126)⟩,⟨(R u71 Z369 71),Z1189,Z2220,Z2999⟩,⟨(R u29 Z605 29),Z1389,Z2415,Z3384⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2641,Z3817⟩⟩,⟨⟨Z153,Z999,Z2025,Z2839⟩,⟨Z452,(R u86 Z1220 86),(R u106 Z2253 106),(R u121 Z3041 121)⟩,⟨(R u7 Z707 7),(R Z1444 u124 124),(R (R Z2461 u64 64) u176 176),Z3489⟩,⟨(R u65 Z849 65),(R (R Z1734 u33 33) u42 42),Z2657,Z3965⟩⟩,⟨⟨Z184,(R u86 Z1050 86),(R Z2059 u103 103),(R (R Z2885 u64 64) u184 184)⟩,⟨Z523,(R u57 Z1251 57),(R u101 Z2310 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z746 71),(R u29 Z1554 29),(R u57 Z2493 57),Z3635⟩,⟨Z894,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2686,Z4027⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1145 7),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u57 Z2925 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1338 u74 74) u122 122),(R Z2379 u126 126),(R (R Z3316 u124 124) u126 126)⟩,⟨Z774,Z1584,Z2573,Z3696⟩,⟨Z918,Z1865,(R u101 Z2736 101),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4156 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z964 u67 67),(R u101 Z1932 101),Z2810⟩,⟨(R u1 Z389 1),Z1201,Z2228,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z632,Z1393,Z2427,Z3390⟩,⟨Z801,Z1642,Z2645,Z3823⟩⟩,⟨⟨Z158,Z1008,Z2030,Z2850⟩,⟨Z493,(R u86 Z1224 86),(R u106 Z2260 106),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u7 Z716 7),(R (R u29 Z1468 29) u157 157),Z2473,Z3501⟩,⟨Z864,(R u106 Z1752 106),(R u60 Z2662 60),Z3979⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1075 u69 69) u93 93),(R u57 Z2076 57),Z2904⟩,⟨Z531,(R u121 Z1271 121),(R u101 Z2320 101),Z3253⟩,⟨Z754,Z1558,(R u121 Z2516 121),Z3645⟩,⟨(R u86 Z901 86),Z1822,(R Z2697 u124 124),Z4035⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1161 71),Z2170,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z578,Z1353,Z2386,Z3321⟩,⟨Z778,Z1589,(R Z2588 u122 122),Z3742⟩,⟨Z924,Z1869,Z2753,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4161,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R u101 Z1937 101),Z2817⟩,⟨(R u65 Z424 65),(R Z1206 u22 22),Z2232,(R u57 Z3013 57)⟩,⟨Z652,Z1425,Z2437,Z3422⟩,⟨Z805,(R Z1654 u94 94),(R u60 Z2649 60),Z3866⟩⟩,⟨⟨(R Z162 u3 3),Z1012,Z2048,Z2859⟩,⟨Z500,Z1228,(R Z2274 u124 124),(R u121 Z3143 121)⟩,⟨(R u7 Z725 7),(R (R u29 Z1472 29) u157 157),Z2482,Z3545⟩,⟨Z878,(R u106 Z1758 106),(R u60 Z2667 60),Z3987⟩⟩,⟨⟨(R u86 Z287 86),(R (R u86 Z1126 86) u94 94),(R u121 (R u106 Z2096 106) 121),Z2909⟩,⟨(R Z544 u67 67),Z1294,Z2333,Z3261⟩,⟨Z764,Z1563,(R u121 Z2529 121),Z3663⟩,⟨Z905,(R Z1842 u164 164),(R u37 Z2703 37),(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1169 71),(R Z2191 u171 171),(R u121 Z2938 121)⟩,⟨Z592,(R (R Z1363 u28 28) u155 155),Z2394,Z3325⟩,⟨Z785,(R Z1603 u93 93),(R Z2593 u122 122),Z3749⟩,⟨(R Z938 u3 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2778 u22 22) u62 62),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4146,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,Z1905,(R u86 Z2792 86)⟩,⟨(R u71 Z366 71),Z1177,Z2217,(R u121 Z2943 121)⟩,⟨Z597,Z1384,Z2411,Z3353⟩,⟨Z794,Z1620,(R Z2618 u179 179),Z3810⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z994 u28 28) u148 148),Z2011,Z2833⟩,⟨Z443,Z1215,(R u60 Z2243 60),(R u121 Z3038 121)⟩,⟨(R (R Z703 u74 74) u94 94),Z1434,(R Z2457 u176 176),Z3445⟩,⟨(R Z833 u145 145),Z1712,Z2654,Z3948⟩⟩,⟨⟨Z181,Z1021,Z2056,(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z515 u3 3),(R u57 Z1245 57),(R u37 Z2287 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z740 71),Z1512,Z2487,Z3602⟩,⟨(R Z889 u22 22),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2680,Z4017⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1137 7),(R u106 Z2148 106),(R u57 Z2922 57)⟩,⟨Z551,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3300⟩,⟨Z771,(R u29 Z1569 29),(R (R Z2563 u58 58) u178 178),Z3689⟩,⟨Z910,Z1855,(R u37 Z2719 37),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R u37 Z1910 37),Z2806⟩,⟨(R u71 Z370 71),Z1191,Z2221,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z621 u5 5),Z1390,Z2418,Z3385⟩,⟨Z798,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3818⟩⟩,⟨⟨Z155,Z1000,Z2026,Z2841⟩,⟨Z454,(R u86 Z1221 86),Z2254,Z3105⟩,⟨(R u7 Z710 7),(R Z1445 u124 124),Z2463,Z3491⟩,⟨(R u65 Z851 65),(R (R Z1737 u33 33) u42 42),(R u60 Z2658 60),Z3972⟩⟩,⟨⟨Z185,(R u86 Z1053 86),(R Z2060 u103 103),Z2890⟩,⟨Z525,(R u57 (R u29 Z1253 29) 57),(R u101 Z2313 101),Z3240⟩,⟨(R u71 Z748 71),(R u29 Z1555 29),(R u57 Z2497 57),Z3641⟩,⟨(R u86 Z895 86),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2689,Z4030⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1146 7),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u57 Z2926 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2382,Z3317⟩,⟨Z775,Z1585,Z2579,Z3701⟩,⟨Z919,Z1866,(R u101 Z2740 101),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z966 u67 67),(R u101 Z1933 101),Z2811⟩,⟨(R u1 Z392 1),Z1202,(R u60 Z2229 60),(R u57 Z3010 57)⟩,⟨Z638,Z1421,(R Z2430 u103 103),Z3412⟩,⟨Z802,Z1650,Z2646,Z3824⟩⟩,⟨⟨Z159,Z1009,Z2031,(R Z2855 u103 103)⟩,⟨Z496,Z1225,(R u106 Z2262 106),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u7 Z720 7),(R (R u29 Z1469 29) u157 157),Z2475,Z3505⟩,⟨Z866,(R u106 Z1753 106),(R u60 Z2664 60),Z3981⟩⟩,⟨⟨(R Z189 u67 67),(R (R u86 Z1123 86) u94 94),(R u57 Z2080 57),Z2906⟩,⟨Z535,(R u121 Z1276 121),(R u101 Z2322 101),Z3258⟩,⟨Z758,Z1559,(R u121 Z2519 121),Z3647⟩,⟨(R u86 Z902 86),Z1825,(R Z2698 u124 124),Z4038⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1163 71),Z2183,(R u121 Z2935 121)⟩,⟨Z579,Z1355,Z2388,Z3322⟩,⟨Z779,Z1597,(R Z2589 u122 122),Z3743⟩,⟨Z926,Z1870,Z2754,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4163 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z973,(R u101 Z1938 101),Z2824⟩,⟨(R u65 Z427 65),(R u86 Z1209 86),(R u60 Z2233 60),(R u57 Z3014 57)⟩,⟨Z653,Z1426,Z2439,Z3424⟩,⟨Z809,(R Z1655 u94 94),Z2650,Z3868⟩⟩,⟨⟨(R Z163 u3 3),Z1017,Z2051,Z2862⟩,⟨Z503,Z1235,Z2276,(R (R Z3155 u93 93) u126 126)⟩,⟨(R Z728 u143 143),(R (R u29 Z1473 29) u157 157),Z2483,Z3546⟩,⟨Z879,(R Z1761 u97 97),Z2674,Z3991⟩⟩,⟨⟨(R u86 Z289 86),(R (R u86 Z1128 86) u94 94),(R u121 (R u106 Z2100 106) 121),Z2910⟩,⟨(R Z545 u67 67),Z1305,Z2344,Z3262⟩,⟨Z765,(R u29 Z1564 29),(R u121 Z2532 121),Z3665⟩,⟨Z906,(R Z1843 u164 164),(R u37 Z2706 37),Z4067⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1171 71),(R Z2193 u171 171),(R u121 Z2939 121)⟩,⟨(R Z593 u74 74),(R (R Z1364 u28 28) u155 155),Z2401,Z3327⟩,⟨Z787,Z1606,Z2594,Z3753⟩,⟨(R Z940 u3 3),(R u101 Z1891 101),Z2780,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4148,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z948,(R u37 Z1906 37),(R u86 Z2795 86)⟩,⟨(R u71 Z367 71),Z1182,Z2218,(R u121 Z2944 121)⟩,⟨(R Z598 u74 74),Z1386,Z2412,Z3359⟩,⟨Z795,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2619 u179 179),Z3811⟩⟩,⟨⟨(R Z87 u74 74),(R (R Z995 u28 28) u148 148),Z2022,Z2834⟩,⟨Z446,Z1217,(R u106 Z2250 106),(R u121 Z3039 121)⟩,⟨(R (R Z704 u74 74) u94 94),Z1437,(R (R Z2458 u64 64) u176 176),Z3469⟩,⟨(R u65 Z840 65),Z1724,(R u60 Z2655 60),Z3952⟩⟩,⟨⟨Z182,Z1022,Z2057,(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z519 u3 3),(R u57 (R u29 Z1248 29) 57),(R Z2299 u173 173),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z742 71),(R (R Z1526 u22 22) u62 62),Z2488,Z3613⟩,⟨(R u86 Z891 86),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2683,Z4019⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1139 7),(R u106 Z2154 106),(R u57 Z2923 57)⟩,⟨Z557,(R (R Z1336 u94 94) u122 122),(R u106 Z2368 106),Z3310⟩,⟨Z772,Z1571,(R (R Z2565 u58 58) u178 178),Z3690⟩,⟨Z914,Z1857,(R u101 Z2729 101),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4153,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z958,(R u37 Z1911 37),Z2807⟩,⟨Z386,Z1199,Z2222,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z626,Z1391,Z2420,Z3386⟩,⟨Z799,Z1638,Z2643,Z3820⟩⟩,⟨⟨Z156,Z1002,Z2028,Z2843⟩,⟨Z457,(R u86 Z1222 86),Z2256,(R u57 Z3116 57)⟩,⟨(R u7 Z713 7),(R u29 Z1449 29),Z2465,Z3495⟩,⟨(R u65 Z853 65),(R u106 Z1749 106),Z2660,Z3973⟩⟩,⟨⟨Z186,(R u86 Z1056 86),(R Z2061 u103 103),Z2891⟩,⟨Z526,(R u121 Z1265 121),(R u101 Z2316 101),Z3245⟩,⟨(R u71 Z749 71),(R u29 Z1556 29),(R u57 Z2499 57),Z3642⟩,⟨(R u86 Z897 86),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2692,(R (R Z4032 u62 62) u126 126)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1148 7),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u57 Z2927 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2383,Z3318⟩,⟨Z776,Z1586,Z2583,Z3703⟩,⟨Z921,Z1867,(R u101 Z2742 101),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z969 u67 67),(R u101 Z1934 101),Z2813⟩,⟨(R u1 Z396 1),(R Z1203 u22 22),Z2230,(R u57 Z3011 57)⟩,⟨(R (R Z649 u69 69) u93 93),Z1422,(R Z2432 u103 103),Z3415⟩,⟨Z803,Z1651,Z2647,Z3825⟩⟩,⟨⟨Z160,Z1010,(R Z2033 u39 39),(R Z2856 u103 103)⟩,⟨Z497,Z1226,(R u106 Z2264 106),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u7 Z722 7),(R (R u29 Z1470 29) u157 157),Z2477,Z3519⟩,⟨Z868,Z1754,(R u60 Z2665 60),Z3982⟩⟩,⟨⟨(R Z190 u67 67),(R (R u86 Z1124 86) u94 94),(R (R Z2086 u33 33) u42 42),Z2907⟩,⟨Z538,(R u121 Z1277 121),Z2325,Z3259⟩,⟨Z761,Z1560,(R u121 Z2523 121),Z3651⟩,⟨(R u86 Z903 86),(R Z1839 u164 164),(R Z2699 u124 124),Z4042⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1165 71),Z2185,(R u121 Z2936 121)⟩,⟨Z581,Z1358,Z2389,Z3323⟩,⟨Z780,Z1598,(R Z2591 u122 122),Z3745⟩,⟨Z932,(R u37 Z1876 37),Z2765,(R (R Z4112 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,Z976,(R u101 Z1939 101),(R Z2829 u39 39)⟩,⟨(R u65 Z430 65),(R u86 Z1210 86),(R u60 Z2240 60),(R u57 Z3015 57)⟩,⟨Z668,Z1428,Z2444,Z3425⟩,⟨Z811,(R Z1656 u94 94),Z2651,Z3940⟩⟩,⟨⟨(R Z164 u3 3),Z1018,Z2053,Z2863⟩,⟨Z509,(R u57 Z1239 57),(R u37 Z2278 37),Z3211⟩,⟨(R u71 Z733 71),(R u29 Z1501 29),Z2484,Z3547⟩,⟨Z880,Z1765,Z2676,Z3992⟩⟩,⟨⟨(R u86 Z290 86),Z1129,(R u121 Z2102 121),Z2911⟩,⟨Z546,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2354 u42 42) u62 62),Z3263⟩,⟨Z768,(R u29 Z1565 29),Z2541,Z3666⟩,⟨(R u86 Z907 86),(R Z1844 u164 164),(R u37 Z2712 37),Z4071⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z1172 71),(R Z2194 u171 171),(R u121 Z2940 121)⟩,⟨(R Z594 u74 74),(R (R Z1365 u28 28) u155 155),(R Z2406 u39 39),Z3328⟩,⟨Z788,Z1608,Z2613,Z3754⟩,⟨(R Z943 u3 3),(R u101 Z1892 101),(R u86 Z2783 86),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4149,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,(R u37 Z1907 37),(R u86 Z2798 86)⟩,⟨(R u71 Z368 71),Z1187,Z2219,(R (R u121 Z2945 121) u122 122)⟩,⟨Z599,Z1388,Z2414,Z3382⟩,⟨Z796,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2630,Z3813⟩⟩,⟨⟨Z141,(R (R Z996 u28 28) u148 148),Z2023,Z2837⟩,⟨Z451,(R u86 Z1219 86),(R u106 Z2251 106),(R u121 Z3040 121)⟩,⟨Z705,(R Z1442 u124 124),(R (R Z2460 u64 64) u176 176),Z3488⟩,⟨(R u65 Z843 65),Z1728,(R u60 Z2656 60),(R (R Z3958 u62 62) u126 126)⟩⟩,⟨⟨Z183,(R (R Z1046 u5 5) u22 22),(R Z2058 u103 103),(R (R Z2884 u64 64) u184 184)⟩,⟨Z522,(R u57 Z1250 57),(R u101 Z2304 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z745 71),Z1553,(R u57 Z2490 57),Z3632⟩,⟨Z892,Z1799,Z2685,Z4026⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1141 7),(R (R u106 Z2164 106) u122 122),(R u57 Z2924 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R Z1337 u74 74) u94 94) u122 122),(R u106 Z2373 106),(R (R Z3311 u124 124) u126 126)⟩,⟨Z773,Z1572,(R (R Z2567 u58 58) u178 178),Z3691⟩,⟨Z917,Z1858,(R u101 Z2732 101),(R (R Z4077 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4154,Z35,Z35⟩,Z961,(R u37 Z1913 37),Z2808⟩,⟨Z387,Z1200,Z2223,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z629,Z1392,Z2424,Z3388⟩,⟨Z800,Z1641,Z2644,Z3821⟩⟩,⟨⟨Z157,Z1004,Z2029,Z2847⟩,⟨(R Z462 u42 42),(R u86 Z1223 86),Z2258,(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),(R u29 Z1450 29),Z2466,Z3500⟩,⟨Z859,Z1751,(R u60 Z2661 60),(R (R Z3978 u62 62) u126 126)⟩⟩,⟨⟨Z187,Z1062,Z2064,Z2895⟩,⟨Z529,(R u121 Z1270 121),(R u101 Z2317 101),Z3246⟩,⟨(R u71 Z751 71),(R u29 Z1557 29),(R u57 Z2503 57),Z3644⟩,⟨Z899,Z1818,(R Z2694 u124 124),Z4033⟩⟩,⟨⟨Z334,(R u7 Z1149 7),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u57 Z2928 57)⟩,⟨Z577,Z1341,Z2385,Z3319⟩,⟨Z777,Z1588,Z2586,Z3706⟩,⟨Z922,Z1868,Z2748,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4160 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,(R u101 Z1936 101),Z2815⟩,⟨(R u1 Z402 1),(R Z1205 u22 22),(R u60 Z2231 60),(R u57 Z3012 57)⟩,⟨(R (R Z651 u69 69) u93 93),Z1423,Z2435,Z3417⟩,⟨Z804,(R Z1653 u94 94),Z2648,Z3854⟩⟩,⟨⟨Z161,Z1011,(R Z2034 u39 39),(R Z2858 u103 103)⟩,⟨Z499,Z1227,Z2267,(R u121 Z3142 121)⟩,⟨(R u7 Z723 7),(R (R u29 Z1471 29) u157 157),Z2479,Z3524⟩,⟨Z873,(R u106 Z1755 106),Z2666,Z3984⟩⟩,⟨⟨(R Z191 u67 67),(R u86 Z1125 86),(R u121 (R u106 Z2093 106) 121),Z2908⟩,⟨(R Z541 u67 67),Z1288,Z2329,Z3260⟩,⟨Z762,Z1562,(R u121 Z2525 121),Z3661⟩,⟨Z904,(R Z1840 u164 164),Z2700,Z4045⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1167 71),Z2188,(R u121 Z2937 121)⟩,⟨Z591,(R (R Z1362 u28 28) u155 155),Z2392,Z3324⟩,⟨Z782,(R Z1600 u93 93),(R Z2592 u122 122),Z3746⟩,⟨Z935,(R u37 Z1885 37),(R (R Z2777 u22 22) u62 62),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4167 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z1941 101),(R Z2830 u39 39)⟩,⟨(R Z436 u74 74),(R u86 Z1212 86),Z2241,(R u121 Z3036 121)⟩,⟨(R (R Z699 u74 74) u94 94),Z1431,Z2450,Z3427⟩,⟨(R u1 Z814 1),Z1657,(R u60 Z2652 60),Z3943⟩⟩,⟨⟨Z178,Z1019,Z2054,Z2869⟩,⟨Z512,(R u57 (R u29 Z1242 29) 57),(R u37 Z2281 37),Z3231⟩,⟨(R u71 Z736 71),(R u29 Z1503 29),Z2485,Z3550⟩,⟨Z884,Z1773,Z2677,Z3994⟩⟩,⟨⟨(R u86 Z293 86),(R u7 Z1132 7),(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨Z547,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2356 106),Z3298⟩,⟨Z769,(R u29 Z1566 29),Z2548,Z3668⟩,⟨(R u86 Z908 86),Z1846,(R u37 Z2714 37),Z4072⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1174 71),(R Z2195 u171 171),(R u121 Z2941 121)⟩,⟨(R Z595 u74 74),(R (R Z1366 u28 28) u155 155),(R Z2408 u39 39),Z3351⟩,⟨Z790,Z1609,(R Z2615 u179 179),Z3756⟩,⟨Z944,(R u101 Z1901 101),(R u86 Z2786 86),Z4143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471599 ok2471599)
