import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 1794253) (lf 8389501005)) (node (node (lf 86321394720901) (lf 11275534376) (lf 86321394720901) (lf 86321394720901)) (lf 6936768500368374268044) (lf 12544200349672429617172) (lf 1153058410315186392)) (node (node (lf 954848893111279748) (lf 109963645616186) (lf 954848893111279748) (lf 954848893111279748)) (lf 16644571304) (lf 68725987057749) (lf 3211529)) (node (node (lf 12819112095) (lf 16644735060) (lf 12819112095) (lf 12819112095)) (lf 9445602264933595480224) (lf 1062977070778040516) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (lf 96218610196643) (lf 1062963875027648652) (lf 909415)) (node (node (lf 1187857) (lf 92369446043676) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 119311441748167) (lf 2072701)) (node (node (lf 10805780617) (lf 117660629778496) (lf 10805780617) (lf 10805780617)) (lf 35738222026797) (lf 6376054815) (lf 3195163)) (node (node (lf 10625756950164884652048) (lf 16913465468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55531042021381) (lf 9076870068535266394278) (lf 3490121))) (node (node (node (lf 73735) (lf 1245191) (lf 73735) (lf 73735)) (lf 10920940892388331913224) (lf 5436416017) (lf 7047094321)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 35737416605713) (lf 136904298930391) (lf 210014909087838)) (node (node (lf 981886983952621714) (lf 15302418532) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187757) (lf 12986944728738600452128) (lf 3408169)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 136904835916005) (lf 3539285))) (node (node (node (lf 92919001391241) (lf 1695879) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 14698602707) (lf 2056403)) (node (node (lf 5704425491) (lf 105564659515436) (lf 5704425491) (lf 5704425491)) (lf 169328817504276) (lf 9150593986187843141784) (lf 3227907)) (node (node (lf 103914654638229) (lf 14228774996) (lf 103914654638229) (lf 103914654638229)) (lf 35738221944865) (lf 15772459235) (lf 3522869)) (node (lf 3020202019) (lf 99135164195684672269221896) (lf 7449960491) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 1026913085091496068) (lf 1925339) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 1245251) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 118761551708308) (lf 8389615707)) (node (node (lf 5838725143) (lf 117660227125306) (lf 5838725143) (lf 5838725143)) (lf 1414197357230645274) (lf 68725987057693) (lf 3211535)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 811075) (lf 1062977070777794724) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 783718705347707014) (lf 909391) (lf 7449927727)) (node (node (lf 5435957257) (lf 10469531676) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 9076770979996205891734) (lf 1711436586065559612)) (node (node (lf 32437673631771) (lf 16644571200) (lf 32437673631771) (lf 32437673631771)) (lf 8389107771) (lf 1008928926708908190) (lf 3391773)) (node (lf 88521223381137) (lf 112713432342661) (lf 9076870067985174806694) (lf 3244363))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 1008921229322191048) (lf 1657385143260282928)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 4362477609) (lf 136903762043033) (lf 141304224751841)) (node (node (lf 51129505521691) (lf 2031811) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021037) (lf 1013431976446263456) (lf 3522857)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 6198790635083801870468) (lf 14362402902) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 59926672416811) (lf 1744981) (lf 1728691)) (node (node (lf 5704425477) (lf 11543371820) (lf 5704425477) (lf 5704425477)) (lf 169328817504276) (lf 6376087579) (lf 3293443)) (node (node (lf 846764701413228684) (lf 15301640271) (lf 846764701413228684) (lf 846764701413228684)) (lf 1441187618913386528) (lf 15772442787) (lf 3473719)) (node (lf 2751766533) (lf 110514274869385) (lf 16846266603) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 56627600613411) (lf 6241755205) (lf 139104127590605)) (node (node (lf 9961593105864873607174) (lf 1695896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 1761367) (lf 1007675)) (node (node (lf 711652314142883974) (lf 16644522042) (lf 711652314142883974) (lf 711652314142883974)) (lf 138001528610971) (lf 68725718491165) (lf 3326223)) (node (node (lf 35736342749213) (lf 126458870415456) (lf 35736342749213) (lf 35736342749213)) (lf 1859779) (lf 61029808136231) (lf 3227975))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 1958095) (lf 7449976937)) (node (node (lf 9731940489) (lf 13892812828) (lf 9731940489) (lf 9731940489)) (lf 35737416622125) (lf 53332287348821) (lf 141304224768189)) (node (node (lf 10404368998033204142098) (lf 1597519) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389140541) (lf 53332690051153) (lf 3211553)) (node (lf 123708011454621) (lf 125908377247941) (lf 57731273498665) (lf 3391821))) (node (node (node (lf 1122313) (lf 12482723847) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 1728595) (lf 1007699)) (node (node (lf 10109185061857406386195) (lf 116559507521576) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 106114751783085) (lf 136903762026697) (lf 141304157634784)) (node (node (lf 85837127537679366701088780) (lf 116561655005256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139101174472861) (lf 1859683) (lf 3440941)) (node (lf 12013854883) (lf 8486430125394151096454) (lf 128108474212521) (lf 3277149))) (node (node (node (lf 7379454317793767399558) (lf 15301927012) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 90673421184014633310388236) (lf 51133264076869) (lf 16577781975)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (lf 20804059158) (lf 14967070875) (lf 3416479)) (node (node (lf 2214846491) (lf 2031695) (lf 2214846491) (lf 2214846491)) (lf 12953575585) (lf 13134568226422340206660) (lf 3391803)) (node (lf 6778363941) (lf 7969930299079227113608) (lf 7315742821) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (lf 3154436131) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 1433759) (lf 15302066276) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 47834326425623) (lf 16980599003)) (node (node (lf 10268893321) (lf 109964048269376) (lf 10268893321) (lf 10268893321)) (lf 9224227824150619963546) (lf 6510338139) (lf 3227927)) (node (node (lf 53328528777233) (lf 16644866148) (lf 53328528777233) (lf 53328528777233)) (lf 55531042054213) (lf 13208364209916567142438) (lf 3375433))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 6510223437) (lf 7449944113)) (node (node (lf 10805715081) (lf 125354795368476) (lf 10805715081) (lf 10805715081)) (lf 4362477615) (lf 123709622509781) (lf 140754468946108)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 8389107757) (lf 53332555800609) (lf 3211559)) (node (lf 7084274890716363292816) (lf 8412670172896167502018) (lf 7047258185) (lf 3391829))) (node (node (node (lf 9740205138888510980100) (lf 1597575) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129204227498147) (lf 5839151123) (lf 2023651)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 123709622395033) (lf 141303889002688)) (node (node (lf 88521223397525) (lf 126457259802696) (lf 88521223397525) (lf 88521223397525)) (lf 106115691405487) (lf 7181492323) (lf 3391797)) (node (lf 1351717) (lf 40136939708425) (lf 1925227) (lf 3375457))) (node (node (node (lf 24740957888517) (lf 2031751) (lf 24740957888517) (lf 24740957888517)) (lf 130303739125901) (lf 12544200349672429731908) (lf 141303956185305)) (node (node (lf 117108525670533) (lf 138550008840236) (lf 117108525670533) (lf 117108525670533)) (lf 16711688361) (lf 53332555816989) (lf 3490053)) (node (node (lf 6375596059) (lf 117661971955796) (lf 6375596059) (lf 6375596059)) (lf 17248559293) (lf 13134568226422339960868) (lf 3244349)) (node (lf 125905424130211) (lf 876635) (lf 59930565189677) (lf 3408231))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 1925325) (lf 8389500973)) (node (node (lf 95118293082253) (lf 11543969836) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486564) (lf 119311307530437) (lf 2056315)) (node (node (lf 1237015) (lf 12482895930) (lf 1237015) (lf 1237015)) (lf 16644374680) (lf 53332555767837) (lf 3227913)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 565315) (lf 1062977070778040484) (lf 3440961))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 127004935774371) (lf 663631) (lf 7449927727)) (node (node (lf 2214731789) (lf 94568469331996) (lf 2214731789) (lf 2214731789)) (lf 12819226795) (lf 9076798002144061571270) (lf 68727732019293)) (node (node (lf 14563942553) (lf 123158187999296) (lf 14563942553) (lf 14563942553)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 88521357631641) (lf 97926090784102505085681668) (lf 8781695141208057757862) (lf 3539273))) (node (node (node (lf 188423) (lf 1245319) (lf 188423) (lf 188423)) (lf 11879653543) (lf 6510223377) (lf 1657385143260479568)) (node (node (lf 14027202705) (lf 102265856147496) (lf 14027202705) (lf 14027202705)) (lf 4362477613) (lf 123709622509721) (lf 25636585582)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 12986944728738332016672) (lf 3424553)) (node (lf 2886000675) (lf 1630279) (lf 128108608659657) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 14227767303) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 14430134419) (lf 2056371)) (node (node (lf 1946329093) (lf 11543273516) (lf 1946329093) (lf 1946329093)) (lf 20670021668) (lf 1794139) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 14362001487) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1441187618913386528) (lf 15369789603) (lf 3359031)) (node (lf 6778298403) (lf 99135754527523827993837576) (lf 109412288176133265261609002) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 1053962173398220994) (lf 139104127639781)) (node (node (lf 918828891648401540) (lf 1597592) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 972894631594852500) (lf 8389615675)) (node (node (lf 10256777031044682629126) (lf 123157785346106) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1414197357163397146) (lf 68725718556749) (lf 3244303)) (node (node (lf 14966579351) (lf 16644751446) (lf 14966579351) (lf 14966579351)) (lf 1614019) (lf 1892455) (lf 3547567))) (node (node (node (lf 78582687194285503361908741) (lf 3441021) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1035923583082487942) (lf 1712335) (lf 131407344877774)) (node (node (lf 3288604689) (lf 13087506460) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 9076798002144061472918) (lf 14020088513050138345532)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 33539064438813) (lf 1004422578034032798) (lf 3490077)) (node (lf 106113677893785) (lf 125908377215173) (lf 1908841) (lf 3260747))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 941365585509941392) (lf 1657385142991847472)) (node (node (lf 1812111379) (lf 109962437656616) (lf 1812111379) (lf 1812111379)) (lf 3288670225) (lf 123709622493385) (lf 141304224751809)) (node (node (lf 33537319477269) (lf 16912449603) (lf 33537319477269) (lf 33537319477269)) (lf 139100906021021) (lf 1153045214564909216) (lf 3244331)) (node (lf 12013838499) (lf 98531217821735768159698950) (lf 128108608430249) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 15033171975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416805) (lf 51132995625029) (lf 1126035161941164210)) (node (node (lf 10182981046450943836164) (lf 13892943916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 169328817504276) (lf 104576584825608357357961242) (lf 3318163)) (node (node (lf 846763051944411276) (lf 15302516836) (lf 846763051944411276) (lf 846763051944411276)) (lf 175926222913568) (lf 1876069) (lf 3506487)) (node (lf 6778331173) (lf 128107132035271) (lf 15906726059) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 3154452519) (lf 7315628109) (lf 139104127590573)) (node (node (lf 1302673) (lf 14228324436) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 52232775720983) (lf 8255266875)) (node (node (lf 963857191810515078) (lf 138550948364346) (lf 963857191810515078) (lf 963857191810515078)) (lf 7010609527555859234970) (lf 105180088500219139439820828) (lf 3490067)) (node (node (lf 53328528793629) (lf 16644833376) (lf 53328528793629) (lf 53328528793629)) (lf 1613893) (lf 13208364209916567371846) (lf 3260743))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 1712209) (lf 7449976913)) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (lf 3288719405) (lf 48934106603593) (lf 139105067180221)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 53332690051105) (lf 3277089)) (node (lf 123705863905425) (lf 117111747289221) (lf 7047274569) (lf 3440973))) (node (node (node (lf 40133315338245) (lf 12483354682) (lf 40133315338245) (lf 40133315338245)) (lf 10994736881380318601250) (lf 5839167571) (lf 811091)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 119311307448473) (lf 141304157634752)) (node (node (lf 85837127663781805736280084) (lf 117661166649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 6913040483) (lf 3457325)) (node (lf 15235080355) (lf 8486466157489704943750) (lf 136904835670185) (lf 3211615))) (node (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (lf 90673421238059478307602444) (lf 51133264076821) (lf 17249018103)) (node (node (lf 86321931657349) (lf 125355869110316) (lf 86321931657349) (lf 86321931657349)) (lf 20804059158) (lf 1126021967331868826) (lf 3449251)) (node (node (lf 2214846487) (lf 2031823) (lf 2214846487) (lf 2214846487)) (lf 17248559295) (lf 13134568226422340206628) (lf 3440955)) (node (lf 6778298373) (lf 8560262138234951729288) (lf 8389501035) (lf 3506533)))) (node (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (lf 6912532515) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 1695903) (lf 15436284006) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 52232641372183) (lf 16980598971)) (node (node (lf 10805780629) (lf 12885549120) (lf 10805780629) (lf 10805780629)) (lf 9224218816401005428890) (lf 6510338135) (lf 3277079)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 46734143692805) (lf 131407277777063) (lf 3408201))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 53331750395921) (lf 7449747505)) (node (node (lf 11879456905) (lf 126454307012636) (lf 11879456905) (lf 11879456905)) (lf 35737416605737) (lf 119311441764553) (lf 139105000063164)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 8389107741) (lf 53332287299617) (lf 3227943)) (node (lf 8265006124671624741008) (lf 7822338331541218279556) (lf 7047258153) (lf 3424597))) (node (node (node (lf 84122371432581) (lf 13422362631) (lf 84122371432581) (lf 84122371432581)) (lf 129205167038635) (lf 14430150867) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 16644374568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 136904298930329) (lf 3162371)) (node (node (lf 88521223397517) (lf 16644636744) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405471) (lf 6913024035) (lf 3424565)) (node (lf 24741763391523) (lf 44535120437257) (lf 7449976939) (lf 3408225))) (node (node (node (lf 42334217805837) (lf 16912449543) (lf 42334217805837) (lf 42334217805837)) (lf 130304007577765) (lf 12544200349672429731860) (lf 17249018089)) (node (node (lf 702645114753925252) (lf 105565599039546) (lf 702645114753925252) (lf 702645114753925252)) (lf 16711688345) (lf 68725718605909) (lf 3514795)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 17248559281) (lf 130307766132933) (lf 3326269)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 8389501029) (lf 3424615))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 774711505958748292) (lf 1794243) (lf 7315497005)) (node (node (lf 95118293049477) (lf 12483493946) (lf 95118293049477) (lf 95118293049477)) (lf 8707655931444491223180) (lf 117112149942421) (lf 1024123)) (node (node (lf 2080563219) (lf 13893058618) (lf 2080563219) (lf 2080563219)) (lf 1531963) (lf 68725987057741) (lf 3178765)) (node (node (lf 10671579287) (lf 123159664394326) (lf 10671579287) (lf 10671579287)) (lf 581699) (lf 1044961022799544484) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 647239) (lf 909359)) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 8191327264458147414166) (lf 1711436586065690716)) (node (node (lf 7969714099905612644488) (lf 125357211287616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124077) (lf 123710025195735) (lf 3277083)) (node (lf 106113677910173) (lf 117111747322053) (lf 9076843046387410583718) (lf 3162443))) (node (node (node (lf 319495) (lf 10469212167) (lf 319495) (lf 319495)) (lf 15637749925) (lf 123709085556937) (lf 1657385143260479536)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702993) (lf 136903762043081) (lf 25636585566)) (node (node (lf 18143888236565) (lf 15436636262) (lf 18143888236565) (lf 18143888236565)) (lf 139101174472891) (lf 12986944727638820388896) (lf 3457321)) (node (lf 6644097059) (lf 56630687899719) (lf 128108608659625) (lf 3408215))) (node (node (node (lf 110512261177481) (lf 14228185172) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064422562) (lf 14698569875) (lf 1859795)) (node (node (lf 46731190509573) (lf 13087637548) (lf 46731190509573) (lf 46731190509573)) (lf 20670021652) (lf 6376104027) (lf 3260675)) (node (node (lf 720662262378037388) (lf 15033172047) (lf 720662262378037388) (lf 720662262378037388)) (lf 175926223011888) (lf 15772475619) (lf 3408183)) (node (lf 3020234789) (lf 99135754527527676485877768) (lf 16040960235) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1679437) (lf 130307900350637)) (node (node (lf 253969) (lf 13423018056) (lf 253969) (lf 253969)) (lf 1433647) (lf 117112082825364) (lf 1007723)) (node (node (lf 87421443301523) (lf 125356808634426) (lf 87421443301523) (lf 87421443301523)) (lf 105015911276699) (lf 51132995575837) (lf 3260687)) (node (node (lf 14966841503) (lf 138552827412566) (lf 14966841503) (lf 14966841503)) (lf 1630403) (lf 61029808365607) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (lf 1035923583015338118) (lf 1695943) (lf 131407344681134)) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 13422362691) (lf 50031738724379) (lf 50031738724379)) (lf 4362575917) (lf 1843297) (lf 3522847)) (node (lf 123705863938201) (lf 117111478853765) (lf 7047274597) (lf 3293515))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 1008921229322190992) (lf 1657384043480219696)) (node (node (lf 1812127763) (lf 11274936360) (lf 1812127763) (lf 1812127763)) (lf 4362477585) (lf 136904298930389) (lf 141304224555201)) (node (node (lf 51129505521685) (lf 16913031292) (lf 51129505521685) (lf 51129505521685)) (lf 106115557073053) (lf 1153045214564843680) (lf 3309867)) (node (lf 15235063971) (lf 127008023060679) (lf 136904835899593) (lf 3359067))) (node (node (node (lf 7379454313395251101828) (lf 15033491552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 59927477755949) (lf 51132995624981) (lf 16712130791)) (node (node (lf 86321931657363) (lf 116559775957036) (lf 86321931657363) (lf 86321931657363)) (lf 2539558) (lf 14967070931) (lf 3326211)) (node (node (lf 846764701413179532) (lf 15435874383) (lf 846764701413179532) (lf 846764701413179532)) (lf 1441187618913386528) (lf 59930162520133) (lf 3522871)) (node (lf 55528088969221) (lf 128107132035269) (lf 9224444023324234498218) (lf 3391845)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 56628003282983) (lf 100344827939109294114897932) (lf 130307497500845)) (node (node (lf 1433745) (lf 14362542166) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 48934106488855) (lf 8255135803)) (node (node (lf 10268893333) (lf 12885450816) (lf 10268893333) (lf 10268893333)) (lf 9224227824150620029098) (lf 1826911) (lf 3178773)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 46734412161093) (lf 13208364209916567371814) (lf 3293511))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 57727112241189) (lf 53331750395977) (lf 7449976881)) (node (node (lf 11879456909) (lf 117658213859356) (lf 11879456909) (lf 11879456909)) (lf 35737416622121) (lf 53332287348809) (lf 140754468946156)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 53332690018337) (lf 3178789)) (node (lf 123708011454617) (lf 125907840311429) (lf 7047274537) (lf 3457357))) (node (node (node (lf 40134925950981) (lf 12885426183) (lf 40134925950981) (lf 40134925950981)) (lf 102816082665643) (lf 6107603027) (lf 203417839222866)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 136903762026649) (lf 1157563659344150720)) (node (node (lf 85837127663781805736280076) (lf 123158724870216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 864795044787617948) (lf 7181475939) (lf 3522861)) (node (lf 15235113123) (lf 1646665) (lf 1049465172316979368) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 15436144742) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292621) (lf 48933972254741) (lf 16712130793)) (node (node (lf 117108525703317) (lf 126455380754476) (lf 117108525703317) (lf 117108525703317)) (lf 20804059158) (lf 53332555817045) (lf 3457285)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 141300197744801) (lf 13134550210374361710628) (lf 3473723)) (node (lf 88255274378863047984037892) (lf 8560262142083443769480) (lf 7315742765) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 6912598055) (lf 13758931085) (lf 1957999)) (node (node (lf 1695919) (lf 2031768) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 12617996333166656897094) (lf 16846250171)) (node (node (lf 10268876937) (lf 13893107776) (lf 10268876937) (lf 10268876937)) (lf 1548349) (lf 6510338079) (lf 3293463)) (node (node (lf 53330676293649) (lf 16644882534) (lf 53330676293649) (lf 53330676293649)) (lf 55531042086981) (lf 128108608413863) (lf 3424585))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 6510223433) (lf 7315726417)) (node (node (lf 14026940553) (lf 16644276252) (lf 14026940553) (lf 14026940553)) (lf 26941055115281) (lf 136903762043093) (lf 140754468831420)) (node (node (lf 120409073868947) (lf 15033983072) (lf 120409073868947) (lf 120409073868947)) (lf 68723570745373) (lf 12986944728738600517712) (lf 3309863)) (node (lf 1335331) (lf 8412634141899923931268) (lf 57731139051561) (lf 3473749))) (node (node (node (lf 92919001325701) (lf 13422878792) (lf 92919001325701) (lf 92919001325701)) (lf 102816082649251) (lf 14698586323) (lf 2023603)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (lf 102266595197074) (lf 136903761928345) (lf 3187075)) (node (node (lf 86322065875085) (lf 138551887888456) (lf 86322065875085) (lf 86322065875085)) (lf 105565935485086) (lf 106993846205060452603936802) (lf 3473717)) (node (lf 2751766563) (lf 48933166948361) (lf 7315742763) (lf 3440993))) (node (node (node (lf 9887652997286160605188) (lf 16912539772) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 130304812884133) (lf 12544182333624451366932) (lf 17249018073)) (node (node (lf 954848893111279762) (lf 12482797626) (lf 954848893111279762) (lf 954848893111279762)) (lf 16711491737) (lf 68725718605853) (lf 3547567)) (node (node (lf 10551960966121102983190) (lf 125358553464916) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 17248559265) (lf 130307766132901) (lf 3350935)) (node (lf 95119098552453) (lf 1695949) (lf 7315693645) (lf 3457383))))) (node (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 1026915284316102818) (lf 1925315) (lf 68726792429645)) (node (node (lf 112710479093893) (lf 12886147136) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488486540) (lf 118761551708356) (lf 8389615723)) (node (node (lf 5838659603) (lf 116560715481146) (lf 5838659603) (lf 5838659603)) (lf 1414197357230645290) (lf 53332555702301) (lf 3162383)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (lf 680003) (lf 1062975421309026468) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 127005338427555) (lf 778319) (lf 7449960551)) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 9076798002144061571222) (lf 1711436586065690684)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 4094124061) (lf 122610245099679) (lf 3326235)) (node (lf 123705863954585) (lf 125907840344261) (lf 9076870068535266164902) (lf 3195211))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 123709085524113) (lf 13577299093589848621104)) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 119311441666201) (lf 25636487262)) (node (node (lf 18143888236557) (lf 2031683) (lf 18143888236557) (lf 18143888236557)) (lf 103916399599773) (lf 1153045214564909264) (lf 3506473)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 14362001415) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 5704491029) (lf 109962706092076) (lf 5704491029) (lf 5704491029)) (lf 20669825044) (lf 6241869851) (lf 3285391)) (node (node (lf 846764701413228692) (lf 15034081376) (lf 846764701413228692) (lf 846764701413228692)) (lf 175926223011872) (lf 15504007331) (lf 3424567)) (node (lf 55528357437477) (lf 99135754527527676485861384) (lf 15906726115) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 2751782947) (lf 6241787981) (lf 139104127639725)) (node (node (lf 385055) (lf 1245263) (lf 385055) (lf 385055)) (lf 3288719403) (lf 118761551593620) (lf 1007707)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 105015911211163) (lf 68725718556701) (lf 3293455)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 1728707) (lf 56631493189671) (lf 3211591))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1827023) (lf 131407076245678)) (node (node (lf 5436219409) (lf 10469629980) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 1777753) (lf 141304224768237)) (node (node (lf 50031738740763) (lf 13423370312) (lf 50031738740763) (lf 50031738740763)) (lf 4362575901) (lf 53332690051161) (lf 3178785)) (node (lf 106113677893777) (lf 125907571875973) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 1008921229322158224) (lf 1007715)) (node (node (lf 5570224147) (lf 13892911144) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 123709622493337) (lf 141303956119745)) (node (node (lf 51131384569877) (lf 13422420040) (lf 51131384569877) (lf 51131384569877)) (lf 139101174472877) (lf 1153045214162190496) (lf 3326251)) (node (lf 11476983971) (lf 7896134315035445444742) (lf 136904835899561) (lf 3391835))) (node (node (node (lf 7379454317793297612932) (lf 15301640199) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 90673421238059478307651620) (lf 46734814781461) (lf 16712130775)) (node (node (lf 117108257235091) (lf 117659287601196) (lf 117108257235091) (lf 117108257235091)) (lf 2539542) (lf 16846151899) (lf 3350935)) (node (node (lf 1302559) (lf 15436734566) (lf 1302559) (lf 1302559)) (lf 12953575601) (lf 57731139018789) (lf 3359035)) (node (lf 3020201989) (lf 8560262142083443769540) (lf 1941613) (lf 3424613)))) (node (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912548903) (lf 14027432133) (lf 139104127393965)) (node (node (lf 1302663) (lf 15033630816) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 52232641470487) (lf 16980599019)) (node (node (lf 10805780631) (lf 13087801408) (lf 10805780631) (lf 10805780631)) (lf 9224227824150620029082) (lf 53332690034775) (lf 3211543)) (node (node (lf 35736342732817) (lf 126459138850916) (lf 35736342732817) (lf 35736342732817)) (lf 55530505183301) (lf 13208337187768711561254) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 5436448841) (lf 7449944145)) (node (node (lf 14026940557) (lf 123155772080156) (lf 14026940557) (lf 14026940557)) (lf 3288719401) (lf 53332287332425) (lf 1153060609606910140)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 4094009373) (lf 53332689952801) (lf 3227941)) (node (lf 123708011454609) (lf 125908377182341) (lf 57731273269289) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 12886007872) (lf 40134926016521) (lf 40134926016521)) (lf 102815948431523) (lf 5704933395) (lf 2056439)) (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 864788446912512144) (lf 136904298930377) (lf 141304157438144)) (node (node (lf 85837127663781805736230924) (lf 125357748158536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1135012671898615964) (lf 6778806307) (lf 3375413)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 1117020816129196200) (lf 3342687))) (node (node (node (lf 42333143965709) (lf 2031623) (lf 42333143965709) (lf 42333143965709)) (lf 95119232770189) (lf 51132995510293) (lf 16712130777)) (node (node (lf 117108257235077) (lf 16644407340) (lf 117108257235077) (lf 117108257235077)) (lf 12953395353) (lf 68725987057755) (lf 3482023)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 12953559201) (lf 13134568224772871192612) (lf 3522875)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 68726792478821) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 15906480269) (lf 909419)) (node (node (lf 927837191354318982) (lf 16912679036) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 12617996333166656897046) (lf 16846119099)) (node (node (lf 14563877013) (lf 116561118134336) (lf 14563877013) (lf 14563877013)) (lf 4362575931) (lf 6376087639) (lf 3326231)) (node (node (lf 10625612834976808796176) (lf 138553901154406) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 55530505150469) (lf 9076870068535266394310) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 53331750363153) (lf 7315529777)) (node (node (lf 11879587985) (lf 138548935098396) (lf 11879587985) (lf 11879587985)) (lf 3288703017) (lf 119311441764505) (lf 8255299679)) (node (node (lf 981871590655615122) (lf 15301640259) (lf 981871590655615122) (lf 981871590655615122)) (lf 95509714830349899919622172) (lf 12986944728738600517664) (lf 3375401)) (node (lf 2617548835) (lf 8412670170696942895236) (lf 7047028777) (lf 3490133))) (node (node (node (lf 110511187370117) (lf 1105999) (lf 110511187370117) (lf 110511187370117)) (lf 129205167055019) (lf 14295916691) (lf 2056419)) (node (node (lf 1946329107) (lf 102266124582956) (lf 1946329107) (lf 1946329107)) (lf 4093943829) (lf 9150593986187843240136) (lf 3195139)) (node (node (lf 88521223348365) (lf 14227767375) (lf 88521223348365) (lf 88521223348365)) (lf 1581121) (lf 15504023779) (lf 3506485)) (node (lf 55528088969251) (lf 99135754527527676485877828) (lf 7449960547) (lf 3473761))) (node (node (node (lf 9887797121270329483268) (lf 10470227996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130303739076749) (lf 12544200348022960848916) (lf 16712016089)) (node (node (lf 954846693886673028) (lf 13087752250) (lf 954846693886673028) (lf 954846693886673028)) (lf 12886278296) (lf 53332555767885) (lf 3383707)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 141300197630113) (lf 130307497435301) (lf 3375425)) (node (lf 125905692598437) (lf 1679555) (lf 7315693613) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194423c4b438eb60b92557c103094d1d6e3ad8aaf0d512d060818515094d2cfe0fb825705012cf612b81d6967704dc0b34b398d0a1b1259bc083035205b236dc8210db6000a381c81d0e05293626e85d300ce0fda3e3ca4d0f8d2cd63fb882496670b944f7847a8f5f1ebc1fd4b3183d616ec1204b038aa616c45678b030ae52cbe2f786ba965b0c7c1724b2b887e0f92533c32914cd2ca62ac855b13712c9e280847a964b07ac1734b0186520b9252ac39916011d1652a874496471a9c509864c9643173c2c24b1f835e0d6a58ec2d505a2027a530c5710fe329843f847098e12024258dc3c51633154c2c94b158cc22c5258bc661090e047c2464b158a9e105c2434b1383120502588c7830ece26aa587c5c70d012c3604482888def1bdc3a24b0b821e036a584c4190d791d0e40f8742960f10742c34b05887a15123d4c7a907f52c0e3f687409603154c2b84aff873216e42bc4afd81ce140c57c426984d20c1a57dc5750ca611f257cc4b715f1292e1cc8a4a95f30e642404af783fe160a57ac4d715e717343404af1869e1b2c35e4aef835605b2576c65f0ba2160a575c5c50b052ba620f816c95cf18442c14ae58762161a190c32106c91eae3e886e787f61b9c3d54ae38542073c13246f38cbe1ad2355c75b0eba1bcc37b882b0fe21aac327857295c313245154adf8c3a0f0c2d44add864a278a0d9c34904b60a220d3c1a703652b6e2af8671079a170c2d24ad98cda171c5554ad78b5615c42bc855303e207ac47a85c911812b564e8836495a7010c02282f095a315cc32786a6959f16c4566c21704752b2e1968a1a8f87085c2db823c8e2b1334247420b906a1f0a103c2070012082a075c00301d61b6c4108714959311742464ac78abe0eac2e18584958b08041db85849587063c1b34ac193b22ac255fc45d090d20ce41988350ead1e9607b848a8dbb1b743d283fa957b188428d86c695770c7c1714ab98aa615ca55bc2ef05da041c10e821b13852ad641186de95670b34221864c95631a143534aaf903e20aa556c5e50c5a0aac152831495570f3453486650b49029e05380a506d52aa60c484f10a512a9e1f180a907bd2a9634883069547193c2ba8aa1937e0b8a54fc1eb13312a760d581ad12452a6e41587bb903e1eea54cc3ab0b011e9e31086428e571e9c1fd46fb8df61caa54bc25706352a5607a8a9388b61222377c6ef0f5d0d6e1ac835a9523146c362417f82fe29e618b831b030229e2167c2cf013d2a3e26980f502492a361d5848e951719942444a8986a21ae2543c32d063e237a542c5010a892a0e4f7847c950328ec1b54a7f8662227a53ec32d066223e253dc9ef05d129e6151809e94ef28ec1b64a758c421652539c57514e31fc437b875d05d529be2af85808e53184c2c141b990521ca20c1c5470a9e060c0dc4a6d88361ad2535c2e106d91e4e402879294d30f3433884a88c131a1430486a694cf1a2c3544a658cda19bc1e94a638cb2160a530c80f1059297e1d58584844307dc1678221048d297600b8a5b87160e341f9435b86b6027a52cc7f1101e1ef252bc29d0302027a52ac6f70eb91ee63dc882910111d4e407875294a719342bc8a5190121fb641487ec8e3b117424446eb8dd61c72527c3f507e6105c1e04a4d8de61f72518c6650ac628c42454a4b88a611f2378c7ed0de21e041b54a49946a290c4434a478aea154c49347218e2e208c3904a458eb6207c3a84a17942e1ee2521c2f91139274e4e987ec94830bec46d4a3f8d3628f630986b686c70cbc1b182e185c228ee3ac878086c70cbc1b14a398fda1bc4404864c926b24d400b44d989ba13644c94a37946a236c17d88c4946b0bf417b8928946713742698980946303bc00b47ef903e1fba47fc8ff10a6005a517c5cf12b528b626e84c7131516362c686c2945719b42e0868094531b04513ca0b0fb128961788a23938e1cfa3b1c09107f61c2441187a68dff1bfc3b14a218cca120c2c246ff8dfe1dfc1b34a1f899a122250ec69b0d71286e4e5836494331e1c3f0c7e30fc1209e4138a1790521f6a50ac45b0951284e4e788089423282c40349f58d861fee4fa88328edb207c3fd46fd8dfa1db2507c503033614fa506c7eb141720d44194a098ff6207c41c4a078d3619aa502c55f0b8a1682501c18501b20442500c6210c8927fe2af85a093fb20e43b3c81f0ecd27ee41c89f9903e1f1a4fbc45d0cd527d641a877e93e71bf43b049f188b6128a4f7c7bf0ebd27b6077845f091127ae28786a8836706cc04f49e98dfe114440ac8150ca9279e3cb871181221bbc38849e58106027a4f1c1e505c5278619c89df83e20b8a4eec1eb05c5276e264895293b326dc41547bf8df61efa4ebc051018927564e8836693a720a43c049d18f02273e414882688cb119433549cd8aa6079c10b85730b2a1fac3fbc8350fed272e17689c98efe271e41a8762938b055c0a98079025604a44e1c00301221b7c41187088dc7000c370c6e30dc127062b989bf8eba26f640787f08f131bf43c449bb90521ee24dcc00307f61b8440e87a8936f1bcc3ad49b58d161a9a4d9c13b06351d66414875893630d1c1878286935f24044868907135b0e6423c4407880e005a4d5c21705d926a610e86230b29269e08482ee8a2f13e428b853e934b0eac24349a3922223dc19082c306c9) (q (ReplayFast.packedGroup 6 0xd4435e86b90d061a5c34c8309024e059c0b48033083e004c07f4b9791220d3c5cb4bbd89821a025ddc7590f020d925b7c90516dd2ee63ac89e2976f0d7c17f4bb58bfe2bfa5d9c5c7098a1a025d8c5150a952ebe29686d696df2e9c5b74b97974e2e5a5d6c4390ec52eae2f08ba980061d341284ba78d721af434b86990c2e002a5d2c24f13712e8e3368b0e9743004c00a87b4973f0334390c1310e42042a5cec2c906d50c8615d832097371ae435e86970d32185c56c4b99944608ea5cbc6b90d7a1a5c34c8617172b0054009880297270f341f84b6f8d721af434b86990c2e23fe00a801311fd2d9e00a80130f9d2ca635c86bd0d2e1a6430b8819802a2062370c4e90dc12b6600a80130ff92ab636586c912452aae12589c2939b18842ff89cc929b079c55c4949857e19324a2c64d12831d0c405493d884a279c1e549398cda19bc4c449358b82157c498c5850b06106c036492f849a2a9248bc66d0d92153c3408a2b086616ac44c85ff0c992396081820d0a5123260f382409157084c1764185919a231c4e140d9830a0364089488b868e020c14048758cc21222438c11d048d21b60818b6490d3095c5b9801490cb0b6c5b78012888f111c062486185de0b9442fc7590ec9217634f84f290b31294253867107a1213e16d82d90809211e4218287083a1232421c41b0919206e34f881b062d0b461a082d105aa20a241ac5fb11ad20a61ad809f026a0c4a411c2d906352086334848c903f22840f588b8903b0b6c18d45a38b4619642d3481b827a101240cc013101d205e1c5848c8e6b1b6c37187350f52181c0fa409b80261f9a04bc0970135005e4368016900b21f440248039086200a3fec8790ff91f9e42b87e6901f219449a47e390d21f8a3eac8750fa91f3e42387ce8f9b21c43e647c990961f223dac84f0f691e5642e879488172184205477d90be1df21c6c04f071920361558aaa877710b41dd43d3885a0f4a1e7c42d079d0f4621683d0879710941e543c9884a0f221e3c425078d0f2e1c283ca87930e141e443c7870a0f1a205c8590815005600a840a8017002c20540138026102a00bc93d002d20164a680169007222c00b47fd9292005a3f3c917002d1f8e49c80168fab251400b47cf9156005a3e6c941002d1f2646480168f6b239400b4795925e005a3bec931002d10162028016871b0e3400b438f871e005a1ffc3ff002d0e2e1c5801687230e4400b46ed8efa1bb23bdc77d0ef51c9e3be87268e3f1df438f43fb8faa0fea048c7d50121000e3ea80028f231f543ca46e5900a1b9239dc81d0e751cde40e87368e33207438c478b903a1e42395c8230e551b7e41186de8df3208437c417d8f1605f23a4c78b0e911d563c587548e5b207c396479d903e1e72389c8290e25178e41485e28e1f20a4387470790521c1a3b8c8290ee103463f180d08dd31f8c37447b38fc61f223d0c7e30f411c2e407870a8057203c01547b1901e20323d6c80f0ff91e7e407879e89d720d4275465590361952396c8190ca91c4e40b86548bc7200c2f145238fce148a275c7cd09d51c3e3e784ea882b1ecc20a470b8f6a1052383c7b108290fee3d683fa82fb1cb40be40d18e260342048c70f01211be638380908deb1c2c048402b8dea00aa374c6f90055000e37480028dcb1b9400146ed8dda000a555c5e50c59271619589c494cb12d45b34a5b87122ca20bfc4311559026e04d817e94630e445184a4f94b6293a4e6c5b1139915763388aaa8a53131456c41b38c1e06ca10fc045043d148e1c4855c8897109c29143a387060e8a02cc04100b10f2e02383ca8793011c1e443c7808e0f1a085c04302150eee1c68a6480db0e2c1dd4049809201b2034c04900d101ae024806a80e30124038442b8856112a227c42b089d1136215844c889310ac22441138096044a088c04b022108ae026822a84530134114422d809a08b2217c42f0a51119e1c7846687730e2c1dc43bd87160ef21dfc38b077d18ae218862a8c5b10c4316462f886218ba295c42f0a550f4e1c683d2879f0e341e743d1871a0f42037c04900dd2aa62178aa89407012c5014b918c422e3e2a98594971b19c41e6859e97171c6c18cc31901212ad60858003156a1c5a5a1c50f1685089611282ac8dbf1b7c0014b898ee220a441b4b87842e08f25c2c6430c9a187c1658762970704740624b8187320f7a5bfc9bd0af12df641586a68eef1e2c3bb4b7b86121d5c3b7c8350edd295e05f8a5696f30b4c04f4815906a20523f4c0030aba1bb43be87e896ef03844e14b7584ae0c525b9c69d06292dc612c81d68dc304c400186e10e451d3e25386650b411bbe12883fb0dde1d3a5b7c69d04b60c525b6c88103d622620e8c1d10cd52dae290851f0ec52da623784788e5f1cbc0484b678a7a0f5c24e4b6581ba04925b1c61d0b512d86048819f0e5f1c1c410872e8b1307fc2c44b438676039c5a144ab842e18842cc44a5894a196c2554b5f8d0a1aa25aec671079a12aa5adc10300a20492386c20d042e2b6c47a4319900a1c32189c3190cc60c4a5acc1eb11e52d5e485851b12112d56041816296a71a145a147618f161d8417243c187160f025a8c2e70e8a08ea237c65308de15d25a7c10f094d2d36229847a96930f0c5a4475b8d0a1d6a5a5c61d0d852d261c983ee968f07c40f288d6968b) (ReplayFast.packedGroup 6 0x230c685c1eb059234265dd82e2999b3334683cceb118533362d582c9199a22944e6835311bd3336073821719992ef648686c90d7a0c745de890109ae1a04336890f1a0b221417e88c303d6340e10b82ed10be0b8a5dec6c9177a2424229831d0732221417e84db11861a042de81eb0cda2a8c48782e30aa6340640a875699ff0b241b24cf98d9233e446185cf0d6a195c67ec68119f7136c4424cf991f6221436484db1456243c677831d16230b24588836499ef33643224bf78a0610f425b819b17ed33d63648bbc997f0f1465f4cf3935627241b54cf193fa2f2a677c6b90d32339c35e4ced8d921ae25fbc54517ee1932675c2fd110933a60fd8203080d339e482860b0c2223fa672c55f0b49338e081851510b13386334848899bf134c2454cdd9396336e0ca836699b31ec43c24cd1873216f457c8a590af1007e0f982e6803b007400f8cd099af33544028b7585b22dd266ac2db026e0c5a669c0e7065e2182668ca8305cd333e3fb8a74999b07ac5a84ccb878e1e2c3d449e78b2a164c10a89e7078d332607a8488998f085c4d585990f5a1da2662c487198712245fdc03b077917e62fc8bfa998309840eb4cbf8b6e32f432989ab192a127265ec2170b2e32ee4008cb98dfa26aa65bc3ab0b0a32d6332848a99671a143108cb18d8232be5088642995b2ac4509864499571ec43264ca99202171c4874ca7937a20b43534ca58a361b02651c5fb03d632863538c9f93b20b8a64ec20b1416127460286c0993712dc2408c1d072a1d8a64cc66d0b4a167c64bc2a904512ef63378bbc8e4f0c2406685dd860e0c242ee81310e4e1eba64ac7b30ed5324e508864a945328a429e45df8bbe2052648c79d1055323e4d589fd17e1323609684ea9917115c23e4bfb8aaa2fea644c5151671321e0b9817b0a7d05c61b38171061132162aa857099071ea42ab86e2990321144548762986730cc3b14c7f8bb61d8a63ec61f0d851eae3d5851298f705dc1844c798a1631de30086a498eb0e1c1c1847898e7108c214864283bf155c0ef4c718abe170c2c14c6f92d224fc437876298db1a6461541db83b6083c11d4c6b8ac6161a634c085007d319e12081bf047d316662c85a098cb02242104c31983e30c42fe872a98c725dc00a800b00262012630c5150d892586164831f06c920664b08818972b1a6434b889100162e5262fc6970d32245a04dc09b11c1317615f82c911c1077e0ef8572972b224434b86991729316e0cc854498b308340ec823a979f19345e784430e11315e18f830898ab0c8c629c19b06cd31463308b2e989f13d429f4c4d884610a43254c4b871e0e443354c49887213fc29e4c4788f6104423e47398dbe1ce2622c6710b862fa215ac2b506c9310e30986ba89d7115427a851909d53106348817b0d8930fe0ba86c4987b10a421386c098770e1c1c4881498731a4461bc51d0d892f3e326864508722f3a61ac691186718943614c31983e15e41ce872a82a7054c4404c2b919e30aa617c61d0b4130b63968838980f0c7c6034c2b8016005400987c898532fdc3254c278f621d72612c6210d81308e06a80fe9843150c31d86c6983f17c42aa8572983b115427a847a9837192c29b86c69833187c2f88644982f0e9c2e18580982b10cc2104c138ae608ec2a8820d0b41304604c809305ad303e5088644981b1a5c30586ba9033002c40c4c0b8b8e154c4874c098d7a17bc5004917923a245a603cb2d0eb21e041b34b6780162d9a5acc1e516b130161e1861d0b3d300e0f28a6a98031dfc5058bf497ff154c2d8857297fb1fb43cd4bfb83ce15ca5d9c66f17652fe6528864497ef1f844084bf58d222a425f9c55f0b82160a5f8c69117952fbe2cf85a517db0aa43164beb8476090410680510b4a0fcc2a883930ae92fa61e6855f15b6167c154862d045217940e3858297cf038407489b897cb0d440b64bdb863e0b245ed4be38d822f864fd849c94a70afc2ff843d14a52f7e1cc857497bb13d427f87ae97b72eec55d4bd98bde18743224bd78d221fee1b287fb17952f560ce81dd03d22dda5e9c55f0b821ca25e8c7ed101228025e7c61f0e552f362af879f0f62193432585ef0c3a16042cf839307860f7a5e5c6210d85054e0a9889e97931bd43c583c8978f13145794bc58b7a0e6457d4035806a05b20a9c153110923fe00588fe9787171c2d0415382a6227256cc00b15b12e6e4b98ba717352f0628c851d0ec5054e5db8152977f0af403a8272965325841a78ba716512e860058ba0972f115c23d49c59422193248bc0150026002c3f3409b8d721a6435e86170c1e24745d3801501351a4e109862502af0bb44fe86c282a7221c3658b9711060c9444989e30eba1ec437b875f0f7e1d5c3b789c71122223c4208889135622ac44d8bbf10fe039c5e081530a06225c0f2888f1082222415f8917095e130426b8895111a114c2df886105da11f412081091785054e3af86fb0eae1dbc0a98157025204b403a807b0e2227143d7824d0d260c1a5e0c6cb172e220c19289e30eae271c3ae89ab1136039c45587b10dee1d7c3df8bc1112e0794447884111120afc48b84af0982135c44a888d08a616fc43082ed08fa09040b98bc3820e083c1cd805713852f063ab89c70ede22ac505888f108206640c983190e361a4417786c50612146c095810a977f))) (q (q (ReplayFast.packedGroup 6 0x62c06981109733242c4848b57096a33ac46185bf05920f5442983cf10a223f44818d2519fa1d9c48782ed041a168c30e8a8b8d8e284466646378c6e341a47fc4ff1a211f1610682c3159518de545890106aa19cc33d822f0b6a16ec487890d0c6e2fa42af826511f60d54164822f0cfa19ec0b08b570f8a26dc3b38b99107e1e245f5818f110a237c30988ff18e2160417782e703f6040c06e8c9907d204925f5c26506d623ea5ccc16116ae1b1a3e2c8390d8d18de1aa8a8b0b6a243c2dd890d0abe2404339867b04ca23ec0b0890b10a223f4481861d0c4a18dc2cf83c3079a24245ab8d270c2616041c983ab120e12c4229849d0f8a082c4fc89bb0fb220e423c8543189213d40ca819d1a352a2e13288fb06aa2a2c68386730cfa19ec0b0890b059208bc4808851120634b40ca819d1a5e2fac40588391a0a243c5f4890d03d6306c30e85a3041a2e641764d05892218846828bcb0c9e279a697c3c3079a243c663c621198d34b61648cf306d6243c3c183cd17d534ae3638b4105dd34a65e5864f0b2533de31d8bad0d1a1b0a5dec20b13f21f6441c8c209517099447d8a8b0592341a545c853120234a41e983c3121205845ab826511f6242c42888fd12062a2c5de890708a612744fc8d24977b24240b08b5710a634a41e98a8b07862ef24efc1eb13bd2ef613288fb02c2242c42888fd120634944fc849d08a21944362883f0f122ef41b54a8b86aa19cc33d826511f6058448584b1120e2214695876705da08341b185a10c3a33dc363436385fa230c1aa867d04ca23ec0b0890b0abe24341b18a8a9a57099447d816112161e0c405883906d60d94548853b063a1a0c597864c9a530d54484816116ae19cc33e867b04ca23ec485885111fa240c44282fd11860b245f58783107234941b58abd0d8e12c40cd890f0c3a241c452859f01ea2a2a5f5c2c90e861d9c3f782ed1356083448785a50abe24340f58bea9a4b1e0c3ee880b10720dac3638a91032a0674312861f0d1e1d8c5e78bad082614f2677c76b0ece1ecc41c8cee91bf237c1618d249a4f237c16188851a4b0bf44618a871775348e5f98b6f96de1602690c7d90fca282c3c486c70c720daa68fc36b19b21922649c6250572324c3634d1d89fe0e546248a17942e11e268dcd190ec60f24346861f17c5343e3468d0e9a331e5c38886250d8d345e229849c9a2b0ae41b54c29888606741668c290a85344e22d84869a2318845e586c70d1a2f02687c68f0ec50e5e28d8bc1127a0e5c1ef4d0d8bfa1d8a4d7c90b120210f4429864b0d8e1b0c4038813101214545ab8651138e1e244dd82ef06d6040c299885908b626ba682c62110021db437e88390d8e14541778103094933f6310890b12122d5c55e83c5107a20ec3d987ad093a194c2c9436381ba03d445281eb03360d8a67dc68f0d8133e61d687a4975b110c5d64cf7907e20ec3c487b106d614ec3254bff83d62ffa677c49f0ca22a425f3c4f509fe2f9a673c2fd11852dbe01e806c86ab0d5468349c986d627241774a1994320daa1aac1611216099447d82c916de0c741aa8907195222941a988df17772eec4f14ccd887a16fc3254ca98336039c605c36d181328ec1724ad7887a2b5a53bc5ff0c890d565b7831d04ca23ec164816112160d544868c0906a622944ee819b14ed302646f85ff18110d565b7831d04ca23ec164816112160d541a988a503360db43bf8781138e1d6417188ff1356243a1aacb6f1816099435a866106a9302e1328ce708ba0d5644284d5091203d41aa4bbd8336221445284d519912dbe13288fb02c2242c5de890716de1af42f78c09121a339c34c86b89813237c16485bb139a243c5878901087a193440989f3150e278a587c66d09a22c3a5deccef16de2ef4480890d11be2734487866d0b8e1a0426e8884977b1af42f7826511f60b240b0890b087a16fc326880919de1fb44868aff03ce2dfe5b788de95af12dc2a24acd937611ea3ffc5930ffe1db43d98839093a194465241018fde202c3d340fd81fa001c08049df91fe24324a6c50308a611ec24e89bb0f8923fe0ec81e517e6184c46f4285842e2d420b0c16104cb0bec442416184ca1b240b0890f0cda33f20b0ccfb02c216d4683416184ca1b2434088fb0cae05842f786b9063a23fc4868613050a237a47fc31d1a090a16161862119ee0d92132c5ab02c223ec364826519de184c2e085cf11be243c46182c3063a07944f1875d0dee2b32132c1610bde23ec4868265120e0a1418e88ff06a6229407389df118607ac17589bf1299277e2e48ccd121d25362d58aff0ae6302c48048ff850a0c741328907121a05842f788df11fe24163fa89f313bd23fe46f85ab15ae0e6448085d30b8e230c4a6890e850b0994483890d0cfe16ac0b085ef11f61b244828b6f0d72237c34c869711fe10642a782c3031e0dac3c087850fda1ec456b8c09073232a2132cceb0d92058433f82650d720c7448685ab0bde2414461888503d60b8c3ae89bd0af20e4c38a848701ea11741aa86170c1e23fa132c9050cc21a6434b8487083623fa0c1cb7f0eb90586364890519f21af45de8907099a1ad433086570d321a5c43a84870d0223fc1d9841d082e2c5408d8161030603ec1aa8095017e00441328285048a08225deccf9121a23ec5de86c90d7a0c74666890f0b92) (ReplayFast.packedGroup 6 0x121a6c9c65b199136464ab8d8f8ffe261a5f4c5fb17d110ae20b842a9037260422d898a84c70d4c30786bc831b0634276842e827b04f416d8011000e102440d82630635363607c87fc995f32bc3634ccb8a3614646654d8b8ba21602672c5c519c92ca659488ec820317fc0808d829a47157c2cf8bef0806179469143cf809e0f3a6c4c7e1031e146c0884cab8bde32aa6c3c3510d79361633484a29b0707c42ff8d608fff16cc31087fe9b03154410685a49aff159c11185a0887f10fc0ce85449afb10fc2a14d7b8ca224026bcc51b1522194424e4d778102058a6bac6031561284e2fd85010c8a284c35246298c521b0a6b9c5ef0c9135c620c844c959b066c2818acc9a6b1a142fd8d348c6712c4280851b0d0a20ac3ee88390d4a14f43198ca49adf106c1e04d6d8c3a168a6b5c921058623ba6b4c91f058623b26b3c927058623d26b2c925058623ca5f5c5fb17d6358a304c91f0d96260a151c82b0c11098e15182629ac717ec6b04c37986e1c226b0c5530b5a15ca566cacd0a7d18fe342851b0c7e329431d8635104d18fe41b883d139e1f84352863f0a79357e4498897096222526aec387070611fa6adc19d060e070414789c29ab303d4269848e897312e42444d578b3a0f426aac8d111aa12c44694d53800e00441044d5181ce224a5bcc29d16f12d9e19d832f125522c64588b669a9f19f435e4a65942e14f2353c6850bf616e42b6861f0c4a1a9c5328825086e11045058b6b0d892f8e1988cfe8fff0f1425a851b0ffe193c3298be298c325cc305861115b113ce228865118c213ca631c69b0d3e318a6a6c2a3054e075a583c41f160d352e19583089a9311f4696c6530ae1320e21e853c8f1b155464144fd89fa34b236dc4f90a3214f21d1c6db0f1a0e8a6a3c489090e03741c98a729a8b078c0f986df1a87037c1724d4183d615e269fc1af1a7d244606789109a7f069404f4d3d8abe2b6c64b8b8c9a7702a405285429a73116c25e84889a6b16b41324cfd8bf62ac2675c213041e270a65cc6cf099a1a02607ccfd05c9243e1cd847c921b32e441f42f3842e0bcc5e549018d8a289c29f463788b612f433780d309110bce4fe82f28adb303c361423f944a08fa132cbcb0c42303a067c0cf122615b44808ceb1186099447d86850c6e16ac2e685c7121a243c1648bcb0c4217ec60746379a6a18da69bcd2710621aa269ac0cf1226099447d8ceb118634ce1988b108c6f099447d80cf12261a1467588c3121e0cc469388310d4e34cc2af86369a67099447d80cf12261a1467588c30cda0cc4693883f0d8618742d0820d05da0b244e3877f06c9349e3c489f30dfa349c1b241578b4a167c106861d02ad34c607a848e99cf07ac581456d910a15b46734d2f94162f2a5fec57117fa0f7a696c6890d51272e35486a7082613dc3d4456d910a033c48982fb11f60cc42b686730cf60b244e54d2785da08c41714d1b8d0a349c176823105c61d5c4db8a0b1056346a693c6850eca1d9c4e788391a371aa42998b3893970d943c087850eb21ec44ee82e3121a272c0ec820d042e08d4487855f17b32fcc5ec85a08f87271c176456d910a0bec47d80cf12260cc42b6890d0f862c444874903937611e23e1c0cf12262b8451584af09b6135448189068adb033c48985bd03d627743ab875d136e26f44158d1b09aa15b42fd86aa8d47085c3e183d90b2d15b66938393019e244c24384510ada15cc35188148adb033c489864f0ada1a9a693c0cf1a0e244a68dc0cf1226241c1cc8d078bf615e2682c6850d4a284c3d349af8c4226ba46fc8df0a7933f606e8488957317ec0f58ab899e7193c3524beb8fde20ac5584be983d615e45518ca6973316ec0f5823a97232a0c1754b6587562b1c24781d901ba0baa5abc39309191a1e2f986870d4d2cd6312861f0ec52c6e2b2862c963310f42d987a68b4f17242d345f78bee2ac2566cacd0fb529962fd85b91645277e3ac82e2935f2f2c5048598921317ec3dc8b351561240e4848453121614045ab86850d522094415882f04161eec47ec7e114ca11e2413c6a5104e14f246fc7c70939214e2d68621163121462d68b908f73188458d46378bf624321cbc50916bd0d8e4ea8ab086ab0e4c2b841618d76197c2c14111887a150a067c35504ca23ec0b0867b0c6e2e64248890b087a19cc33e8851110a0bf446182c90b7e033c081811513920bbc0ca819d0ed21e7c3d88ccd0c421894487893d1526241c25b8bcd07be0e6448640cf8c6e0d5444282fd118616fc13288fb0592058433d8b9907aa19cc33e890b10a6033c25b890708b6285442c83d10a2a0d8c545861d0b42083417687690dee277c11d40cf8c6e0d5444282fd118616fc13288fb0592237c0b0867b17321244485843d0ce619f44288111031e06540cd819d114a0d4c06787650ed21d643cf87b1199a1884312890f127a2f341f2890d00a22d9459240cf831e221424883d51216214c428890305da0bbc4d5820d0426243c37a87190216031c06480cf072e2a2c30e85a10cca159c42c8391155202140798162872f0f5442985150a662164332845b0b42241c30e847b0f723332088c5bf0592242c21e83d510a223f44818cf306d6243c3bf87830f0a1e1c4e38a0b0e861e745e687e105da26bc48685430426187c598851d00ae0e5a069c4a90946)) (q (ReplayFast.packedGroup 6 0x1a9c52b829d0a92030c04f46a784ae0b641438281038e222a2eac5d51b9232e46ed86a71196234c46b88dd12122362353c2c9197a267c4ac8997131221cc4b689430d4d32f6699895d131a266c1e28cbd113d37ce50586851795376e4958925118a249c2fbc6851796283455c406b9bd237446e182d904ae003c0048a97068e01ac07a84d513ca19943308315063609fc0c385f71baa0a1c1408dbd038e376a6f8c9df0f012c0e46e899b1606267a6edc4d51116175434082fb0dad37560c38a57053a027c05d80d9024917de13f8257068e003c5358b3e80d70d1c0078009152e01ac4348b750cbe2b946f482570626198409a815d0bee1a0c6e888871be23752572c1fb0c2a2b926eacddb1baa1dfc3c08a0b139e2a444c689870bf637aa6f8c06b068e2dd412b83130cc205740078009152e21a409a85f7110e02241578b3f1bb137be16488d49bb30b2444045f7963a211c0ac867d070101ae12b800f00d60b44443834704fe095c6ec828903f60764035800f14ae37940c3829d013e0b4c1578de91ba2376c2fb8ded81ba05b26f5c331156137863428a909bb721ac49d896512aa26544c789850d4f0cc43534dd9801e002454b8dbd0bde01ac13f8a571bca061c14e809f05a6095c16882af1ba2376c6ec8de09bb7376c4914de988b612f40ae4dd99baa1e143d88dd9087a379c3264ddb9bb2376c6f3cdc10b72235a6f2c34702d136f63068dbc9bc7061c5354ddb9bb637626f0c9951bbf263c46a89231bbb0cc46db4dd992ba37644654ddb887a19344098789110e375653f836480d709fc6e182d904ae0d1c035806f050e0a042be81c7039a17546ea888a9bb3255c48c8dd78662342a6eac6610cfe0572445c66b02fe222a6e9c3cf0b51222e2d4845b079d09fe12b800f00122a5c1a382d90112020c00a835b0ad2208c34e818706ba3534155827f0bd901be12b800f00122a5c1a382d903ee2cfc4458089002a15a44118d4d1b8901ae12b800f00122a5c1a3806f03ee2cfc445808900d6005411088231b8b061c04f490986622422037c00900de095c007834705fe0dc41ad8083050e37140624dd1801e002454b83470d361aec6e3c6170c1e00526e2c4190891370e32d867702b936f630a8014978f235446588d30ffe23620aec257001e002454b834705b227946de801510d215a4411869d030e19ac337852b134a29ac0ae8dc3050e07643078b3f02ba0a1c2f78487072619bc3368dc91b8e2f1c24480dd02b2152c36788811b8a373c6e54dc79b920a1c2f7848901ba03d46e388991b9f15e46e6c7f513e62c926e3cdc91b8d36fe6e48dbf1b9a2fae46288d711ba23641988bea9b9b37143428dcb0af21fac3f78a0b10562a4455883311241372e4cb8d33124905760ae848894d70a745354dc99b9216ec2da89969b93235c2d688d89b8f235446988d711b215e45068abc9b8b266c4cf85791aba26aa6e1c257068e0b640078d4d050229ae168835c93cb095c0078009152e0d1c16c8a6b1b8607ec2b18d4d090e0ec400a860d10460a240c389e49b8729ac2438257068e003c00483bd083610741438a57053a0b440b48b0d830e0d72535c257001e002454b834716ea21a4189869b10ea022409a80dd01ea121c1c9841b07622c3414381d903ee2c74443889f14d6232c46b83310b7229c46834a6b94d637062dd85bf12ad29ae5f488988bef227c19882eb14d626dc0ca819d0f0620ac4448841111e220444c82b50bed36fe4ca898f11aa2fa44914dbd874a121a6ddc1c7039e089c44588289b73132426e83ce9b6f0d9451d89dc9657015c59540b382ce05ac059808a9b6b1d641724db3809204926d8c3530c261a6435d4a97868e04ec34f884f152d36be26889a49b5b0b2c15b8bc09b570d641894a538732294a6d4c089050d369e66585929b4b327c55842a3936e0a8a560cac105d5097e1ac825f0629208e34e88229b471a7c09d831696e717ac5b94b4f835e02040b6460788c62d3a2fbc6850bee2ac4354860709ee1d8a6d0c1e903ba1b8a397c1730426068639781a0967b0b642b381f7167923262de88c88d4707ac2a9821705e21d943b487ed0dee1eb435185749b2702e41234d5d8dfa1fd265ec55305fa23742d88cbc985f08346174d578a06039c22984b11665217609d885c99ef19942c04423884633da691c66d1a45294e0f38a5299970e14665413d801a04f225cc45b097133062b48cc09a7b10b421885a29a4b140434286a9104a282c5484c738a363492619cc3d18652e166398b849937357464d46a38b6e1a8a654c32f1951294e2df8a5297d30cc45f44b3588522cd25d6c423175933ae0228cea9a3b12dc68e401d81d200725b5c42716d52f062138bc09997109c6654ab98b6a2ae21d1c3830745335e1a38cd6990322bc6404829868620a20c2c849030921a616c88688f7316b43dc4c8d8b8634f234ac695191904f634f813c94ab16bc52a45a78cda169a660c2d9198113ae34784ea982f157c60b493d808e24f204bc093012d2f1e2678d92974319bc5e348eb91d62e8256cc97315b101360268d5698c71a7463143bb809e0eea1e9c04f07a50f4602783d0888f020c2234d9f8b6a0b2411d4d9d8e8a0b8a6cdc7490475366640a87ea9b2f1fac2ba490392061e6a6cac25b0635122e1d5848a8dff1bfc176435586aa) (ReplayFast.packedGroup 6 0x5b406e817f11ba266c5818b250cda16843ae85c7137a2bfc4ae4311801e002454b80c31b8e095c1a3827f04f60a04484899b167e23740ec89a100d6260c2f780110cae1a0c6318419062205b406e80ff07d6113c36b811f01ba23744cd85bb0d022c0c2e38dcf07322572227c4db0a910fae28a8b2510661b12188c34704fe01ac0078009152e030c6e3825704f60a041f58311026a2cfc46e892b038e24244cd85ef02b2227c0c782c90b76003c59b809f055a1874322881308431e241b543eb801200440b4816b023603fa13dc009068e003c54b825704fe24240618dc70bde09ec1f588dd059e04d41898a5702d10fae157899b0b76095c16c81eb084208ec1f5820d0fde075c40585671402267a210c1eb0e7e1d044e387ed0ae615440eb829f841a0bb2061c347001e002454b825704fe2424144828703b207dc1578b0d133623740618547133d030e1a3827f04ae0a2458689a1001e002454b806b050e07340e382d9002219b406185c70b42169414f83cd08ce19ac14ec69d0c59030e58689a10cda0d1c13f8257051207dc46e800f050e0b440048a971212266c0e681c7113e1084061844f05ae06b426d829f053a05b42d48b7501ba0f3c3308683164a2d063ab8b3d938e282c1778b410d8910861a3827f04ae003c0048a97121201ac1df8287084200544348de310452c7e14f862c961b0d1c12b800f04fe0a1c168869b05b20c5414e8b0d0635288e2628b9293af31d407086de8bab1e0c4058c1b06d5151e5678a2313550fae11d8573041a15440eb4371850e0a042f781d90c9a090421989d680df0384376406b80d637444d0825704fe0d1c2ea82870bde003c0048a9705b201bc29585670a8e075c0ec83eb06e201ac4848999108e24a41ad81af02da2b9607a889c941b1d646f68b248bab0b6412b806f0ace151c0eb81d90a5609fc1b88dd100d60d1c0078009152e242416885d5133224a41218847866216ec67f87810fda273c56845d59ba201ac4d0454780de14ac13f83711ba201ac1a3800f00122a5c12b8909038e0a0415782d1134226646ee892887d7374403589a1068e003c0048a9704ae09fc4848b750d0601bc295837100d626641f582d112520cc465143eb868e2dd40078009152e095c330886900de14ac42380f507d509fe0078009152e0d1c044827f10d114ae1118b3c86e301ac46d406f80d6095c0078009152e0d1c03788690626022409a837111b60b3e0078b3f05a60b3a1f6c287050217bc0ec857287d701ac181437184ae0d1c0378b750cbe003c0048a9710d22b943308dd100d626644ce89a10b620dc4246884707260b445f4892886e301ac07a815d845e0c0a037c27f1ba201bc1b88347001e002454b8257121201ac0ae828103b205b406e88db133226744d08dcd1ac505760ae800f04ae374403582d10da50dc613f8347001e2cfc1698a57053a37146f2415d84fe0d1c0078a1d00de37940c3815d16f22cfa0aec27f068e003c0048a9704ae2424035815d153e236a0aec27f068e28740078009152e095c484806b02ba090e4cc85fb134105761a38a1d02ba0d1c1ad830301ea2cda037c347001e002454b825704fe24240358a5700de0a1c14085ef03b22c7c0aec9a117d637244ce80bb8d0a2f2c132883705921fb46b1892480d70b6412b800f00122a5c1a38dc31ba237a403584d102ba19943308315063609fc0c38909048617540ec81c701760a1c2f7880d07d605642478393141a1a041b883ed0a56151c6df4a0d9b8601ac00782d91ba2095c1a384d102ba198418a866504fe090c2ea81c71bd20c6c0c380bb050e20341f583750dae06b417f480d8b8e20342d043eb801e002454b82d91ba237a403584d102ba198412b8347062a0c6c0c3827f1212199412185d503b202ec14386a707d637642958549170e235446988d711ba23646f08a0d1ac52e1e03584d1001e002454b82d91ba237a40ae866104ae0d1c18a831b030e09fc4848665048617540ec80bb050e1a9c1f58dd90a56152402885ef1b9207640b680dd196626344c48685170e2f2a659ccb30d0a2e1c6f08bcb13212e1e41f89f30e922e1c6ed4dd99b9202f46ec4cb3932a266c4cf8abd141a2ffa1f5c34700d613440ae82d904ae198418a827f0d4e003c6f4831b030e02ec14385ef0baa071c0ec8dc30cca090c0048a97121211446e889e50866106400a85e507d60fcc2d485ab1bb2111c6594d9994163782659c0d9151e32ca581c92b05922c0a659c1d9196636644ca898d133e146c3108cae9b331a146fa89871312358c2a98d989beb225c3428a91107e20ec4f987b102da03743d38ddb964a265a659c8d511a6237446c851b1965376621985ef06b635646ed8dd9160632e43268813197b1e245f14cb991ae34d446c43eb87d616841e940bb89a2295c14e809f0176030c35389e587ee0fc42e383d28bab0d1c03584d102ba199416c82570cc20c5413f82430636061c6f4800f0502353452b82d1013e02ec2ea46a7890a05b22eac0d9151e0bfa121c25705b207dc59f824303ad01ae12b834705b2003c03584cd13ca19943308315063609fc0c385d503ee2cfc1698d4d013d17561a3800f00122a5c12b82d900d613344f28661062a09fc48486651bd237446e186a70ba924260fd8dbd05111a9e16c8257062a0c6c0c3800f0a56)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe2167c4391a2109fe6c187ef101616b42ff82c3140104762b3852b0cda088c2e485a105f2034447c892b05860cb416c8d0903b2075c660825d0c590346336856705b21a6c335834b0d360b640bf80d0820b135c26083ce81a3198435d40bf8b8e2e32031c0bf00c503165e88d6081770024008811501fd018e05d8403018601ac1a3800f00122a5c12b827f1212004406882d1167e0a1c14085ef08320764315811d06b606bc062816d01ba03fc03181051b920b3c4cb82e71be61d5a167cb250eae1d744e389bd135615e44bf839912b1047612b834704fe003c1688281038e02ec143841900d6002400882ad105234fc062816d023a03fa082c8d711a2236434285531ac21fac3fa87ef102a27cc41586a508da0b9a068c0c3068e003c0048a9704ae09fc48480d1020a0c4452b83bf059e04d40b443bf801e0d1c13f8009152e095c48480c301a20d1c2354311967e11aa082c0d101861a841a3800f00122a5c12b827f12120c4c09a82cf07d61b4414040d181860d1c0078009152e095c13f890901a2041422382c91a6a372a115c36b0a761932068c347001e002454b825704fe242406180d1050e17bc11588470662265c10b8d9d1b3d08ae1178dc9124a249c6b08553042e333c3f540d1868e003c0048a9704ae09fc48480c3055e034449289270bf6339a068c0c3068e003c13f8009152e095c484822f1b9234cc1df85fb132d02ee05d8257068e003c0048a97002a208c09a831081770d1c13f8257001e002454b8015104604d416780c3121208ac05d88d7118a0b44068828111b207644fa40bb868e09fc12b800f00122a5c00a8823026a0b3c11588691212041405d4869868e003c0048a9704ae09fc4848dc90b7603444924105868e076414082d103d6249205dc22b0bde0d1c0078009152e030c12b827f1212041405f80bb124d04160078009152e00542f7834704fe095c43485d9018601ac48482d101a204141ad49f59ac61a1469787ea820b04144cb837193561a146784105835e27d46b083ed0af225fc4a188730c9e0e741cc8959141a1d04404883706e21b1444d8dad020a26424fac7f513e61fac6f98ded1bb508ae0078009152e00541a3827f04ae208c09a82cf1212030c11580bf06be11ae350846b0da307645f5446b84ae0a041f5c2af197108ae0078009152e00541a3827f04ae208c09a82cf10d215a416c80bf07d608aa223c1eb132d0efe1af83be87d70d1c13f8257001e002454b8015104604d41678909017e3724061835f0bde07641dfc0bb108e265a115c1d71a9a08aa05fc0d10ace030c1a3800f00122a5c12b827f12120b641df80bf03b207ac492833107d502fe1df80c3017e0cc417182d7936e1e0c5f141218eba26dc4de882b15a102fe1df80d1068e003c0048a9704ae09fc4848925017e0abc1408121125102fe1a3800f00122a5c12b827f1212034449283bf0b7614ac2b382d91252048414081d7041a0a6c5a882d701ba02fc0b64121838e03443368120877f03442958347001e002454b825704fe242406188c50a5606f441a83be87d70a040eb82af041a286a1dfc3310d0a0d8c55888251062271c505878913e60bbc17686c3187e0d9417282e301920a64166802503090d661988d2484f71a144fa8be2820b018c22340d184fe0d1c004806b0a560d6400880d104f6236a068c6d104ae09fc1a3800f00122a5c484806b01860b4414083eb0d0a14b41ac81d9050e17bc1df81bd05ce26644c0894710ee25c43ab875f0eba26dc2dd8a0b137a20ac63c8c1f1a0e1a9423583a109f605a461887af024e1f4c37680d1020e04142258b38877f09fc1a3800900d60d641df46d184fe0d1c1ac8dec87d7030c3428359001e01ac004801104ae0d1c13f82d101861a840b680ff050e29ac20c8a9d07d61b4254ec38117060d6a535c359001e01ac004801104ae0d1c13f82d1152e030c0b680ff01ba14ac14385ef1b76159c484801510d217941ad811d018a112450988db1302264c28086a5106227cc5928998942719b45e146f1906e1b0a1acc347001e002454b825705a214ac13f890900d636ec06181b1035634fc1ac82ad16ea21a430e8683081a225c440828103b20a1c2f788411132224c44485bb0a02284c35288251056282c3f78c1f1b5a1b021f5c009077f004413dc16d05f603fa090c27f00d607340fb8347001e002454b8257121209ec6b783bf0b8e16842d285e5079a005420c82ff09ba2794090811d02d90efe13f806b0186076413d85ef077e0d1c423891f12321a1457f87f50fde27cc4158b250d4a03742808a9d02d90efe42388868623095c13f8347050e003c0048a9714d621a213dc257001e09fc1a3828705a207dc60882af00d6002454b8909039a07640618a6b16ea21a4342869d163e16842e383bf0b5617ec6518331123e246457f87ef1016305432640c3801e002454b80c31b8e268413d82fb113d09ee0078009152e030c6e38257068e09fc13d8b3f11ba24244cd85ef12560b241888ce7133d0c461a382d904ae0c441f5800f00122a5c0618dc704fe09ec14081cd038e076459f890900d626844c185ef02fe19b40c788dd12560b244cd85a10b8e25743788afe8a8f040c17743eb868e0b6412b831104fe09ec14081cd038e076459f800f00122a5c0618dc71342242403589830bde) (ReplayFast.packedGroup 6 0x15926f6c5c709921a026f4c119149d379630e85649bc703cc6eec0ed0ff9373e24885011302206c25f8dce9bb7161c30a860d157e2b626ecc60f1966004c00588029ab7356c25884b712a5356e4bc84b512a129760ca8d5a8acb0b2466643f589920f3429485a30b4a043c08c85650ace29741fa83f30c5a0ea404a844c9bab17242e983d09ba31a5c34c8d6a9b9f14246e6c48901ea22f26e5c19b180d35b610683c31ad928fe18e832d063e23dc51f89109b8f03b43f34a7f94fe221a6e2c0e11b4136360788d8c9b87183c56c4dbd9b7a0ca419888fa9b7b370c49548a59b7a0cbc18f88a49b870c7c4894dbf923e0cc44c14907923e0c7c4834dbd91f60c9c4534dbb8bde180c2c181ff11ed367e6b5858497fb17bc5fe4d9d83b22aea6c9c39314dd364630b8cb30026002c3e64d6f801608126b5c3b7076235a62058013002a0e2a6b3c12105c535961d6848e9ac70c7c4614d4d8c1e30aa69fc0dd0726123a69ecd7317e534d60e382289a130d4c51e4d058c22245a67bcb15185533c606e8d388b5f33c446585af11b133c62de85b112b133be0818a1496b32d1c5ac88c099b315ec35a4ccf8cca17bc2c14cb9875633dc6d74b7986a61aec5fd84870c2e0ef204ec45b16f1018e04e8062996702746e34cad813a36f2650c09d1ba9030e04e80c280d702740354c5b813a34fa005c09d0015004e04e8012974f02745d34865813a219258ec09d16390b4604e82d0905302744144015813a00520d3c09d034d29e604e8a7886b702741ad409f813a027a4e0c9c105c5314e4cf8331124d306e15b893c982b29f4495833911c10ece07c83b3091d2d9e5b388bf0662229a608c34b14392fee243803b09112fe6243848914da2fea5f5c9bd0ae12fa62f8876297a3157c6068bee97870d245354b938b92170446b4b878b92171c46544ef89de19aa3adc75b05c52e0e1948ca296f312ec4d24b3f8d2e1a6456c4b0d8b7615ca568c31d063e0cb448888f7153b1a6c6214a9b933a262c4ad8adb13312a5e4c3861311dd103e29f840f0a8529ae34d86ba94af263469c89828da30c74198831f0da22682528c31f06cd293628d8cee947329443214a1b920a0daa506c7ed1b0528062218c5a93eb0cdc172477b8ef60cfa4b9c6ed0f2d25ae2d68570919f10f42d985011a092246161896a813b22444b9809d05fa233a4e8c1bf13851ab630086ac813b02744b9496f810a05aa1fec6010a221ab20a7c21710a1052e0a7814b0a7d02761fe809d12dd120e67889aa87fb0ff4241497785922f5a411c8390ba90276411822f0cf602724b5c6031959259e1cc85fb08f22a6c35248239046120a48ec1cf045124261968bba920b33643254823859208bc1fe896f013a17044b58db7063a0cc418f89770da3287448843fd85920ff42da8b11191e188469989ab063a24444bb8c630ece33b441c85d512cd1a9e0f282ea8c570cbc629446b9522193c17384770ae910c6052819500b21c0c37a442d833a1c4213bc277063510660f283bf86723282178c2bb08310276216809d086219b42cf8d3d0ace08a2167c1eb0479074e06482f0823b0d944e88ab0812f07ac5508bfe80cb04741df8065012e0be448e409785f2249c310869b069633b449189151236215403188e103a6025c235840d0d7618444928d8306221fac16282b31416344204bc9270c42245448d885506961a6c16c856904c2208c18a8135012e0d742f6828d1a9a17bc30581d9124a35842d683110fd604041628a0b059d120e48e82fb112101961df811d00c911261618419865a0d92032c06503a70d2c34d86730d71019634d834b0d761a6c1a58ced00ca0bf444840ff83f207dc30c4097855618ba032c2d90d360d2c1af80ff08d6098418a8823026a15a4335840900c6002400885ef0c1601942338d6f03a60d7404a8d4d1ae2076420c89050ba62934262809688330d7c4798d6503ab0cb468441d386be00240e9406586be03fc235860b04c20d2c411813505b21a6c18a85690cd6102403180090d7201940e9c08b012a0d72032c45b07a6074c6b8844900ca03042e984d10d4e0fca0e9c45b07a6018c1af80090da20ef435384830ba60fd417e8065037503fe031834b0d360b6420086b90d921aec2f78611083e106c20c86d10cd6074c0e681d5062a0c6c09a8aa901fe19f424340ff86be03fc1e889050c56128c264889881ff003c00480110ba6293407f816d0376295c6c9490586be24142d6862112120b0c6b488e714aa1fbc40588f1087a1e9a484c5ad0c8a20243f6831111da2954473490591ea359c4bf899112b207c457f88698b7210f451c4847908e23ba368c35f05fa19ec33e809708b60f4c1f7862b11361b441618d6b11e2211e3ff88e68da3188418888828c57265c6c8898e812f0b64004801101fe119c0b6816b012e06ec5548a03017212941fb83d088d7018c1a5869b05b20024008801502760c6c05981d513ee0bf407f43eb920a360a1dfc11d12ee267c03183bf068624ac47c82c30c420c444cd856303f2173c2c185850836186c660820d15950c462ff8310877f25dc03188f9023a267c1df8563133609fc1f543bf92ee018c16c83bf133607e42e785830b0a106c30d826116e6208c6a6813505f20d721dfc3bf07d70be449543bf823a267c4bb806304fe23e2188cd830b5a)) (q (ReplayFast.packedGroup 6 0x211e34882ed1b021c4a0e3c5a50b3e071c64b4361895e0c0426484dd1b7219dc33e867f06c2248448f851b1232231442a891512361f2c493846b1a1224923e5c3c51356325468b436186c22344469845306b223745e3846b17760d2c1a980cf16b21a44593855102ad16be32f868302ad0d861b089790c5223b42d787cb068e28723e5cdbf1306349c41f8de08b5f033c4838bf51a4e20fa1b0c36108d616bc3e5885b125a253c1ac8bd5150e25723e5c847063a244c7208d270f95244e47e8de514a638f45f58e19068e244a71ec34b06a6033c42688e917a937964b4886f19022f541a580ce908f23f44238bbb1295211e47e851b108e2eec43d89751a1123f628d850111fa3782684c5bd16d21d9441b82ed1cee1b1a5f5ca7d1a4a294c47c4bbb8d72197c34b8bee926b1ef43278bea908f25a44378c8117aa28740674629865a2eea2d7c96310ce24dc4a989870b7a2da43b2880905da08346f285a288d7157c64c85a50012071c49a43618c52146c4238d0912b2255c4d58e71042e16bc0f587670e7e1d5c3ec87eb047620e44ee846b06c214fa684c51b197e21cc4a1896d13ae2f54543cc11019d211e28d8847197e39c442d892d129e1dfc1ac82f117aa257447380cf147b184c6fb484790e6250c4b689d717aa033c1a5869b147a211c5438bba8c5326244b18867126e254c31489ab0b6e1d944e3876716d21dfc41c89871c7a34243418bca9cf70a6410f4277826e036c0b1866104ed39e617682ef020e33aa73bc61d041a168a73ac0630ff92c161d0857484730e641ef83e30a6e14c41b58239160939ce042816c9ce3271c4d54e1388c6384a737c025037e03aa634c3af040631a2736c4b1130139ae3fb8a0b0b2a193c6124e6980ce0eac2e883f29ccf03dc3fe4847908e23d2543c31d143a2a1a4e0c64f138139962588a0e998b11746624e63933625a4437893f1cb622e2730c5ef14d5397e0f58bda9c7308345cc4e1d9be20d9a708c0f51ca132064cd8359130d300e28d8d5b1c3a300c22983991c2238e4164843d1a3a1e6c3ed880914ca0f9c6498543183213d469d81951901397607a835310ea388272dc32f072e20c4729c78913e6394a72bc32d03ca0b841784e55933e395472b4e598c3a1b1a72bc831072d39564f9878910e6250c4b68e52831b063418b4e53865e394c6a1cd431c55394e15a8e2d06cd390e20785170ec50af615e8e429ca30d4c43a86ba97ef0c7c3c489f30eee2fdc1b34e4f8a6a0d9a5eac31f17ea20fc3c489f314a20ad466d8bd51575313e28c8c4e9c9b1cb43b94a3b947629424a6c0e71299387670e897c9c970cbc45a4e4986ce0d9405582b10341327e0798c9e9a0300940754c9f81da005a40bc38f102d1bc632786bf0b29189e2ac86270e261bc2593cd011575275e4cf8c531a4918a64338963126e254c4c6898906621a142808b5f104a20c4415882f14161e243dd87e10c52336c21f8c9f0e121bd40ee81e91b42275c22b8b269bef1a6c6fb4e47917a13544594e45931613544bc4bbb85762eea721cd3b048139061c28387126e146c24e40a5814a068271fc6571c4138f617888ee96ab003409b8b55013d38ee3098c6a96971a445a54e399152211445788b3115a2da445c4e359c6a0bc419788a29c6f0aec4784e3586ca0d9c15d819b114538ce28180e7169938c60a283089c5f03240754d7d833235f2716c191032e1bd2715cda105c538a61a48c429c4f2f2468bc51b1a2d2f262128bc89c4b185c5354e239416082c1c28d79126d388636c86b898f726345fa891297ef2aec596836503d231ea5b4c3990fda26ec0f58b6897ab2f545964be7866223725e2ca5d06c9021e043816c96d315d45828bc50aaa155c5f34b0587321fb44dd8b6915f10da60ca853e8647264c281892903361b6416485bf160a2fdc3f285ef0f120da418e8335064626844888d998d361ada4e2c999132624a436c843d0b7227142fd8deb1b3220924e2c999134238841a9834b11ee244416185ff138a2fd2710c9a10d722e6c35e86610d2e210c30c4e1f8fba2c125c8c1eb07322e42601c953180622b270ec987180622e270dc8d311a22284601c51b180528ee51d8aba91fb114c41b883d13761ecc47e4d238b82348a70cc31f0d2226344a5887b12ea260c5fa883f0f1227cc3bb8a5106ca2cb455d80e101d2297270bc0ed01e6201262ac0ed01e61f8a603c0ed01e6203a600cc0118a9300e2298e1086430c7419088bd0336039c60389111c2a26841a488f70576300a70ac68516850c8670a89a106a60d2c47b891103ca0c8270ac877128e25c464f81e503d223dc70a83471221327e34283310a02327c3544e158d0a0cc428086a9106227cc3c488250ede294455d8b2d06ca31ee0708a5c86432aec51d83208e4f31ec3934e13826e036a708c0e71599383e1a78a3c9bff002c00a8dfe835317bc3098c5d0c99016e079805b035204923d2c3b70f490f9649e83e49c1b181403d82729c170ca44884e09876e381e10185869c0b185c5ca4a3f866228fc4d043a987522b62634c0f318d11ca60ff87289c0718543068ad89c0312fc54a4dff8026200a6fec2b906c937ee2848d3901ea229a2b2c7b10ac937e60058013002a1f326fbc3490d6d37d611482a105360a9c66b808504060a026f9c2c90b7e1bdc3d8823b185e) (ReplayFast.packedGroup 6 0x23bc4c380630cee07ac3f182c90b760064582438388ce1654212867707051ed61768d171ada1b1a33bc69b069603b416d813719aa0c6c12a867702cd1096212842912c6345c3bec9fb0d8d165664a8866870716543be81eb0b7600741c183891c46365a3bec063197e1f32386c19d1cf116560318cbf0fc5119e3148b5911c6213447488f311de007622982c90b7635e46398743136e1d9c5cc8b31164a269c109820f003a34ec5bb411786460c840218629069615ac08b84b1152e29aa08bc34b0d36310c08b41cf85b604dc6ca8012822f0d2c31488e311d223bc1648acd11ea19b42af8db91226239c3bf836b031e06540ce8117039e08fe0768b3a839f19b434d834b0f6a0b64068866b1426119c0e789b2822f0064079805f1cf204940818a4c808718a41a5870d047e12dc2ca82c9008612dc566811705921a6c1a58063129a1df46278dc703d616ec00c8d810fea20fc36286c70b2e193c34787810aea0dac1c1839d032a067459a477d8592018c25b894d12ae1e546e081eb003203cc5f58d81031e20fc1b585970f01165634d8b5911e6239c55488f5031a040c2dd82ef0eca1d9c41c8596847f1c341a5859506961a6c248856505922b3408b8bfd0087010c020804510de16ec11f411780c6253434d834b12da253c08b877c97fb2b341a5869b09221594031894d17fa32fc6e3c38d0faa171c6f4818c997f1a6c1a586bb12de185c307813b0015313e031894d0d360d2c3e68997022f03cc0c6811717d52ff61648063129a255c3ca8dc1125a07ac0798d7918922fac0c7853f189e0dac3c087590fda32fa5f5c085069605b22b2c3d51b820b242b28a8b80860104022823e8acb1594264819d032a0f546e0843d192624f41648a8b0c3e2fac70c842d09fe13d45ee86bb18de0e0c1c48bfc8b2b1244314869b16b223cc6e388e70b2a23d40c6810300960b241778d851c371da410686f71731371e31488e9109a238c2de839916d21e043b2879b0fb620dc4d582ef05da1b14109868d07c62f7421684c88e1b18a46e384b71c261c326e3c34b0d36310c6e34acd959a26aa70ccbeb1bc9384e34d834b1885379616485bf099210f46418a8b032a067464987d90fb6187c18c89c713761c6c1778c9b01c2042a6e3c66f0c5236e4386c8e7188a1c3447a8acd05d936e6164862911d2213447185650b7e1324545843d11ea06540ce86250c3e17043888bcd17ba1f7c6414da78b762da41cc843d0f3620241f3864b07be015c31286211279361633785c707e92c166c087f5107e307c36286c70b2e193c34786250f0215d41b5839d160936062dd82c90f1210c41b5853b1925165e3f687590d8a193c2cb82e688630b243c4874906d610c45984d798fb21f943ed8a0b0f121fb436286c706d61a3c312819d186206543844d3788ae2cca5fbc6910d8a2fdc41f4321864224a25c7c217171d32fe0f58b2501c203a423b878d0ae931a60cd898117ff0cbc0738bbb98120d9a5c8c68d0d7e369a582c42d0f5d2b7e3488a8683db07b45824acd8ece20e41b043e5938e0f92557c669155e0bba1f2c54716b90b1e299853106d60b1c11b83e4922712c428d89c70416282c1768d17159a1b1a190c8db0642244c4c043218642236a554c5b11356154c3b287590fda2c942cbc4750ae9165610b85b11356154c3b287690ece1fb43d6883917fe15d42cb859506c2176c1ce8cca831b2d745348aa90cd206324b7c0f312dd2b361068ade86430c844c04a1980be31a2507c65d1b0925360768bba86c318843634323864613544c9832309aa24a419184d511b60c8c26a84bf09a60d842348e4712b6262c257819b0a3613261648a1902210c8e1b08323124622dc4a684af09ba36e44bd84c9130a114c4aa88d512f60cbc07382e517221d5c4c789c708d626ac4c8494d93260c8e1b084af0646229c49484c909ba36e4490851b1232247c4628e3301ce25343e083c513e6249c592846b12490f5e3dd87dd19050c8e1b084af0646236c2648e1a86470d841eb832293ab0cd44ea43d79b72137426484af159a066c507893312be25e44a8851b197e25fc235897d0b7a2e743bf87810f0e271c1058a0b0fda1f844d38a911af235f42a18e790c9e0f5c0f68574973b066c5ce4a0f8c561e043c387590fc2283c28d8e4b1807039c1724acd9b72137426484af1c8e22d4456851b197e22ec2358acc885b06542164acd915a22e42de8c03116927564ea8b5e86470d842578971128e260445e819b0646262c28d84531cca1f643f289c70f122b344d3836b01ca0b1c73c432386c222f44c084af098e0c8c4ad4b85887a2e121b0cd3706c135767108c0d0cc21a646b5848c9a6f13541804d09806e0ef2663c59f0b46154410685711aba0bb2235c66d0b8211aa64bc31f1a4d32560218a4d15a52fae21482c9151515964d586210aca1da25eac0f31b8d2eee16d810f1c252c9e4f188e092e725cc1e44913934210d634283310a0234da1f1c43f190e24f41f183df046e10d41b58d0f0a6e1b12190c32112252a1e488869b1c41244e31488f70db22e6a33bc18106b90d861b089231226132426e8db90cee19f433f898512f6114c4aa88d5150e264423585af131e2c9c4ca86b9063a0d4c71b8db6964f1a1419881571a4e154432a4a87878a16dc663491386c2264a483c13b02cd))) (q (q (ReplayFast.packedGroup 6 0x389a1f6c9010a7e193c32886910fb21f943ed8d21019e282c3c489bb0fda1b1c224836706d611ec460863505be15cc0face1311ad016e42488c702221f643f287db1a42271c50587890fda0bbc36386c508920d9c1b581030c9e194434788c1063a358c15782cd1a3a018c33b8b350f9205bc0028e13010a016c04f88d704aa0fb202fc01d11a20c8442488c7119a0c8c31086c7107e20dc41e883b0f1227cc37e87ed0f661f843d6844905de0bb44608103043a086c1a9805f032a067421686f50f2e1c6439b870d03ea234c000866f086907d62588d171892163c68787128003042c1e3800101c2214c0fa82e68e1b114c22b810a8acb212446686f50e3214bc0c2810b01d22d32297c0e1172d10d6310858b07aa10f42d983d1178e32bc62884a880bf112446083530b160d9c6b18e6100c619dc3e480f31c26021446b8dc90aa629546b08571119607641c9805f007d0fd64e3881505da087468742c7907e063637e82ee8087240429f8651142d0076190801d008604fc431893312be396c4c1413f83362ffa021c19b00862e743bf87811ce21d644bf82c9065e278c6db8e1d11da25f40ec8bd280970e6425b83d71af611e2021c19b065e32a470e82310dfd00d60c3813e803b0c841918035116600740218435117d010e28a851b116a19bc30388a9108a18a4451846711760b2402188b9058e22b42e38b5d07ca012c39f8e3907e9010e3098bf3040607ec3e7401d806a0c8419188b3115222bc422843517ee18a445f80cf11461a6c1a48043116a12c462188b9103e0072021c8b30c52228c45788a9108a2fdc0678435117e0d2434d8acd117619b41648491188622e402188ad0b8e0634081804b05de386c1fa4043896e159201ac323006a010c4c186850e1a2ce46f086c312f214544c1868512be24cc4318dbf1a6632f44bf87a3106237ac5af85db0a5e141429989cb06ce1bfc3c5877f04260f2c1f28bc112a218c4595470d930632f441f4043806a0c843868042809f013c4d5470d8a3610d44c684350a36147421383230e190b1e28d851d084e12dc1cc85bd0de21e043b2879b0fb620dc17782ed04260b1a386c2c908ce1b5c337894b10f6267c515899b1bda208c4ae4043806a010c19044c98d220bb44fe86c488cb0b6c23243e3997a20fc59c404386461b5c56682c900860f8c5158c8103d636dc198894b10f625d44c684b100390f8e4eb898880872b34248866f00860f8c6f682c91b822a2c6e082c909921dfc3c0878514161ec459c8c4d1296266c4ae86f1896e2da2264c2c917c60dac4a58975133625740ca882287c7267c629899701a31a1465140438cde12445668a2b15e6267c4b6887312b2140425b8de4806b0c843e6804306420c8c01a85150a3625e44a6866f08ce25fc3ea897d0c5223b40318c07101e03444a883cd0b8e0f8c25140d18b760b2421e80850de100d6021832112be24cc431832305922b344bf885b12f200d44be81eb0b7618a447680630cee301c407801901a2017c26487650ed2271c3b387ed0dee1ec43bf883918e6307c5cc824106d61b1429d8213014e06543478d0d0c99132617782ed0206041c107812501d6063c5408b2481a325e4164895f1266218c6ad895118e613243b381950e1900d6336834b0706157c2e0803501a216841068acb1c2623b2068c0d11212203c33b88ec90b72b344bf82c91266218c4a687d512fa18a44768063180e203c00c8beb031e27241b5877f0f02271c3ac82ed164a083c71747d58cda157c2e08c4512a2384c47681e505e237cc3c242a5854a0a1a378c34b134d013e3b388390ed21eb410b85b50de22f2a021c0430642013c3e6c0cf0d22325c223c83f08631b0c18f86910c5225845ed86930c3e1dfc0ee81e9138e1dbc61d8ad305de0c2418380cd17510f8e3328c98858f0b1c1f1404f8c52146c28e8519084e0c8c164804f10ce24dc47780630cee31543f180191c26261c0f585bb1046254c02f894f0592208c2dd81eb05de0bb40818213024a10c40c787f506d630c43c087170eb2042c0708b24809f119c34d834b0c52145419083230cde25343e68447009e0f340c685c70473128c08c8665149e002464c404f859218a428e8519084e3704027895711ce216c49681eb129e25340318795125a216c489404f88ce0b2428d851d0a32109c28a84b7087a013c3b28769138e1d9c3cf877f107217541b586250c3e067449e83df04720e54637404f887a2534164869b069618a456982ef155e040c252804f0faa018c62580f3010a269e0b689638d360d2c0c7836b0f0a32ac35d47d5896e23cc4718da6888f253423382c90c52146c28e8519084e372447a899710e6250c22380630faa208c489894f8eca1da44e387670fda1bdc3bf88390baa30c45988625014e1c22489c01905921a6c1a5851d0a32109c17682130862204c5978bce904712dc6d347cd8cde0b2428a87cd0b823114235817f0ed2271c3bf836b0a6e384c29a88e70b7e2f320bfc5c10abe19bc34d834b05da2abc10685a101a205fc1c68581007a2fca3e6ce1311e9119e16489ab0c4216d43b3882280870c8402180cf0d221b1464b883e884b13d459a40358b82157c07983af00be29bc4f285851ae2030401a4383879e11aa08bc3951a1d010e19083230c52010c08b8383096212dc4b18867126e) (ReplayFast.packedGroup 6 0x140c46283210646008c49084b11c6608e41eb805e80470c8400088c5159a249c336801d123e039c42b802303aa24646228d85124a0834592885f05d9007600088a7064200041918117003a07d44908239923e12c402d8109118a215448a8acd124e19b40ea89190b8e00a43ab87d90fd608e42a8855f124a07ac2dd8b250aea11dc29e84430a5108e62e3866d08a612c411c820d05da1dac3b387b31072345c60286c68473171c3368a130b4a18741e18be10d8d07d600083230642045c00e866f03aa246442b88c5159a249c2e38c45079a3614492820d0b760bb4264876911f61bdc1678b9900a2317465f8a4e83ab247c25b83d5118a215448a891b159a10f449381a9124a17042af846b078605fc3b4883b05da30bc36341a9887a16fc25b86f107321d943cd87db106e0f9c1778c8318921b1c02b81730849045e46285150a3624843378607009e045c49389190b8e075208bc91f096e0f5428d89210a2a231442a89151236013c21e892700fa24942e0846b078605fc3b4883b022d05fe2df879f0f620f7c0d48d92822f157c2e0866f05da05fc10688fb1696168203ec43d0b7e12dc28d851d0de20e64411879b07be0b2c60d401d8642000448f88c50046248400e805f8962016c084891910aa245456689270b8e00a43ec8543081e110c238883f107a1bf43d982ed1a2e084c5e4405b949a0bba014c4b1138e082c50587b4803b12c43e5801d0cda249a011c0010642231448f866f003a246442b8acd124e31146c28925041a07ac2dd82ed0eca1da43b587670dee1f8441c823b0b2e308200ec4b710aa245448d8acd0b7e044449387d90fb6271c50586f105da1b1c492820d0c3a17044ff4001803a234409f801d11a2000446e85010d0a0cc43548825106220ac4e38a0b0f1227cc3dd82ef05da2ce4361836719b60b8c14c819d0a6a06fc2b24001803a228419083230046145428d88d30cde181c28e88d100b614d429985370052232c0fa85330a6a236400087650ed2271c3b389bb0f5a1dfc41c844917962fc4460864f0ca2033c23c8e1311ae37241ce8b90800314cc29a819d0a36147442488cd05de0bb410e821b085a1bd42b287970e321cdc3db87c10fee1e244f98449000100a60ce88d10cde017c01487650ed2271c3ac89bb0f3e1dfc22488c100fa0f0c08b85b91701045e46b8b930abe384c30980cf1b3a160a03ec3d50cde234469184a311ae11444d640298cde212446388cd05de0bb4081820d094a129c1e1866508a2045c46b807d02fe20fc41b80cf1ac61e244f9877713761a4455d83650a5e11e40148a5c822f16e41cc890307bd017e1ea8849118e233446c83d10c4216cc25284a30206114417787650ece26ec41c85d508f22f2c15c811680b7234428a851b11a619bc303851d0a32016c465805f03eb2e1c0eacc45079a08e45ae405f9092233446c805f0ed2271c3d6877f08920d9c1b58d151182358c16686f50f16384c1e3885311ad017e46c88d30cde0bbc1768103043a086c25284a707861994230805f107e20ec3c487ad08920d9c42988c103ea358a02fc8d90c4221244638bcb17e21a340678bad00be0b3450d8d1f0b5637242f78e130b0623040ec81d480bf212446388cd0dea34443c587190e6e10340858c2b01c2017c3bf87810fee1d64172832d0001017e1a5844906d62304157806304b6183c3e48085050d016e46885150a36234c28e85191092231c466805b00be1dac4e387670fc21dfc41c8ad706d6345427f82cd051b2cd468786c280bf0f54468866f1092231c46682ef05da040c10684a70cc2017c41f8837107a1e243f687e108920d9c1b58d1515ae230418e82cd0e22310c15286bb17ba379c1cc85ef1909017e33782ef0206129c33284a507860bb4106843d096e212446388cd00fa16e41cc828d07be017c3ce84ff1c3d0a36166836b0f061e74553407d8cde235c5c9817f0b422d2c067405f85de040c25283d5166a1b0c3488d0f019e0ae40bf8de71435016e21e83d50a36234c28a8849118e233446c83d10c4216cc2528a1b02060b3415c82ef0ed61d9c3f0883911fe2b5a011c321003a22844688849118e233402f88d900b606540ce828d1aaa12dc29c853b119631141f688d70eca271c3b387ed0efe20e422486c70d8a11c4312864f0bfa0e7420a86f90aee1c14011807c851b236442488c7086a0a343b587670fab1f8441c8c4908e10a3646c8b87119619b442488c7119a0bb41f6820d11a61f543ec8c4908e220f43d98d1707862f242d185a5051a2c6a3eac20b1416345c68c83c88a53114c624853d086611c441b883d13761ecc23c8b491a2d11c636386c50d1e2cd221ac849118e233421e8435107e20f43c487e10892312464188c109ea11c437e829f054911c659a85b919262fa465742a586a619b446b8b930abe184c6068db10b4216046158b1f0c5a107415244358d8e1b1431286511a3a343a02dc01d06460c8402f88d90cda234402d8d55096e232c5c38c45079a235c1f6876b138e1d9c3f0877f10720d9c1b586c7063a358c730861d0c7618e466384710a810fb617788e505d9016e02d83ed09fe13d421a876b138e1d9c3f0877f107230841b544359196236442488c705de0bb4081820d0a52234c08484350efe1e1c50587e10d8e150c2218b34886b0dac68a8bbd059a)) (q (ReplayFast.packedGroup 6 0x8c00c8995124623546998991132a248c46a82c90dae28ac6ef4019800202444c286a11246235449d89650c5223c4035898f03d637bc6db85bb17b60c74197890b116e030c33b80170032068c0c7836b13921dfc3c18109138e1d0c73c8b310152258a0d1c0850d42030c64f816c8123008c000897b12460c8c035898f0cde1a8446a81eb0c5223c402789911bde36dc2dd8bdb063a0cbc48588b70186253464f80170122068c0c78bea83470dac4e4877f0f02040c59e87ed14d2193c5ef895481231a84061894d002e021464f869b08c205b40c781a306d610bc3bf878107ca1fb435d89550bde2bfa035c0230002248c46a862911e2184c027899117e607645ed8bc31215008e4c980018646000404888c5054a008c0f481f500d6122215ac5fb0b761a943f88d4080d7116c490851b056a2494098845b1256215c3ab89e113ba23845b3806b1b7907a604888c5124e008c4958001054a0bc40f441f5925603d40fa8509114d0bc64958dfb1a7207d606e80f516ce2d4a0f4c921121a3782011c1e903ea0a9404880010646332449088c5004619b424480dd01de03dc3f3823911f622945fa883f13e62774175892503b21092011c9210046249a153c51b096a320a0f4c00108ba02440fa89210a360a9446281e901ba12141538925164a1d5c0988e71124d0a9e02789270b8229bc3058d0483d302440fa89210a360a94462800106460bc449281eb03d223ec5fa883f106e27cc3f689dd15ba22944708d311c2216ec15342f1918a013c493817f151a0f3a0f4c1eb009e249c2dd81310eae1fac0f4848f14d60a9e1c985ef0af104c632d8665138e282c17686c7041a187409841f5812223141918001054a2a54337845b05e2037407780f70fce07d447d88a50d222cf43ab89dd05d624940ec81e511c2184c15341f588b607d411c8563124e249408bce71022d0bc60008d3905490a9e5f9804f124d0a96048892883d30c741a48b26830b338c36240918122061446e81e9035222820f4c091030a2374180800108d2050c0f488d31bc220fc4f986fd1092231c5f382e305de0bb417281bf020e3402035c06b068e03d4334866108ba117c115838f07660214005825b06363284140803d091d07a607a8d38812306140488b67060200042348323054a1dfc3c089c70eb22b4c17782ed13ba083c4d58e63054e07a472a82b58dae28aa152c62b064222fa115c06b068e19a4330845d08be0e3c18a83b304b6002a048c2a50002050c0c2830108d20c8c048877f0f02271c3ac8ad305de0bb410782a703d208ac6de41e985c60b940f48e2e854f252c3428c3a845703d419882a714f904c65098dd28123050c178832110f625d44c6822b0a36033c6de8c7b0d22132415a8a5106ca336c41f820f046206744f986fd0eee0bac18c809105de0c1c18480c90e4a1d3409883f904a10c8619883651a360d9a115c22b01ea0a9e244818790fa01ac1a380f50cca19a432d866108ba117c1c783b3010a002c12d83150636061c65089b106ba0a042f7860d054e0764581880d11150a9600080f51a720c02115ca7d05e20d941b38d1b11f10616115800106020c8c15288d30a36212446388cd064222840cd832f0c561bfc3bf87810f0e271c50587590fc20bbc54886c7020e0424346868f05320b8c17281bf004a1b8c0c287a90a0e10ec2a0432181ea34c419080cf1ac61a445fa883f0f121bf43bb8a5105de0c240c78103024e04940b38165006202c41a9842d883a022a190ccc908ba1984698834b07da1aec460841b065a30ac2248c0d0f022d644ef42a5952a0c84450422b854a0c0400083230f9a08ac2168435065e18ac3c0875905ca277406e848906921a6c334845d08be00d412d86bb1886364221ac8b50a362b3445d866d086a08e42448bfb01de1f3a21ac3490d3619a422e845f006a096c35d8617116100d618a8035063510b631488a31c6a066c197877f1ce2387447a81d916b2109656383cf02fd08ae34d8cc91a620d2c22e83930d7617bc20d83ed0c5208aa1f6cd310d360d2c35d841b199211741f6860f081508ae477884d11c623a447582c9181a2d6447985bb0af21fd43f78789101608ac639440f883618621f6ccc91c2201ac33b845d071e185c307800a854b0c8c0008301152a119c19082a5019e22943488d27088d0f5e41f86c28643066c19783670f021d6467882e4854b2a54337845b117608e469c80ef01ee1f3a11cc56703eb0b6450341d585322eb20d4c19b0a1227520bfc5c10abe19b40e38bef0c162fca025c59911c23174025880080fb0f0c595405f8c4239aa025c1e51b3500763b2883705de0bb43618103041a18743a740018002247c00e892b0a021a1419083230dae012c490851b0962114c6f088fd0c6620dc41e89190f7627e44e787e108f2345c352853d07260f0c2fd8433124a17341f7404b918a215448a891b0cde013c4938a2b124a37b448c807d0352012a027c04f1599008e4868abc803b000448f801d0a060c844628855122a246c19180e70046145428e851b1242013c49381d5123212dc21e807d00be24940cc85c108d60f0c0bf87690eba1ef417682e70a5e07a467541d5918a31141f28925022f1d5c592405f924e247c4628855122a246c1ea84b7087a01f42a289250fbe170423583c302fd008e000891f003a) (ReplayFast.packedGroup 6 0x82c505802905da345c3638591133a17142e589990152256a00ccc690002124400c821b11ee0cb402184730a722eea10dc4b712b622f443b894712e2000419081b31332244418f81a30eae1dfc17182e5043a0d941b38cdb03c6038436f819d0a6a1c2414884c883470c7c34889c70ede282c177830918721b1406684e90e41010e43b894712e20cb402180af8eae1dfc1728cdb01c20b5a021c32d096e21dc4a38971138e282c1778043133207c4171875f136e1efc3c1836506ce336c1d982c1056214d407084570d8a11fc1ce8d0e8087271c176820d05de282c196895b00ce21dc4a389710ad6174454d81a304360b8c17281ef01c21b7c38b810b0a3a0d8200ccc69117a21dc4a389710006000400c88f70642266402184ff09ea02bc3ab877f043a07f44888b2d08da0384147c6910f1a39340ca41fd86421a840d980c30cee1ff402e81fd01e6021401f8e25077102be71f80010642266443b894712e2271c3b782ef015e0a3c149878d15be023a149c0e907422a0c10e428f86422664066828f036624443488c56851f03844ad839903d21f044f98b2d150d02be22886511679023e4f48b3c8087266447b849118d222f443b894712e20fe402187570efe1e643db87d90a5e08640578765011e1dc40d98195122102be17780af05d9086628e8368832b1a4418f8a51178a2aea047c76710721d943b8852f13320fe447b8c69117a21e443b894712e21a844ad839915f210fc23c80dd08a2194422a86c50d86145442c810f011e063c73987fd037a030c36f8911186e0c7c183828f06c9023e1b585450526108a021c99907f223dc2488c69117a271c50582ef05da023c3f287db0fba1e244f989bb0f3a14bc057851d032a30e40218911073206cc4ad40af90ee251c4b8810b0e2e1c6c38c86df0f2608640df821b0dea2aec1e5819d014e24441b581b3015e256c1cc83e0811f271c17682ef141626641fc8323011d0fe607483a1043a27bc2404323938e0bbc64382ed141623dc63488bd10ee251c35080c7019a14bc1ae84eb0f820c7c48880c30ffa03cc739818f0a8a1084152c2910845023e643820d0206124443b894712e2023c191821b087e26744ad85cb0ab900662488877128e25c419682a5133207c417187570ebe26dc4e38a0b0f7e1e0c177836506ce336c1d982c10562038422b852f188e0062152ce210d32318415243e583b20b8a1d4c32d10ee251c4b8835d07521dfc66d82d687530cb41ae887712e2271c50582ef05da0ecc3c087871b6a1f8407483a887670d9466d82c105622e2c08543a9841a21dc4a38971190e023c191821b087e2a6a1aec0e11a6d0c8e047810b04322e2a10ec0e9003d000e4c08003125107a60708c8a811f1bb437286df0e36042c047808d190e30dc3468bdc800707a425780010006137c2ca8971128e28b4634805b020e22f41908999036624440fac691063e2fd4091883f03e61e243bb836514ba29420d9c35300ce1a8406186770ffa07f404281b312de04ec07983a9007d048e55d883317e9000e0f480010922131c4a38877043a31a445e83211332078c0f981f500060bb43b289c702461d643bf82e519b6038455a400392b626641cc8877128e25c4257822f07ca000c17287570ebe26dc50587bf0f062be423e83670a661944362400381c2000c37686e50e7a1c6c085808f0a3a336c0ca821f00861e0c2a9846d17ba1a3439641f5933207cc0f1895b073231a445e8877128e25c425782ef0eca271c3b389bb0efe20e4091886119b60d941b380e1033a1b8c37a82930d8e07d4361412386a61a8418f81228643184c191421d898e256c24881e90d420c844cc83b3043a0bb43b2875913760b8c1738abb15fa0c7406e891106ba22f210ec95b13320e6443b8971095e0f94171875f136e1efc3c18cdb06ca0d9c148819d04390f96350831d065e0c7c45e81239222030c33b87fd01e6048a1d9c6a119a60bbc45e876506a61d641738abb01ba24441aec0c30cee048c3fe43218c260c8417189b70f0618ac45e832386a60a92190c6d9147d0bc621484270d8d048e0918e72854b1b6435e41e99302000447b8929095e07a426f859512e2251c516851b00b6042408382d7138e082c505802905da345c36385cb05490b5e19687570efe0b94171836501d2078416082b1138500a628d89c70416282c01482ed1a2e1b1c152c591133907a6263895b09220cb425781e912e221dc4cc81f107320b8c3ab875f136e271c3df878305de0bb466d836505820a4410ec3190e36042c38680e108f907a619681e9133a112421e82c30b8a157c33887810f0a2b2c3ac87b1041a0b8c50281d90c3a35cc2c141f58a662d120f4c449087a16cc16186211209068e43b832d0eae26dc4e3878305de0bb466d8365041a087415782c10dea091c38c820103f2042c06387fc82ff0d2c48340a983e217fc16188691769024611185a4803314cc68786c4802f168c33883ce80030064234800112462354435893b12ca005c4ca8685066201ae1f18cbd106220fc6f58b5f0d86176c20984e50f521eac011c2d71a85005e011801900022354191804f132223544918def0c5223c400b898f03d636dc5ed832f12160fb445b40178cda235430985c10abe05fc5f98a9903b207ec10183cf17b6005c22d890b05b6281a00cc0010646))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20600180430032060416b80dd031e2eea021c0190006220c09f887f01020d2c44288411112223c02140818006220c09f8081110a11243bf813d94162fd40d14081800600641608081027e21fa040c88308921e046da88830d42037405c81d903ca07c444088990b9e019404040c18ac2160a040c69b0d7630343088dff027604f40bf816b100600dc04080050b0a199c53c40b99be2112200cc2c1063a000c197887f065a220c18f80cf0d360c8454e88990d42030c00c81d905be2db435c86bb03020b5c2f7860f02be05646ff80c1095e357c25b866f08c2223442e85d30a4e06ec069809505a602e41e6822d048d0306271818f03e6078c0ec888310822224447821909fe0c8c15782cd05720a04124829f106e20f44dd87ed0fc20d640b7851d037604442a180b90182223432085d31a920e4c33e83f686b3343c3b18b350aaa178a14fc2b9059a0abc0c788411112223c688889b0b920a340b7851d0376308405c87d9048e271c14f432389c6063c4208889111e0dac3bf87810f0a082c50589bb0f6213cc23e8393073215bc4468ab318321934322872b08662cd4310878f02de226c1e481bb1a2e02e4511889484330c8c68a836b059a0d6441b883d13761f84297821913850d6627184f308f61eec3ee85450432108a191c77f0f02282c4dd84f308f50c8630b86ba8033000c18e832f10fe0cb444182c1063e033c00c818f05af1a6c35080c30d76185c3078dff027605a40428279103a200a00cc2d700060c74197887f065a220c160831f019e2a7444c869b003212bc6af84b70cde223435d81810bde185c3078dff05ce11843ae80d3137a0f346b0889a85af000c18e832f10fe0cb444182c1063e0b5c067401980060c7c06788411112223c19082e70eae1d7c4db89c714161efc3f0878305da307468a836b059a308400c851d09fe0a32190c32d11060cbc43f831d05af03740c0c69b0d76185c3078dff027605fc0b5808304f206ec0c08312858f1d6417342c18006227200cc21900310a9620884130af10a8e34785190d8907de01282ef019207da147c0f71461086e10d82b9059a087c66e870884370d943bf8785138e1ec41768e7b0c9502462e48567012107f602b8cea83ef0d941b382ed01560a444e841b98d0a271c50581b905de125c59c41a98d0a2d0c198862703721d5c3bf882505c60b940d48deb16be009407084fb0a161cd452d81bf0caa075637e82ec8373271c50588150b1a0bb20d4c3671c92066e0b982c7187d065619780a986ca0d9c6fe80ab032202a20b2c6210fee282c694415583ee088c12340618d220c7c5f88bd7107e0b3415c878913e61ddc1b382e502e20182001c00105fa000a091c9c7108d000e001899280c3039c0d0405d85462782001c00105fa24a400082fd00ba000c36a812308d2251c43b89a10da2262c0d48de1107e27cc37e806105c5048e001845b00ba1b5409189a103523732099c757181d048e25f84af08d216543688947134239140d48de100b620fc08389f30dfa0b8c1728e6f05d9017600082fd00b901de6618d1280bb000c10d819500ba05944b8894710ee262c28d84b512b6048c0cd8c010c561bfc3bf8781138e282c0dc875905de2a44363810702121a3434782991c3a0b940df80e30dbe1b8c38487230f5204cc283807702a9048e45e80f51a62397443a8e21075623dc1a58999122207c40914165832a086c147800280c30bb417781fd05c901760ca821b000600041478595128e262c28d805b0212040c02e819b0c561bfc3bf878714161f8454886c70a2e150c34681d480bb22f407a8d311cba21d4710834b12221a445fa883f0f121ddc1b38309031e049c092816500ba0184216428f88b62a5445e862b0f021d64607421b800611a425784bf032a16544b889471c8a134c4ad80af1c8e016c083821b06960d4c48888f717ea048c0f781e1107e03ac3b040af80b6042428d80ae8437000c23484bf1c8a134c4ad8e4701ea35744e241fd819239ba0cac31d063e2a1a054c7091a8a0b8a001c00100060bf44c0400380020bf40ca800312520a3c0fe89a10a0202a409f82c104360d1c47b41fd83fa02a409f83470435065600082fd000624a409f82a50962268445e898b0a020b040ca88f685830ccc5af82b1904a20c450587891c9e2ce2152c2a513420d644c542a58922268445e850103fa0656198821b16be065441880f31ce61e24561428f86b226820feca7d134234940fe421b9b7a268434285010d5224440d1882483fb29f44d085010eb623dc0f883a8832b253473a400380020bf400140af833618ac37f877f0f0e282c3f08a910d8e35f434682991c8500a63c489f30eee0652001c9811252000c18e8001005212c44b8894710ee31a4054821b069623dc48881a3015d00a60148353015331a445e4029863a00a42818971128e21dc47b88bd06962444021c691015e282c54881a280530c741ae804300b6042401488f680870c7463488f7075222f40f8834b05c624440d1875680330dac15285448007000c0008971128e21dc63488bd0032262c28d84b108a6016c0838109020600a447b832113320a4c02187570efe1edc3ec80a909fe13d40fe828f122102a623d84790a7e03741cc818f12b6019c09240438002282c5fa81fd122100a6258851b10ee251c4b882d7138e) (ReplayFast.packedGroup 6 0x6ec1c282fd0085018630986f30e51010e0b086c90a5a11a4420888f00c2033c6088a3d10fe220c6a88042870b01b411781bb0a5a0d7c17e8a7f113e2104444888f0d0a0eca146c68506622f2c131c83305c905d62c189310c2a183400540a7851a098c0ba80a7037601b417e819b8d92226c1c2888c814f06ec03680a719ea1724091c2fd1135029e1ea81bb02c201b41e780a708a6066c17e86c91822033c44d866d0b9216bc0918ced08920d4c441419b85fa12cc23488411112223c43f8d5101521f0452540a78d92262449c88950b92029a0bac1bb04c601b417e81610d9214b44208889111e0184067819b02e90e1626b8ba286d72d0417243698d0a17ec6f58825141630f441883311082222415dc0a907950aae17e889e84c7098c146c06d05fa2262131c06d037614b417e889f1082223c34285fb066237ac5a183ca8337039c05487c1107e2f2c328868d0d1e0b944db878306ca0d9c16682b903221d8c1ce850d08fd02a63c489f30151051e2598a4a818b04744cf406d818a06ec036814702c2233442486c90a5a220426d8a2b11b201840678c11147a228446080e7008505265e58a090f71051e0dd806d02c203140dd806d0d92220426d88d7119a231c424852d0556033c03088d91746232c1cc82bb1182051c450835304c61ae40cd8c6c828f1a445ff80e7032e064459687570eba26dc3b78a0b0f060c2461a86c306ca04b40a38149051a18d431d870a85772d1c5da89d308910aae3648c111142039c17289b70f060a6c22488c085371a6c1a486b8821b058458840c580da06ec364810d09ae2e8c0628af50b9a06ec0b082c916220d9431488f50f02184c3ac83e514c5031603681bb0d92043426b8ba3018a033c0b08e5f055503166e486c91822058415580c50536228c45d8df7059217bc673429b83d6039c17589b70f0633fa062c2bb0536031445d429b83ca058407382eb136e1e0c14d42ab9622265a14dc16105760d9213bc6970d3222c20cdc6170d79048e3bf81230f0104360dd806d0d9211a40868105037605843648b111a4e18a441f88f5147a033c3488430820b0414515410d821a058618f81610335043608686c909b60b241b28db70c521dfc3c088f3138e1d6417782e305ca040c06e80e7103e0d4c0d68b37174e36ca0cdc6c9063a1ae2086cdc10d922104444888f111a22645b68bdb019e04343fa8e5302eb304443f410d873235045da85ef1bee220a061c42707c5029e26d868080df05d40d0406d86d223741648975129621ec1c2866d037611a41af889f09b60fdc18e832f14fa2d9c6de81ad0186385c037899b0b82157c64c80a70b421874036810305de1d9c0cd88390bde1b0c5f986830406201466b810d05562d52036c0c31c2e04940368203100a0b6c13b406d8abe17045f985850c2a00c41f4806c833706b43b487670f6220e432486c70866145422740a79bea08a463182a1053618546d4406f859206ec2968421082217f42f880a70d1e1ebc0cd8b991662083c028812502060bbc3b28759164a0874037419b8e7e1d044e3875905da2c9410e820f00dd029e0dd852d082217f4164836b03d616ec0cd808d014e2cc439f8741138e282c3ac87ed05da0bbc3628b25043a11bc10780e1102a1b943c6871b0a3e042a210c77f0f06271c3a182ef16b62cc2208c1eb0b760b241b584110336193c2b987eb138e0bb439782ee83371a4c0cd81a088230b241b585bb014e02b44a28b3087ef0b243368cff0efe1e043c289c70eb21ec4685899b0b82157c17182ed03b2083411a8bd887c30c1c0e1821e820b0414691436986d2109c1f188cc86d31a141c281bb0a5a0da442483311c2a0f2c55885ef106a2fcc0ec82e30eae26dc50587830d8618d41b243cb8d0a20944188a0b0f121b0c59c836506ce18940ba82cd03410da61c2833105921a141b2877f0f021e0c5058759139e1d0c3618c7915621aa4343861d0bde17ec31884fb077221bc49f8368877319b42e0855f18b22fca1c2c38511ba013c4cf4385870a23645f388cd118e212434281bb0a5a0ece0d48bcb107e20dc4f989cf05ca11b435443a98662302a0e7c1cf0d3a004a1c2c68506be0b24027887312da250c6298cbd17c609ec08e88310f02187c30086a90eb213ec1b4c2e305ca37143d44361866622421acc2c90ff50b5e2dc82d6866b34b423f43239bba22f216fc43307e10b5e1cc85fb194e341a169c5b711b50b061998d74853f0cd44f5422d870a0e242c9421989f61aa2062c1e70bfe03120fbc9c714160bb461786c283770d7c234801883471a3463e419d85e20a320a8c6b90d362dfa03fc07f02a105be2e786130b11058634d80ce803300640afc003110d04fe30b8916827b184435d40198006224c00c8003111e22244208897113e29fc342850116be209441889c714161e244f986c50a3a020617281f705c5006600c8003112500660018019112d010e604844880530e7424040198086000c00c8353069221fc09e88848033010c00c82c1000602044428029027b35446e54029827e07640af81611132078c014813d165900a64208889111e03a407086e50dc61c6c014883f17ea30e461a810b0dea067416689c882c3184c2e7816082bf07644408b6d12ee184c5f9889a827f2aec09ec13d0ead020600c8003010221fc6a88c090c55)) (q (ReplayFast.packedGroup 6 0x1960218dd700c30bf4468402189b6000a00fc46711020244040889f003e008444a8061113619b41558a2b11061b241618449112e2b2c3bf851b041a282c72c8a0480c3008444a8061112e010c44987ff157a223441f83ab0f1205bc224888280c3008444a85cf0086224c364868100c2196c44189a5111a0f142d9844902ca1dfa010c4710b9e010c449866f19ea225c31b809d111a0f4421e82ab11060b0c2248acb0f021e1410687590f622814171861d03b234f200fc35f0086224c23388810122020444f8899003e226c33685c90d021b240108131063a0c7c196832f110a220c43f806508d904c644f801f1136172402188930cda1a0436488970a3612444478889108204cc38e8875091204c43ab877f032a112443f8883070a376472841338086224c06e82e50eae26dc505878317ea18ac442887f00ca113a010c081113e024423388810086224c44c801f1136225422d8637079a008418f832d065e2214441887f0d362de2010c081113e024423388810086224c44c801f1136172433686810d92225c44a8637079a223421e85b9111e2224420845b1a72344c5fd80dd07260ef41b58aa3081a1a3434781e30f521cac39d821a803f010c449888f1112210409988970292225428d85530c4216b455e883f106e20ec4f986fd0fda1eb417788531352042424a84991852109c38983f70d1e343c0f9801f00422eb42fe82a5073e1c1a0a4c45b0cde18dc1e1862110a620043b686fd107234aa099c5530086224c0b086c9088e04cc44a81490d02196c32b8a1f090e1ad406e83930bde0b943ae89bd12d505262e9888d04fe0524441869106922212099c45b097219bc67a8dd501a5020604884671102010c4498685010222642e7808f112a02bc4e38a0b03720bb4361889b041a18743368a04815f0cc43ab882505c6303c6f581d9199d023e33780ae81030cc4048804311260da4047889b0cda02bc44a80811bc20ac441f8b5f0f120602047c0910086224c19883690d0a154c0fa889508b619bc047813283eb0cc404081b905621dfc5af81818a720d9a057c6850662116c69c80dd06d50246233888108e6227c04888990086224c266889709a212f41e78429113619b41558ce50f8a220a048c8411112223c25780431126133444b84bd112a1344446805b020e16e404881f51109024602188931082222444784af099a225c25e889509a22234057887f079e10a444d8091089e10f428d835f0696353c0c085ef110632bc161861d159608342d340af865e02ba239c0431126133444b84bd112a12bc040c331111e2224420805b1bc2042441f878913e61bf40404471863e0cb419788851106384c43f446d889e0602233c22f176d113e07880f91005112e30e820d1425111e35c86bd0cc22e5421fc41b090d10ee3ff8894885312f426888950ffe22320ddcb6b0939048e00580151895029609180a503761dfc3c0876f14161d64488831f085106ee0528123037614b4021819a85e3282c17889c715a60d941b382cd034305cc0d0419b92220c7c52883651bfa02ac03740a58246029402181bb06be227445e81ad087623dc22487810eb20cb41a5869b05c60b940f880dd133205fc0cd443b869610ea0b9c17305dd10ee33b806300db378c03640cd8d220bbc61a83e118821cf43758309019a042a21ac9c70ede282c56982f11c5a1cec5f883e18d220f84176412382461e043ac80e7065e0b92218c9c7115510b64e3817705dd048e197844906ca0d9c67f819105720b3419780e7037614b4052804310ee251c4b888f719a60b9471687090e221d5c3af875d13e61c6439d87d7138e282c3df89bd0e1a0bb421686390d8e1b0c34781230926112a216ca0b11b625c44a38105133a087c15581bf038a2664618868f0ca90cd61ce85fd066904164e38621020a2f2a214c1a90086244443b89470d222cb455d86c5060e0c2407481c108510aae2e282aa80df0d9c488887712e201ba0b8c36506ce33fc16682b9119a2124461806f834201bc34886c5171205c2214c1790dc101be1b38365015601ba054c32f0151109e3468626884b12c471944238962345a210c1fb1c750076338801c882316fc5c243f795a62ada1f4c5bd0de10f961c4878c820316b408043b38b622e3a1d4c5b70d450e161a98320808f011c5e4436d89a633e20e7c347039d0d662e68cb8812319b4048433387aa379a160c41d1a110a86150891c8557157c394429f8ca611fa0d4c0e105c9066e63086ba8247194409140a5808602944d04123988e343a082c6c702ca1a3c177849b08950296021897110ee0cc434280a5045e06ec2968b43079637ac5af8243024604144ce4123808625c443b8947037614b40d4846d051904162e2855f1b75029e19982c315aa0b02052c0431342010c46d83310d0a010c0dd852d19fe09ec16483590efe1e043c187890852187c3128a0b139e1d0c59c8deb053e2d7c63c85fb0c6213ec4a388770e560fec05387d3187e02942258c6708a6148c32a40a785920cc4342836d0f02273c3438b5f18f20ea427d80e10f5236844ef40a580820292036c16d010a1ff2021c04300da029c0dd846902460bf4364819b11360f54082412380da0aac0dd806d014e010c2e7852d0d0a0cc45a181230abe0bf4420888f07960b046f588830bde2bda021c06d014e) (ReplayFast.packedGroup 6 0x2b44053889d06be000c26780ab002e24440de804310ee251c47b89a303de0b0c3bf8bd7138e1dbc50580cd05de30d40614017803e029c46d809d113a013c1af8003099e008c055856315a2256c02181d912e221dc4a380f705b223dc1618acb041a33040eb825d0c5a02bc4ce85c5002e35fa057c3650efe271c17787850f62282c31085b302ca2f2c363864b0b1e19440bd843708820fd2053c01f113a013c1af8003099e027401180ab037a2b440218877128e079447b861301ee384448888bd0d2225843bf876f14162a941848c350d861784128812b1b421d2a011c0a71222008c117801f13420cc4027809d113a0d7c00184cf0a5a25c443b80ab0ac602e44ce85c5015e36ec5058deb06c630d421a83ca8173007c4d080a7113a013c1af8003099e24444ad846912e2251c14685b301ba043424483c51035029e04e8023003e2684342804303b222741af8003009e133c055856305b2029c47b852b04ae26740eb8bcb041a075441f40ab80ca27b43fe402386be007c36989a1113a000c02784cf12e221dc4a388db015624444b080230efe22f450581ad17622ce2055c01f113a013c04e835f0006133c46d89ed00ca1ff402181e511ee26844b88877128e018c01188bc813b010c00f889d06be000c02784cf12e221dc4a38999153e07c40f981e311ee02740558e11117a0cbc5e18911015220fc5f88c350172271c3b782ef019a030e1f081070e7102e63ab877f032902ae30b860f198a2b6204ec01f133222741af80030a5a25c443b89471342023e1218deb106227cc3c48331032a0f2a021c01f013a08bc1af889d000614b4055801f0086266405c88f7113a013c1af8003099e27b4061806b0ffa0274047852b0b5a267205cc32d0171010e04e801f113a013c1af80030086133c56880c511ee0aac30980f7133a38444888bf1117a1a4441f878913e61ddc1b38e3105d503de34d8e28818b007c0218ad10171030e00f895b1332007c04e822f06be2274001852d0b72023c055c911063e2aec51d8757136e282c3c18c35086a066a047c04f0086007c44e835f0006133c055832d011d02ae021869b003e0274117835f113a000c296897110ee0b8c3ab875d136e271c50589bd0f060bb41b28dfd08920d9c17882cd11ee0644716871106921cec3eb86bb020a17bc10f81c50ae502761af801f0601023e19788f707da22f2035c0f71ac901961db80648087007c1af889d000614b44b88877128e2684198868505c61d6c3ab89b70eb2271c50587831056010c17686c306ce37ac0cb819109fa144414c8c7e80cb03dc24740238d0a0cc47298831107e37ac35484fd0d86104c2ed80230f51018601e838a809f007c052898080870cc43c0876506ca0d9c17680ab0522068200fc01f05fa0194021835f003e0084001804f00c223643368a2b0b82157c36488dd0d0a02bc0478157138e282c1e782ed08961b0a030c35f0006008403581610d9204c4515896d12860f444ac82c906ca01842df877f0f0626244e3874305da0bbc0838109010209040ec81e511ea184c35a86f31ba2161a035c35f0006008416480c5075601ac4cf8ac703b20d7c6ac848f16ce0374170836480d714b42348331013a0d6403585ef018637ac4ec8b64818b0d7c001811d133e19b42e0855f026612441e780c4826719b443e89ed08d2263452b845b1a26037407b81150716395c25388f90a4a07ec6568bf2823b0d7c001852d08d2047424883cf018619b42e0855f018b2fbc2cf81c70bca2fca061c0c30d0a0cc41648873128603141f183650be61804693851f0f021ea437388310eb21f443548d430a250476198808f00d70b240358988809f007c021806506be000c010858b023a0584364813107a2018402788cb11a616cc1e281650efe0d9c224818f1182184c35a86970d3233da098c6c915ea196c6d7411d823a013c46e411d803e010c032835f000614b40108331009e212c04788d303721d5c3bf882505c60b941b283671bd62d7c60781d904d605342f7866508be161c46088a102e20edc031838a821b18841b0868506622fc40b289af107e20943bb8deb0d0e2d7c18483070c02139c0e182950ddd02466b5848680d71a141b2877f0f06282c3a186c30c3a04742f786310771019600f806b00ca0bf446b406580d6007c021835f000601944cd86c902c2008404889970cda2c3c6e082c919fe1dfc3c289c70f620bb4106810d0d2e1a6443a8df902362c52086c6b517f217bc332845b0c8a0f3c5b14091803e01ac1af800300ca04344cd406b803e0bf400f804300ca0d7c001802100d623740b086c901220a6c48886910262037408d82e50a961d5c28a8a0b0d8904c6364871d0e2a21d45368d4d0d6902464608b590171020602a81fc80d707ac1af800300422f6c4888d0b02c230545b380f5091234e40c3406580ca0bf400f4065803e010c1af802100ca235c4b4893f10de0cc41af80030a5a11a416483e3197a023c1b2811d04f620c44c387810bb618045af851f0eb21ea46a187aa80cb007c198835f000614b46eb88cd1092231c41a8deb057620c2030c66f0972045450a404386be007c01080030086019403089830d9228ac4bf82fd009e2342030c04306be000c03086850662010c499895f10c614b4035406580860d7c001897d00ca260c0b08d0b00c1))) (q (q (ReplayFast.packedGroup 6 0x1f9a06ac0d504350b7e19c8d74852f267414b889a81970b8c34880ca852f005c14b403b8cce213c01d8e06859b110c165864c859310f436d82a70a36141c2a18d7d03262cd436342c3869e310a15dc13b01650ae630f8c9b09fe2cd2158c345143905660ac81208557282c14742a58d360d1436586b882a3099c1828349034e05420e4c33b03910a6e19482e2836706cc171429988b612fc244429785f6249a148c60312910a3e34886c480a7014c0154147828e2ed2027c085009d069e36581a6851b30341db8ac9001509fe07a8be484fb24ac13dc60304d71a1420c4239874a3562110cdbd182a018c5ea834700c605b40b38085026e1f9a10fc55f15d5045608f81150951086e2788b12806f00dc20e83c08433079415f82e9148a09ca0e0c463021e12a20dfc69106122a94094812b1555032e0c08025154a0c2436185e10382032c5d440c98302009417782ed154a1b0c06481bf1755027604e85d11cd22b140fc838c827f04fc470421588160054005801307160e3c24342098cb6048a0afc6610d321a5c246884300160ef2053c623042a1662025c04b02be1b2404886b50c22182c2bd8abf122d012e0af82091232068446285bf014e1b24048892114561ad449386130c42085c1e2804a841308243328dae84130eac52f8001091d07f634886c283eb1854306891683e7079411d41d589420f3a02ec33900b904fe307813e839b008417f41c985ca06ce4db81b280df1a7403741c594c21a920dcc2cb056e1d8a0d9c82b072d0656031888282f30c240bc86c483230d146cc418783e20c94171416f86b62dca090c34718b609546d540b98cbe198462f8611091a00042c340198d920062001c261062900064948003124a02e401c8001110e03bc07a87e703f60d5a000c8870242000c492818709aa00040ca857f0afa05bc3404121800624940c380b90072221c07780f50fce07ec1ab86c90001000e0c388c501720c7401c80dd03b215ac1038d5304fa06440018195125616ec0904195899a14b455686b50d2e1a6408d8b15122d04862fd812105d1064618e80dd01f60bac1a989b7125606164158cfc83030c1c14b86c28173060448c81850172173449440b9830a02e40e585630302246454c85ef032a064430586110d72245c494867313ed065606e81d91256065456040b9836623840c28181123200e410287e701e2229c19b8929037224ac05c815e8367061401c81c4830b06140c3ca35110d06164928181123200e406e81d9118a08246a985bb039207340e5818705d61d5c3ae87f70dee078c49481850b8e249c04b83b30c6a2b3a0c3c1cb039a0724462803903b2061c2dd8b67114a1a6c4948035030a19d44fb4181925206040d9892b032a07520f1c0f5110d075606e81d905d626dc41580391562180c47081c583f61f9c0778886837303740ec82eb136e20ac0ff8d7511c106ce0c081910d72063e0d38886830300e406e81d9124a16e40d088c5040e08246a981c9039a072c0d9867b0cfe061c592875d137a06040c7892b0d7a1ae434c8cb2836723142dc8185030f03d417f418581ba03ec08f8b250eae1d743fb89bd030a1a040c08187034f1b24001418196ce229434d818083430bf4443419b897a0f3a0cbc0d501ae03320cac03916ce305407881fb0fcd064632f86970d3235ac48b86110122160435e86791251063e2fd8120830f24ac2fd8d66830b19b40a78926830300d422e89f7090e19b41c98a4682f71004204861882e312f4689414794b2051a0b7c65b090d011e24f849d0212011a0b2c17b05dd030630680c082c3185c6e1415581ba2d5a0a6ca6713b22c0207bc4ff09ea11dc07b414999e615ca0a2c4330c8504ce0f88afe805313fc01441238816004c0914131928e21dc4b88ad9081a1d8a08ece0311ed014602882de821b142c35641058d12086207bc3e50ae9033634e8d94818b2dbc2c140c3801a0014401402d89a2173401640b989ae33b4034c6610d2e1a64017cbfb090e0e946b4402d87560fcc1f780bd00d200bc0168cb6815f1a440948d4a811f08e404740a98cda172434040a7897a1b2467a8d1319b2024633086970d320242047ca0705b60e32037c69f1ad5019e2d985b51195008e0118488809f03e40b640439416271c348818505dd008e2438bfb01e20e2a00ec6850eae1d645058c890039007e0778e66802f010c0ec801f113a0d7c001804f099e21e400b802313da01ac3fe808f11b6019c04e899903e223dc0538911063e01bc4ce85cb02aa088415781a706ca1dfc3c089c70eb20bbc43682e480df007c44e804f002e008c021835f0006133c03589ed0ffa023c46d887903b202744cc81f111ee029c488831f0a5a25c443b894717e22f5c41f82cd05721e24054806e814f0d7c00184cf00d627b43fe897110ee251c29581b31786267445e85ef1966154c2d680a908ba1fd41aa408f953e07941d5842111ed008e00b804303b2007c44e835f0006013c267852d10f225c443b89471342008c46d809d011e266204ec3ab0ba2297c1478cb68047005c02181d9003e22741af8003009e133c43c8a9f03ca0eac47b80651462376a00bc01f113a0d7c001804f099e02740118ad1014e236c00b89110d2202bc1558613133a38445f888bd107e1e244f9877706ce0c240a282e4815f007c027809d0046) (ReplayFast.packedGroup 6 0x98e443835110fd07a6073831d01f70b94015c85f1355003e59f865f0d3231842c383a712b6160c2d58393160e005c4948001130203fc34d89110d2e1a0c32b802b063a0c9c19286bd117a23dc007853305160a2425b843d06fe2c7c1248ae302d20cc409383c306160f7c3cf877480572cfc32f869918c2161c1d3895b0b0616ac1c98b07081a000407f88db002e24a443b894713021a6c488868300561af4007853301f60374073889d02872bbc45e40fb8a3e12dc0a181e9183a120423e850308a603ec3cc879d0ede282c4058179186a177420840fb84c603ea0a1c7b70f7a282c3cf8bf501f500ae28f8017125221dc4a38351069e22f447b80e703ca0ba43ab875d0ede352c183892f025a04ac12789b900f2015401540ff8d36244400086990d06197c07f82f91302318459f894710ee160c576821f081a2c1c2d586210286361c35e88bd063a0d3c07388f707ae147c4f9877705d2352c183892f03de04b40958ba48287256c34d89110d061ac4299843d0c4207f441f883b0eee1ec43258b19055e0a2c47b832504d103fe00b86990d2e197c49489170b9e2b9a07dcc35187210f41ef83e700ae24f206dc37d02d902e63b789c705de0bb40818309060e0834093824903ae036c1ff40018002005c2a680b88123005c48b4001800202442e88a2e8123000434b86991ad6197c2c08585158a184407f801301221e54268856480031a5c34c8d6b0cae198432f81430b02161456286110d6603fc009848d071a005c21480010aba03ea0a1c6970d3235ac330865f06ae09142c3861100260054005848d0aba005c3f380fb81f6050c13b455d8d2e1a646b586610122123426784bf01de1ffc3f1454d8d2e1a646b5854d0aba159a13bc56f0d2e1a646b58661091a03d413b854d0aba22722b7c6970d3235ac13b85770a9909de34b86991ad6197c2b782770c2216042bbc55d117915be34b86991ad6197c330848d0ade16042c2861101fe0be46c6456f8d2e1a646b58661091a197c2ae856f18c2161a2b7c1f91b19159e44e86970d3235ac58b455d8b9e15741b145658d3231822afc55d11260bec4c0455d8d321a5c6b5854d0aba173417d888d012205c421d84cc8abb227434b86991ad6153400786610a9f134c4d2454d8d321a5c32f85810b0a184430984ef802a35ba276c4ed09dd01de22d80768a970d241788a98852f0da414b406980d21ae22a4c4d9036a14e20c0c691030105e634881788a5b1a2c5c143e98a3e0fa215dc401057509fe0d5827e814f16d405341338bfe04ca279c4c709e501a6265806880d7134c03544e18a5a13822a2c52d0db11136296844c885f14b421744df8a92137a2a1c54d09bd14ee2a584de8a73153c26f41b7836e137a292c52509bd06d60da84de8987130c26f4445888a137a0d6c1ad09bd133e26784de89b7136c26f45378d9e137a260c4c109bd133626684de836306c426f45358d92137a299c6cd09bd132e26584de8a57182c54c45298c220fb2293c36106d20c1228fc9710a3e223a26bc4d709bd147e17d8017123508ae3a281f283370fdc0cd86808047018c115802281731a6434b8d6b017111fe1d584d308fd0b4624d82d10505065e0cb849b018105361a082d10501034e1b0836901a50326194868b14ce05343ad8825138e1dbc50580c88a2f1874198451385e219aa288c329136913fe35582e889fb0d641b289f7006913d60f38bb489e70da40e044eb89760e9226fc4df13250276269809c89cf0c9c171431786b60c5a0f9c2bf03e5137626e846689cb0c9c17444df802e248c17d8896897b28343fc44b9807203ea253c33b072d00d6008825700c600d20b7c45b06c219aa01dc821169e05ba002c00500750566002815882df00140b74121800a0482021c005008501860028060813b001404e4023800a008a115c005045512860028816893b001462d449b800a33a224cc0051895125e002884e892b001458e438b800a0e2a1c8c005072110160028404880f0014203438f800a0e3a168c00505a10ffe00283fe892700144144485800a21621adc00506b511fe0028a30813f001404f41bf865606fa23bc2f106c61612239c3370d4d11c6111832e85770d2c15d446d8a3a30fc29f42978976128a0e2c33b05c9003628085b9073217ec00686510ca6071210fc21f052d023e0478296815302a414b41f783ee0a5a00ec01d052d11ae6bf829688cf2e8c14b41c7838e0a5a1c1c383052d112e6918296889311ac14b4447940a0a5a05fc0bf052d10d65ae829688532f4414b44278b1637220abc157052d10865c6829688332fbc14b441394de0a5a205cc8d052d0fde587829687eb327414b43f399320a5a1f6cc17052d0f8e638829687c32fcc14b43d398260a5a1e8cc45052d0f365d98296844b089414b43cb95c20a5a1e0cac7052d0ee656d8296874b29a414b438594560a5a113c227052d0dae2ce82968447088c14b4369879a0a5a1b3c59b052d0d962b3829686c7170414b43618ce20a5a1acc66d052d0d5e2e2829686ab171c14b43498b860a5a198c5a9052d0cbe2d18296863f168414b43058b4a0a5a180c59f052d0bfe2c5862e85e3157c14b42e18b160f4a061c58b07a1003e2c585d6801b0e6425b850112ce24d423c4005801e001400682e1001e030c17d887885d70c9c60142e1802e)) (q (ReplayFast.packedGroup 6 0x69424e837506fe06240a0825f055a19743348ce1041a280c21e84af09c212b41e180c3044a0ccc1ef87a30e9207cc46d415f8a261af40af8a8883c704f42cd83d50b222b9415286cb019e144c35e8a890bde1a5c34c81e3002a106c0b883cf089e15143ae81871b1d15163d88b18889f1b2c54486610d7a1a5c34c80150836121c32b865f0cfe10620f1c0f5089d04f60f1859b0b4604f424485450b4116960f885788a8b317c20d86bd0cfa151209ec39307aa1644330845b08ba1aec09e89210bde249416084b50b7207c42bc816d1b121fca09ec13d181a245a2d1c48d091e19842d0c6b90cfa24a22cfc69103ed166e2cd859f0b421ae22cfc0010b3e168629a89288b3f009426689288b3714cc0d8859b143a198434b86990b3e00540098215001613343fe459f8d7a2c24421841f0a8603c410d81688b3b116c27040038d3a0b6400142a186c2128c50786650cc20cc415083148a6314c432140d388b6034c38e83a480d314cc03443a586c20e922b1c2f107822a640ec85ef1b49121622d83611679073626581cc82ab2c940aa8d40881f05fc0798496852f12fc242418983120a5a11ec56305b219aa012c6b90d7a198434b840f090d006e00d80250479144e00086b88977000428943a588b612ec1d2459b8a661ae22ccc52310290eb61d6848e874b0da41d2818b13e112ae2da84aa86030bc41808419038e17941f0418b831610ba108c21114e9165e0cd81c688270d8c2094595899a1a022c9c69908ba2fe22c8c88311ee005c17d88e087eb114c258851b07e9163e26b846680eb01e403a81be8b1b10940738a7a825304b409482048b17005c490442b945a276c4ad41bf925e06fa089c01f130102f6247842b012602f409289ed0532044a2c4c45f071d0eb622f83ad071d15f6194889e8aef1dec098449f899e27b222cc459020e127a2b7c0ad06ee14fa2b3ca0b0d1a177c6524195910a21fc0ca844e8acb0f243c5807c8abf0bc41ab8ac508e2101214fc167006605a2056c0ad0a7d052e173814b05c507b61788582815b02b429e40e581ca0e8414f81ec8abb125c18b454d86c60bc418f426d8c9609b4321451f883a135c22444f186b60c52274c7a714222fc2095c12b025a0f9223ec017123d111e260868088530bc40fb42cf944a0b3a0d9c33b0365107626b84c1079d104634e869f10310f2e1d58d58852f13c421741cd88ba26920d0c001181a04f4009415386c2116c14b400f801e247c02584d5110d003e007861311c211a400c8153110e28d402988c50b6a085c62e81e516a1054e2348019001e184c47080e7114e221c6088a35019e231456e8757138e26ac029c4dd07960e0a007c001001e006435a400f8002012c33e86b48003014c00b800105f20682000c00f0002014c07dc017014b247c17d8892801f014c00b80010cae003c0a988c5003202940e68680814b014c00b8001003202941b186bd063a0d4c45380e701f509de17d888c801f014c00b827700a6003c00b88e105f6220a007c0530d36033c192800f02a70294000805300321a6c35082fb02a61af2015c02b15b9003e0008053002e006400781d9110e0084681838480a7014c1fdc017125106e628f81b8837f147c0df40f78a3e03da1f2c51f1371020628f808087af147c68743b58a3e0f921bbc51f16c10c6628f8bdc8617147c61b42f58a3e344215cc51f13950abe28f87268517147c4f342458a3e2f3a102c51f0ec5080628f8c3083fb147c1fd41e98a3e1b720a1c51f0e5504c628f87ae824f147c38840ff8a3e0c6203ec51f0f51014e59f889d00a601f4098800f03b21a6c48889ab0eca1d641738add09ce037447b88bd01122bba03ecb3f014a0fb402981310002003c0ec869b0d06195c32f80ff122226044a3887712b607a445e869300fa037444e81ab0286059c044812711ee0c945bd89e280fb147c2df84b705ce1d5c3af89c714161e843df82ed03fa30e460e820d0c3a0ae403e833083d312dc19384e701ce140c6ab87570ebe21841ae89c70ede1efc17683090902083c094839b1569014e098822f0002029400781d90d321a5c34d8683063a0d441a784ef081a24444c088f7117a039c17487570eba271c3b789ab07da0c244ad812b00a5054e1bb8152826304c446d4011800e00441024131967e07a41a78351063a103400080a5001e076434c86970d361a0c32f820103f20ffc06382451222260447b88bd12b6039c17487570eba1dbc029c51f10ee251c1848307125e04a4096824b049e04c44dc80750736014a122c3a71b1507a600788db048a1a6c488800f03fe23dc19289470002260410081f907fe031c05280ff081a076434186570cbe160420e889d02860ba43ab8a0b17ea07a20a1c0dd01ce050a0f4c51f138e1dbc5058309060e30e414781fd179613a4127861d088e1ebc106871f02160bd207fc5330d79029600786990d2e1844009800b002a000440c80a50fce184c10282f918c1003e34c8697002e003c07f8611122e0bec5ca40ff8002003c00c80ff0d790066365801881ff003c07f801700021acc1f081e90abe247a144c1e5057e0a120f4c00f01fe005c0f48277918a098e17d888083d3003c32f86b30b0e0f8418e869b1222005c34c86970d06198433181e904c60bec48b88a701f60ed41a980dd11c202e4134c75713c5) (ReplayFast.packedGroup 6 0x14d405a851311320a9435e86b9110a2e5430b859102b30c941f540b5869e164429a8345110a0be444081e5057e00ac2c7838506b222346e088990bfe061c3ae86f7137a1ec40f98b3102662c342d2820d07b6224c2a883930c8e344c05a414d8cae197432c835902de262a053c5b50c4210f422184390a36147414585591782332c053412180c606bc24e812102b2095409b815b029a0184410848d0cc213c20bec9c70a3a321c216817302f908d628f8384843314dc2ca4053836605fa013c217004e16ac0298219046a16ec2df823906b213343408535002e221c495891907962d9c2b14235843208d42dd8239802e249211ac219004e014c10b83590b5608bc07c819b175e19f400b804a8433009c0298217046a011417d88890b7616fc10c8899111a0fdc26886cb113e1a140d9822502fe06545464053842e009c106822f0b7616fc029821904720bec44c423986b2153430e82fb01f20f0c449888d07a22254211851b0ef9086629b82fb113208641c240538b7e16ec00b8217004e08d4107822f110e249448a891f1232014c1e88019124224ac5d784530d0a2d0c453822905c61d6c3ab89b70a1613ec40a882b0d0e07f42914229835a088210cc22f083a135c2668449111a16f444c4027804e07fe2dd8998809f018c6c6804f16761ff20bfc29b019213dc0e7416380ba2662013c235042e083c10680450ad6009c0bf86850b7e2a6c4ad82250b5616440b189110ad6251c194829b0ac626dc4c0882b08a61a1c0ff41638d0a005c4948229036622f444e8063027604841a0869f1bc6286410c8162845307344c08229168622f2114c3410d3e06c409d8169053e0866041855c839f26dc41587570ede271c342832914ce14441778505055d05fe2b589a1004e08d410b820f041a01142df8a9b039e260410c8e6d1302138c00b8929128e05fa10cc9a10002005c4948947008a14cc35a82b105861ae42f789110b220c741a88add117a1d5c073876f00ea08620bfc89d0452037407080e901ce1b7c45e878f035605fc1e48911084627ec5fa422988a60b9c3ab875f0416159c3df8423188e15920e7c5bf12b61174048c54f1139009e10b8027012216fc4d0895b18c2152a048c685004e08d410b85bf12b6152c70182250b21009e0e7856b128e085c107820d008a260404885010b7e2a6c28d863308a639b43dd89f908f611e42118459004e25ca048c9a118c2085c000856b039e08d410685bf1536005c494809104230d1435d40918922005c494809106a21aea0e7c56b002e24a411a8217041e08340228211130216fc54d895b08a608a40e789a10a66000463086b4839f2b642ec856b002e24a44a38685044a2d0c2c888bd1c060d340ff891104b6073c16841ff8d0a032414d850b09f607fc3ab4229888a0e9c29489a10d0a2d0c45e82250b22380c63242258c060efa108c2170b5616fc4ad854b18c2380c4d085910672158a0ffc1fd0b3107ee0fd859083ef16fc4ae41e38b7e223200ac0150016004c1c6417b912a05ec44941a1866e355a0bdc2a50d72033c1a8817b10fd044e20082f1130228cc2a58a5f08ba186c24581fb0225063e1b28390831319bc2c541838aa630b4612417b864e355a0b5c1ff0b21057e2828c7680d30d1403441418ab6084209ec66f088d04e60fb882481f30d641b1830081b31404352405385fa014a069c3410b2102ce17d8bae816317bc2ff8df70b2102963fc814e812f12c423c4091917a2604488898b064e1632045c34f0b2101ae35a86970d320242017c51919f5001e23c845708aa0f92001c02f113a00bc49483510006256c0038e0101ea09fc0d5823900d6022c058816701b22a3a017c0070006164405283510d960a9417c8a890a261af406786610d2e1a642f783250166025c268802e812f232c04b895681671b2c54486990d2e0d4435e83f702be03e40788795089e00541e7841b02e1029648c800f09a22494052831d069623ec0c383eb0eae0fdc1aa8a0b0a6a02cc2dd88c505fa034c06dcbf5124102ce348800f124a061c3ae89bd06b21d5c2ff81f10ae615440fb40a5801e24940f8891909a2063c60886b907ee23ec33085530b5a0c946a3400780061644052800712a2260426e8892800f247c1a8851312fa001c4e688d0814b02cc48f40038006260400180a4816b0f3c28b40b38d962602003c98105f2247a001c591000e000a01dc5b90bfe1692003c351069623ec00388868013003c492400792521354698804b072624942dc81f10bfe060c0c34003827a166c1ea81e302be000c35d86610002123416080da80070f540af86cb000e000c606828d001235ac2bd82bb0076380413f83cf011602543168911016608344c587ff065d02ce4c580998a36132201dc3d502be1b2c0038003051a02cc60680091ad604e425082bb0afe15ec01d816d011602d405885ef0606091c111843d0b6613a4488403b87aa0df40af4009851a3034564848d034200541c740078836107c421848f04fe1672001c3d502be05ec36585910c32001c246848f0cb6116c22f81d509c209fc0d581670012101c045809302820dcc00140098356059c2f385e502f617bc004803b0282026417b822906620b4c2c8843d11b60afc32688130e92085c0f940078bca17ac1ea815f0d5e1b2c1c982c1077a05b40b5827f000e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac209fc2f106c60d6400b81f502ea031469a84030c5a153208dc00901b6046c00b82fb1231046e061801702360bec0c4841d078a04fa08dc2fb05fa1a8400e8017118a09f408d413f8c421a1409f411b802e0bf446286210d0a2d0c647839111f6046c49083c5027f12ac3b688390d85046e031825d035a07043f380f3010a05b206dc0090d0a1a8400e80170a020bec48c8239175e10f425b8385018618843ff82fd145224844628515094a040c17940098076005c17d80088077005c059401d803a005c01d80b385f624aa035c7e1059100ee05981a7055216f40f5856b07aa115426a801705f6245442a80db0a6a164c03585ef027e000c16a832d13c600941c887570eba1acc10586f70ea626f45fc81f311920efc5df803b183e114422d821307b20f740dd892080d71ad40358875162e105c08d40db802e0bec0598455034e0f54154856b060216f426a843d075208ac06d89dd164a037438e813f0662054445240db802e0bec26a875701b6054447d422b865a08ac07f43a987aa030c3ff845f07510c0626a865b0cae19cc5fc42a988aa135400e82a8834f115426a801d034e0aa617d82a885ff085c19681f317721d02154c0171256012c11c41a788aa00740a38017034e0aa206dc6911416121406d42a985f60fdc48c41a785f6069c495422b984e278a0a3c0b301eb18840a340b3802e0bec20e401d802e007426a844e803b1a8400b80b305f6247c00e80f5035a27b41108489091e1c746708875072611e411c80651ad60bf42c488c504fa07d4180822b071e0f8415482fe88f317ec67e882b0fde11e42dd8d40803b005c3508b67003a24940688479802e107200ec017003a107617e88c4803b1a845b3822f06e20d8c2b180f9079e116c00e8c0e816702cc20e845488af0ce40f2875a883b1a8400b82fd083a0d641c282fb0d02249446285ab0bf607ac06883a716ce20dc07a8de11526248220ec2fd002e107417d8925118a11e4340865b0a9e115a23cc0170cea173406189190ffe0bcc22fccef1241115e00b89190ffe062222ac017089f0bec48f40b38d4202ca20ec6210d0a17ec2a985ad083a15c43f587ef141620ac40586c10a621a9220ec5fb0d0a0e4c20e86a5088f34bc412441d8a12123c20dc0f50721103612f8390880f1f0c412432d865a101a04ec3ab013a03bc22f8cde880f0cdc001839081ab03542a143db939e04121e5c33b0a1e039c27f43bf857e079470641b183620e421dec91103d6139a1c8c391117906a629986b480df034c635825705b201bc27882650501043622d84ea820b06a4082810d0d0e38ac03e42f38d0a0bca1d9c94104750e4643f82fb07210eb629b858e874f1d643f682e71a7e35021c8c017114d01b60318de3167601b208dc11b0a710e3e2b482590bd90dfe61d87b718e90dd648c86cb12b9001e60f857915f615d42fe80f70aae001a197c3ad0911099e1978582840f081c2c8403180621642090c1210b21013e0278590804b099c012400384ce000a190c3210b210d4e7048590832f065c2c8434f89fa164201ac0350b210d3613384ee8023099c008415182a21642002c0050b2107d60fa8590845708ac2c8416182c21642060c0c10b2103360668590868f28f42c8417582ea1642036c06d0b210d065e18590866728642c843319ca21642031c0630b210cbe6568590862b2dd42c843018936164216ac26718b90b4e432859085a312542c842c397361642041c0830b2109e613c859084eb09d42c8425b84b6164212cc2590b210b06133861a8577183c2c8429f8c1a1642146c2670c310216042859084af095c2c8428b86a61642143c2870b2102260448590850718542c842818506164213fc6130b21080e101859084cb0b542c8425f869a164212ec3470b21095634d8314848f130c29d422b8ad22dc2103c0011c1d074e25e8850836f09542c8419d868a1a6c16c825d09e1061e14085908047008c2c8413188aa1c3438f813081330d3c04c822b0b2100c60248031196a38220b7c66506da11fa0a3ccbb0765026618e834f13c6164200dc01b03a603aa03ac657113a02644498001113205bc2c885ff0056061c43f869b110a2e5420686830cc20d7c4208889016a0be444085bb03ce0afc03a82650af20fdc1c9888d02e2121c44a84af0a36051a0c3c16f06be000c04cc001113205bc2c8869b110a1a0c32f802b0bfe227417c88810b76294c15f89cd111a15b41aa81870c3a0c7c44a820d0131061e34d8885113a02d464783cc82df2e5430b8af11139051e21e85ff065603fc65888071026204430f86250ede1d543f080af177e02e205ac6cb016904ce15f8a7681ff17fc4a440fd8586164205cc43d01fe2f04102873302221b6c0cf407586561fac3fa876f14161d546a58179030201d4096819d058a09ca015c89d005602d600b8886807f04cc4df8186805714d405a88990a260d14442834f0b2200fc26682f9046a00ac44040b58a6a02d42c8834f15e2381435c40b5807e133444984c1112a135c4468535016a2e540f8814701ba039c43f8d8703620d4457440b591261ae41a881f110fe35440a3407185f2220201fc53502de163c05a85130152226415286bd0d72221432f86630cc21a0c5ca8b09083e106c30b8539090e164410381b1036e0c940c380fd00e21d5c01f80b882df) (ReplayFast.packedGroup 6 0x26dc17141ff864a24420e8c36503a107f614c898a83ef066c35e41f5810605a20e9c16904ea0c4a0e0c41b053106164db8184837f07ac5508d40825b04b412b803502760c6a0ddc6f7137a0f4a0c5c18b095106be51c8578819b04dc066409788a6025a0d6c01908cd05a60b4839082cf059c1c841a5834a0e42041c08307210216042839081e703cc1c841ab835e0e420d3c1ab072106761a1839083370d441c840f181e20e42044c089072104ee09d8390826b04d41c8415b82b60e4209bc1370721065e0f583a681370cac04d40db8d22036a0c4c32b037d0096289802483030e243f4417f85b20d3a043c001010d01be0fd806e82f70cdc1df40ff8b7603fa099c5bb026504c61c3813082ef07ec1334175965211f20b7c69f08c900d616c803482db0eec0cd416b8ac214aa04ac095033903f600080fc82cb0d842794151802e18220a3c5b51302039c144409d82de027209fc16b164104f63ac83da8173038c06f83e4815f140c25b80e7066e0afc0f284e50eae1d7c3ae876f14161a543f087530f6202bc0c0824514020efc2fa80b88197282c3b7832901962c02096c25d072104860bb8b9e8227109457e842a81db1174267848881af1404287812d072101b60b683908007000c0ff80030012002e2dd88988007000c005800903c5008e29b813c80170594001c023113a008c01380031302005c49485b505e208bc06b80ed072201b42948351001614cc289400b86a221dc4a384b10a361324488800b02260d6c1768a4d01421dac3b381090fa9044e0008cd51b46095456c8c6104c2096c0a387fc81db03b407c891102261d94176406d835621dc4a389a104f6097c090806d122104861768329138e018a089c0e70eb226ec4fa84250a660d1a07cc2ed10be0baa076ce151341035e1e8898a8047008c033c0170097002444340238046000c07d4023845e16d41e883ad06b200241788003112a008c44f8019000205ea011c5010d0a16ac258851b07ea1f64412853d0c7a0362001c5b50096000c01185ab0b7626642a580670cc217a444e854b08d2134c089843f15b1019e02580230b7626642d580670a9617bc00189a101ae09ac08e40d78a960f0417889a10802102422e82c10cd6080c24b8e0b0ac5000e033804b004611a400b85bb13320eac17883c10a96000413f8c6100061174564854f0cd6035c25c40678096008c03381fe81230e4412f8877128e2a7c0bf804f02422442033c65b0121012e011822f0012012c1dd8359005a109a025c5ab004613443408009002e08bc2da85bb00961b2c44c806704f6227a033c3c103f6080c2c48dae80971344492804b0a962ebc0e680ed03e9008e00b85ab00ce05941ac8023043216fc48c40239b820544033816506b20bc434280170b5608bc2df891901f2066c1e7837906e619f409c813f02ea244401183911a7206cc0cb81d91b3d05d622d813f12221a7c3358497076e080c2c2413f88b633c409f41658b7e256a027c1b3072221dc4a3817f04be013c488415180ce05440fb4067845e019a0a8c0170b560bc40a881ed0c1616fc4ad837506b2066c20c415185e2005c2d5822f0b7e256c1ba83590b2d021e35a86110c16021a09fcb0100861d5a096c25d035a01b2082c30706120944096810482531494123411b849a093c1f2411188d611c41b083ce81370c1c6a5824b0251021e267821480170b6c16c800b00121ff2005c0f3013604fc207834b010e002c00b80091252046c08886631822303435d8b4f133217942f5849305ee236c15f8151041a0dec156415197321f0c39f4147875e16042d58349042e017c39f81f2827f00244d08685002e24a408882f71342236c09cc1e50449046e1a1811b06b5049e342822482370c346bb411184ba0214079809b02d904062fd875d136e26f44158b0d0c9e0362054cce711b9026e0d5800907f500860048880803b14d42c7400f85ee236a004c01d08d2003c00c82fb001e040426e801d0012026c00b891510aa008448c80a900c2231204dc359002e136c29a84670d0202a417d85ab118a245448c81eb073200fc0a889110d22026c18e828b05c60e443ab875d01ce271c3b789bd14e622ac552830915fe307c2ab8251025a17f4082c1fd0e9900fe0f584f5007e1fd448889f305c60c7450e4101828e002201dc6210b5a360c0e9831102021fac02282b3058a10e43fb8a0b045a0bd2007c009003a003c01d86850bf603644128a0b17960074004800f0076003417d801700422ebc233891881db005c13e88c480c30fa43cd85bb096e0e6421e83e700ae0f7c3ed876500c2189430f80b3024e24f418c82a6816705940b9811080c30fa43cd85bb096e0e6421e83e710121d94666823705d9003e00b80b3003a003c0044049963e21c2007c685002e0bf417d88c51686034411483908013002417d80208013002417d82390092005c00e800f175e24ac34285cd10aa245433982fd118a2d0c13e8391066608a403180db11f6097403040db991e10a2031c757104a0412030c1ad00c608fc3f34049802e003c495868505fa0e1424188c48013036c00e80090d0a1a84234801702360d6417d823906c60bf422582f1118a0f3c13e8b43072206b409c81f502ea04fc20981fb040602540308049021e03b40924139835a0bc434286a10802031411085ef0272)) (q (ReplayFast.packedGroup 6 0xe60048980804f009c0048038804f009c00c8039002e012c0da806d01a2268406b803f153e034c09980dd00690346069853303ee08b40b0406d807e08a411f80271342005c02585330032034c1614027922200fc54f8229004e268419481850535009e00c80170096009c20680d4804f244401f8229077a1d5c3ae89c70ede26f401f8019128e08a408a8026807f00fc01cc0df002e227402585370032046406881b1081a04d41b7835b010607d4123806d061e00e40c341358362021412240d1802e012c44e82f9005608a4488832901a22202099c685045217ec352883113e60b9a042c40d03a60b4201ac06d02ce0224042813702762b6401a87fc823338540154115845217f42f880f9864e1a4400c80f9154a0a5408c40e383460f9206fc23900a2006411480e3099e06d40048115081a106c05d80df0a5a244208ac0e30012014400c811501bd04660e18104822b0cec068822881ff0cec4ee40e3805601440718329122203fc1178019032a06c420680bb099a0c0a07fc02b0676038e114805101a200aa06fc9a10116035629982c2806b1a7401a40bb90ea04b4036848f02ce021409b838a816f062c25140a980321a3434885768137027c0db8312807f005c51b402580960bec4ad401984aa00640548024803308a401f81e7004a02dc2348009003210f407f809b113d006605b8469007e08a42dd81e7004a006400b804b0bfe257419681bf04420a941c98839122205c45fa8952816f00fc11481e7016e10f452980ff1306026e04d880a816f009400c801704ee012a054c009005500fe00b804b004a0be4131402582c6005c025803f134202a429980bb08d20cb401581b5099e009429d83450a2a2444114806913b902a611485ff0032256c21e818901760afc326880b03ce00fc4d0846901370cb4110407984b62272034c2ab0ead0176299819b036207dc35c8a1d167e2c2406a40599522289c153403f8032256c0c48877128e005c02582290bfe260401f8685001a02ec0f384f505ae1fac3f7833d141620ac40581b118f21a94148813309f610cc2208b351672145429084df1316130c44e403f930202ec4d082290032256c5298017009614cc01f403b91b6007617b889c803308a402e803b022a00ec00e846900f200641ea801700960fdc365887b1296016201dc079003a005c0258229016e00ec17c88dd00d20564488403b802e012c00e803b00f1007612a80790012224c00c8079003a08a44e685ff057e16ec1aa8359066e079c07381191016191430e81e713c606ec3ae401d80f2006400b804b0452026c17c88dd11a200740f883371b06039c538409b80f2005c025809b0012006411481f1066e3544174875f00421efc21282f911ba234c26281ac8137006419b80a880f3014443b894700320f5403c846900b30cdc11485bb057e079c2ff89e300b208840df875d01c6037c3a886f702f6076c1d140798032014443b894707aa26040738059845217fc0f38337057e04643a8827300f209bc5df87730b76278c5a889c1037e1d74109820f0dee26f459885f90136094c3a5870300b104664db82e881530fac114401984aa005c0258019023204d400b804b05f20eb411488dd057e17fc054413589ae14dc0d8819b03ee14e435c84450d2e0a3208cc0191342046405d40d5883e035208cc0170096066c0ae8017009614cc2a48445167e1ae208ac9cd045102ee00b88db146a227204ac421046e2fb429340198032005c0258229012a002405d89cd07ee1b2c44f40bb8032005c0258095007708a401d80b787ee0be436588dc812b08a40f8801908d217fc4a3887713420cb402882bf0b762704110880b107203fc09982cd183210e43128bc10d89014600b8251009500de046830a80430be4468401987aa08a412e825f04c2008401b889d1082222444f8893003206b41e684af00a2225201bc25d07aa08a412f8261004200244a388771342260401b898b1cda0146229851b057e08a40f8829300a2038404a8b3103b61b7c3c787010792016421187c705790256229851b04521cfc3a08747041610c43f687e1008e03dc056405183e22c945a887570ebe1d74109820b0fc21bdc15e8046806f08a41b484c7002e012c0d3805103fe066c04a869b098e0da40b3806d026a04ec01b842f086a046435d83f1083e02dc22640958d36131c1b08369002e012c0cd8009049602ec08a82d9012a10d4230818f012610ba028c2bf03e217fc4f181bf04421d741c9880b0dee03fc0288b3084c3005c0258229139a094212fc5bb0043008446d425d802e292212dc0171469046e195811b1549026e04d822884ab0174114415b82b60c4a0a4c9cf0fda0522128c24d14862202013c32703d60bb44558027041e06fc2b989c1073a1554082411781ce045a126c2f714810826564882104121232125c0f30645035603680d502d1091e0fa8c2300d909160d8840d070108fe0f585bb0bf60f2a015c02b113d08e600b804b809624a20e9c13503a508de2f385e5084104861518120825b0b64096422d827607d40b4835b04f20c4a03dc50d00f60e5462384370f761052115c081048104a60da8128845326640048898844b0224036418f862e04d404f4189933216e44ad4165801226820a9c45b06da0e940a9816506c2125c0c784ec813706241cf809a8443) (ReplayFast.packedGroup 6 0xc60188006823b080c0034119840e001a08bc11d000d04561a98006822705dc003410d83f6001a085c413000d03f607e8006821308d40034103847a001a080c4bb000d0006000800681ff073400340f98abe001a07bc1ed000d03d60b5800681cb14a400340e38892001a070c357000d037e10f800681b30bc40034005800a001a06bc3e3000d03561a4800681a30f0400340c58816001a060ca8d000d02fe1dc8006817b0f8400340bb8706001a05ac363000d02c623b8006815b0fb400340ab8182001a054c0c5000d00b60168006814b02ac003406580ca001a050c931000d027e510800681231e94003408d9ad6001a045cc61000d01fe606800680ef2e8400340758016148a036cac5000d01ae14f800680c3182c00340578b0a001a028c1f9000d012e1d78006808b0a0c00340418c22001a01cc3b1000d00de1db80068053160400340278b0e001a00cc3ab000d00360da84cf083610340b389ed0176086c05e84de801715ac003c045000e002c44980070071002e114800b01ea0142005c2390032012c0058009001a1b2c0458040801701440058007004e08a444e8029077a24443ab8691138e282c1778a910d8a040c40d898b0a2a043414b4029913a0144114804b1342009c43b81eb0016015c4c5851b00c2256c25a8037141600a406e8b2500d61d7a01bc00b004e1d5c3ec814a8053009c25a804b134221dc01482a70fb61fb43f289f3003208a41a085ef02c2117401b4029938e009c21e80190472022c34d8321045216ec0f5800b0a0e13e41a085ef057600a410483931a8206bc3f98b350fc202ca030c0071466006411c808b0d361ae41b98315003e0cba02bc0190472022c34d8321004e12fc0a98076809708a411c800b004e129c41889f301fe0942005c239001601164a38009111100fe0e780ca804b10340d281ab05a20d6c04f81b702b60a1a005c0250016011401f889f004e1a141148019113a17ec2238511032a34e444a851b0ffe060c446845109a2122201fc00b001200fc00785f7045101160038983045217dc028400b8016009600c840d004a227405a804180ea1ae2012c025003210340138229034e106c0048035044a07044888b3f13161aec5fa85ef02c220fc41b845d13e61fb412880378b760552012c6a1000e00644c0815102e9002e128800b10ee0024420400b803200fc11481eb004e014c012800b0032001c449889d112a065469c4025800e00fc01382290a360094257800b112616ec2fd8197106e2ce2012c03f0032009c11481eb00a6146c34285bb004a17ec349843d104e32c427b85050c3e00a459c8205107e04240c64029845216ec01382cb059a015c40987491661009600c8911081a001c0058893113a22340ca83f709a20df405d400b8032001c013800901222602003c007006e039c0138051045216ec0f580170096002c365806112221a4419384e50b1a1d5c3af875d0fee1a543df89bd005230ec57e8201095e1e3c1e3885308ce009444640298452009c02881eb0b7600dc0738061122213943ae89bd183e1d5c5058c35064e1dbc0bc875f0fc21efc34a86910a060dfc014847b140208140988041008a0b3a030c0170096001c00586cb006e039c0138503045201440f582fb0162334408b8b25111a0f343af88950f7e109201fc165113d00de00c8007002e012c00586cb081a1ae417d80748017001c005800d8012227a003c019000e039c013850300a22a7c43b894704522c943ab875f0eba10c437d87bf0fc226f43d885bb01ca307c19a800d0d1e07a43828037011a064c216807e806f1a3c11485bb004e0f5c0dc8bad0332192c35f8540801b002c4d08019004e014400389470452039c59287570ede1d7c3df80170096045c2dd85030eba26f419a8a9f183e03e44888877007e256c212898b06d2227408987b10fc210c4505808b001a080401b82290b7608bc0138c3303722eb405081990c960d6c2a0861d0a2a0a82006ca0b0546009a003c019113a005c02581a7004e002c0288a9f1342022c43b8947045216ec01f800700c22444647800d0eb21fb459280e1043a03da006c765106e00341474007804e11a40058051128e21dc00c803f045216ec54f89a1002e012c0038e6d00da1d643f6821d164a0b8c070846f08ea35042ba85fd0c9e155c1da86e30dbe146438787790e2e0cfc147812f107e042c0c6406d913a069c00c808b04521d943fc8837029e0034147891100c31a6c096824b006900fe013822907d202940304007804e014454f8877002e001c17187570ebe271c21887e11356003429f81730add001e11483f9004e002c02885bb153e21dc4a38017007e26ec3f682c70a5e001c237839d00da1a3c054406d8016005c114802700321a4c3898557076a1b8c28c87790e1e0cfc147812f107a1f842b7403f804e002c0288877128e005c3b287db106e26ac151800d189214fc05680a902e61a4c1bb400d92b6227401385150a36262c21585470869002e1148051007e07ac01385010d0a01b4005800d0bf60ad444680d902920e4c412882b10121fbc55c8b0d06b20d542a883f5112a131405f83690c3a05141f7406d801200fe02880270a021a143508229128e21dc54f8243020216ec15a80d902920e741d0882b05ce20dc3f780e103be0a8c071402781be009c44980df004e))) (q (q (ReplayFast.packedGroup 6 0x244428a8068800b268434280031302251c43b807911b60014488832904f6018c5a180c9138e1dbc06584fb0015001600288db0d0a0fec0018981000e09ec5a1811703620c0c06980350032092c12b810d0501001646d8685000626044a3887709c60014488832904f6018c5a180c9138e1dbc065800b8a160bbc4db82af16f9001646d868507f6000c4c080070d3e09ec5a180d3001606c4081813b02ce020c0028316807f000402086b4807b14cc01b40398a660462019c00301b200fa00cc26506b60212005c19d0031001e00b80031302251c43b8039000e256c005891103fe1a4403c88db15ba16fc3ab80af138e1dbc50582ef06122fd4090400b80062604003895b096e00e400583fb128e227417b88db03ca0afc2df80330a06039c19b8b51058e0d7459987410fb620dc328824108da0202019c3fb05ee236c15f81e5068a00040d386bb008200ca003c0390006260406c83d501aa001c48881ff0d2200f44c5836106d2055a01ec69108a62fd441f8837107a1ddc38987b3154a24bc211824f07921e4403a40078016039401c800307f6260403c88db03ca0afc003898b034222740d38033868a000403f86bb15b217bc09d810302ce01cc01980dd092e0b9c18d875d04921d4c1384039801603f41fd400b80160fea014cc910d49002e00e88db000626044d08501007a115c4d0801d11b6000c4c08685168614044a3887701922444014895b0086002c01c898a801710f42df84b70d0a1404229851b0c6618fc3968a65104e237c3a187bb073617cc1ec852f18ce002a01cc039021a047412587fd08c604dc16d8b0a80730d840d380d90072092c08f812d05b2095c0eb86610d3e0dac05b4043834e000c06c803901e6092c01fc10d014100e62068034801b0d8421e85bf096e1a145a1850116be018c09e840710621e6c3ed8809041a05f40068a848053251c46d88770006260428080c912221a145a180d907aa035401c898b08a612c428d86330d261eec4fc8047012e110c1c988270bde00a201ec01d060500e606c80d5018a108405f812d044e0a7201bc001004f066c35c401b808a02b2006c0d9060a0c7c1e1861d1656333415b8376800f00340034019827608b40d581a506b6026a006c0d901aa0252003c36101b203541b481c701ad000e0138009004e003400184cf00ca006424f803f07f614cc0da805d000e04a4158853b0e3a0f3c488851501ba00f446d806908e5000e00c895b001a10f401f894710ee00041fd80490116006c01c88db00060afc01b898b009a3334326861f0c0a010c10889108087146c3488bf50992016441f820f09f2013a01bc03f001a0064234832d004e12fc22d80371222010c1344049801a00641fd895b087a251c43b803f0002138c024898b0a3600e446d8003057e0134666864d0c3e17bc302801b0d760d144888bf5099220fc107804f93e602e4239404d857e079425a851b100e204c40889c704161d243f08459016608ac0f9403980720fea024c00d07f600fc01384bf006e070414c80391222037446d869108e612143ab4019804e027400c403d81c2009c26784090e3a101407c822300a2012200cc03f001a009c00c84d301aa034407280f5157e0d3201bc02701b212fc1b0845b006e024401e403f87f603f4006403d804e036425f8361011e02da01cc2f7004d00de22e816f010e0244202400d928e0032013c239004e000444e8359016a036417c86cb0d0205b40e383f3060a027c0e84027913a019c44f8685006e17bc17c88810272007c022806b122237fc34f8026806f227444f80bd03b2049c44e810b007202f401e81d9016a0d640338219113e222442080d905f204340e3880302da06cc029867d06f20dcc07889110e3a0b4a018c2f900cd009e01382f906b202d406c80d302fe0fcc1c6816f0029009e01b811d0161007e1ac80b501b214442cf8824803700040cd86ba801f018410a400d8472268444e801b001a09ec007400d899e003400f810d0149007e19d86850126236c349802701ba007c0e281bd0eae26dc3b7882b15621a1c1fe85ef00de04144884027899e036407681170156009c04680d9014a338443a825903ae0d9c1c7400d899e106c060800c8037227443b801b03b206cc09380530836069c2068030803721dc06c846901a2256c00d83390c0609ec0938ab111b607840f78831105e038403680df13e61f8402b82e50072037416085e502221ff406380eb0a120a9c0fe401b81a2256c00d833b072e1424418882f13e61f8417282a701ba07f200dc41b034e0bdc206801b065200c601a89108037236c00180d112b610f443b868508d200c45588b23104a20c44e389f30e920b8c17281dd0462006a018c41b034e103401f88db044a03444ad843d10ee036423485ef0be604540138393009e12bc25a871d1036262c0a68ad9016e373c018804d01921ff46608910809f000c43b8469009e2094418882b138e27cc3a4879d05c60b941f381dd0466006a027c1a710ee1a145af82b91b9e013c4c58da1020e016a01fc87701b203dc05585ef006a138c5588911007e2092055c05701560232049c35f146900c607784bf06c2043c303871d024a10bc04980308207067409d8168810f1a7c0814007810e001a097c13f000d01be0378006813b0274003400b8016060206dc0db000d) (ReplayFast.packedGroup 5 0x18042a2882c8017000c31087f71416050401783e4800f000444640058006003c44e800112b600142d980070016268401d82ff08d2051a005c0030d0a111c16f4007800600e44d0868509060932002c03d000900060018001000e1b2c03b82e105f6002c08c80111102079415f85b5001a35441428002801b0004006800680230be4000c003000e003c000803d007200740a388da801f000c4a388770c42003c00e801111b5003e07e80068003001c299803f000203fc265800f0351002e17c802c800f001c004800a8023085c0f282bf0b6a08ec39f87410e861fdc02f87591016029c13689e28017227c0058071000d002e1b88002800f2274002c2f711b6000c1b889a0800700140338003000a001c0048359016a0be4365868102120464257800b01c6075400a810100260cdc6a8850305ca1d7c3df8481072602c400881cb054a0b72009c007000a003600086cb004d002e00280070d96046400182f90212002401b83cd0016068444a400b800a000c07d4007800a019c009800b000e005444f8005016a000c17c80bb0046002c1af833b11022224420800d1119004e003800b113e00141d68003001635440e44007800a000c033800b000e14dc17c8108801700240024007800e004c005889f000a019c00b80b506723494444884105f22254446800d1101004e00380050006019c17c80e30786005444f8889108222040f1888d0a021a1425b843d01922444009811d016202f41c985ef00520f7a009c40d000a02d40098033008a02241ff8025026e05a200ac0031125001e0038015113e09ec440401580620012005c00500ce000c4c1827b0041001e0028067016a036400d8007081a002c00980cf002a227c4448841110215f40028359016a036c031401585f20012009c005016a036400982db05b20e2c1c6801e802700141ac80d9002a03340b78012802b001405a80d900321a7434f8113002a0e2c00fc12f07e500660028359025a1262005c0d9000a02d4003801b000624cc43189830016033c00f80530bde076405e400b800a0d6400180d9082204b440782db019a05bc09140078096047402b4005928e21dc003800301b20fec00280010a6600e401e803f066e002c4ad801901162b6435b81910152176448885ab01c21a4446d82bf03ca278c04c87570eba083c3b786f70ea6352c120817b00aa04aa00cc00b12b6001c1fd8005007200f4001898101ce22742998001128e21dc271812905621ad44c589110bde114c259807b0966114c19b80e7180621843ab875f020e1dbc3df890f0235002e00383fb000a22740da8039007a0cdc26c82f711b6278c29982b10a76)) (q (ReplayFast.packedGroup 2 0xecc66640018006001c2d9843d0c420004002835f001e2224420889f11261a1400684b70a02233c17c8a290be6220428e85191b5a050c03e8ccd0e62201c40488111376273c3f0852f094e2a140058da1033e01541cd80e901461ba2007c6cb023100060018001000a030c31b843b000d0036001868502be) (ReplayFast.packedGroup 1 0x8e4000800900090006001800500020be401583711101000600180050c42001c2d9800105f2220415f81e5042e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h26 h27 h31 h56 h58 h60 h63 h64 h92 h110 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,(R u101 Z1891 101),(R u56 Z2767 56)⟩,⟨⟨Z284,(R Z3940 u12 12),Z284,Z284⟩,Z1123,(R Z2143 u58 58),(R Z3099 u122 122)⟩,⟨⟨(R Z492 u90 90),Z4053,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u92 (R (R Z1442 u90 90) u91 91) 92),Z2341,Z3352⟩,⟨⟨(R u71 Z739 71),(R Z4137 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1656,(R Z2588 u122 122),Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,Z944,(R Z1957 u110 110),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,(R u71 Z1167 71),Z2198,Z3158⟩,⟨⟨(R u92 Z589 92),Z4071,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1502,(R u63 Z2401 63),Z3443⟩,⟨⟨(R Z780 u12 12),(R Z4165 u60 60),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1732,Z2642,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3895 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z996 u28 28),(R u56 Z2030 56),(R u56 Z2878 56)⟩,⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1196,Z2255,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4092,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1528,(R Z2459 u64 64),Z3509⟩,⟨(R u1 Z817 1),Z1763,Z2675,Z3715⟩⟩,⟨⟨⟨Z184,Z3920,Z184,Z184⟩,Z1067,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R u26 Z450 26),Z4002,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2274,Z3321⟩,⟨⟨Z690,Z4115,Z690,Z690⟩,Z1620,(R u121 Z2519 121),Z3570⟩,⟨(R u26 Z869 26),Z1840,(R u37 Z2716 37),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z914 u90 90),(R u101 Z1901 101),Z2771⟩,⟨⟨Z293,(R Z3946 u12 12),Z293,Z293⟩,Z1127,(R (R Z2166 u110 110) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z512 27),Z4057,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R Z1470 u25 25) u31 31),Z2345,Z3384⟩,⟨⟨(R u71 Z746 71),Z4142,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z964 u91 91),(R u37 (R u7 Z1974 7) 37),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z341 7),Z3966,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2220,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z602,(R Z4076 u60 60),Z602,Z602⟩,(R u26 Z1507 26),(R Z2432 u127 127),Z3452⟩,⟨Z795,Z1751,Z2646,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R Z2058 u120 120),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z389 1),Z3986,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1200 56),Z2259,Z3302⟩,⟨⟨Z656,(R Z4098 u60 60),Z656,Z656⟩,Z1535,(R Z2483 u110 110),Z3515⟩,⟨(R u65 Z843 65),Z1788,Z2682,Z3722⟩⟩,⟨⟨⟨Z188,Z3924,Z188,Z188⟩,Z1080,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u26 Z460 26),Z4006,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R u26 (R Z1313 u25 25) 26) u58 58),(R u37 Z2291 37),Z3325⟩,⟨⟨(R Z702 u110 110),Z4120,(R Z702 u110 110),(R Z702 u110 110)⟩,(R (R Z1630 u31 31) u64 64),(R u121 Z2532 121),Z3577⟩,⟨(R u26 Z878 26),Z1848,(R u101 Z2734 101),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R u37 Z1910 37),Z2796⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3950 u12 12),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2170,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z540 u91 91),(R Z4062 u60 60),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1489,Z2349,Z3390⟩,⟨⟨Z761,Z4148,Z761,Z761⟩,(R u101 (R u65 Z1704 65) 101),Z2613,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 (R u71 Z2000 71) 101),(R u56 Z2860 56)⟩,⟨⟨(R u71 Z361 71),Z3970,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1184,Z2224,Z3188⟩,⟨⟨(R Z621 u5 5),Z4083,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u26 Z1513 26),Z2437,Z3470⟩,⟨Z800,Z1755,Z2651,Z3672⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R Z1046 u5 5),Z2064,(R u57 Z2924 57)⟩,⟨⟨(R Z410 u25 25),Z3990,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1210,Z2263,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z674,Z4105,Z674,Z674⟩,Z1542,Z2488,Z3530⟩,⟨(R u65 Z851 65),Z1814,Z2689,Z3746⟩⟩,⟨⟨⟨Z192,Z3928,Z192,Z192⟩,Z1099,Z2128,(R u121 Z3039 121)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R u101 Z2317 101),Z3331⟩,⟨⟨(R u7 Z707 7),(R Z4126 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u92 Z1638 92),(R Z2562 u58 58),Z3591⟩,⟨(R u26 Z882 26),Z1866,(R u56 Z2754 56),Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3837,Z35,Z35⟩,(R u27 Z928 27),(R u101 Z1934 101),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z330 71),(R Z3954 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2185,(R u121 Z3137 121)⟩,⟨⟨(R u92 Z580 92),Z4067,(R u92 Z580 92),(R u92 Z580 92)⟩,Z1497,(R u63 Z2385 63),Z3425⟩,⟨⟨Z773,(R Z4155 u60 60),Z773,Z773⟩,Z1726,(R Z2619 u59 59),Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u56 Z2025 56),(R u56 Z2866 56)⟩,⟨⟨(R u71 Z365 71),Z3974,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1191 56),Z2250,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z632,Z4088,Z632,Z632⟩,(R u26 Z1518 26),Z2448,Z3500⟩,⟨Z805,Z1759,(R u56 Z2659 56),Z3708⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3914,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1056,(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z424 65),Z3994,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),Z2267,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z679,Z4109,Z679,Z679⟩,Z1581,(R u57 Z2499 57),Z3564⟩,⟨Z864,Z1822,Z2700,Z3758⟩⟩,⟨⟨⟨Z264,(R Z3934 u60 60),Z264,Z264⟩,Z1112,(R Z2138 u58 58),Z3095⟩,⟨⟨Z484,Z4015,Z484,Z484⟩,(R u92 Z1438 92),Z2333,Z3336⟩,⟨⟨(R u7 Z720 7),Z4132,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u92 Z1645 92),(R Z2567 u58 58),Z3601⟩,⟨Z894,(R u37 Z1885 37),Z2760,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,(R u101 Z1892 101),(R u56 Z2768 56)⟩,⟨⟨Z287,(R Z3941 u12 12),Z287,Z287⟩,Z1124,Z2145,Z3105⟩,⟨⟨Z493,Z4054,Z493,Z493⟩,(R u92 (R (R Z1444 u90 90) u91 91) 92),Z2342,Z3353⟩,⟨⟨(R u71 Z740 71),Z4138,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,Z947,(R u37 (R u7 Z1962 7) 37),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z336 7),Z3961,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1169 71),Z2217,Z3166⟩,⟨⟨(R u92 Z591 92),Z4072,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1503,Z2404,Z3445⟩,⟨Z785,Z1734,Z2643,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3896 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1001 92),(R u56 Z2031 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z370 71),Z3983,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u56 Z1197 56),Z2256,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,Z1529,(R Z2460 u64 64),Z3510⟩,⟨(R u1 Z823 1),Z1765,Z2676,Z3716⟩⟩,⟨⟨⟨Z185,Z3921,Z185,Z185⟩,(R Z1072 u69 69),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R u26 Z457 26),Z4003,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2276,Z3322⟩,⟨⟨Z699,Z4116,Z699,Z699⟩,(R (R Z1627 u28 28) u31 31),(R u121 Z2523 121),Z3572⟩,⟨(R u26 Z873 26),Z1842,Z2722,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z916 u90 90),(R u101 (R Z1904 u69 69) 101),Z2784⟩,⟨⟨(R Z296 u69 69),(R Z3947 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R Z2167 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z515 u12 12),Z4058,(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1473 u25 25) u31 31),Z2346,Z3385⟩,⟨⟨(R u71 Z749 71),(R Z4144 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2594,Z3620⟩⟩,⟨⟨⟨Z61,Z3876,Z61,Z61⟩,(R Z968 u91 91),(R u101 (R u71 Z1988 71) 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u7 Z342 7),Z3967,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),Z2221,(R Z3183 u58 58)⟩,⟨⟨Z605,Z4077,Z605,Z605⟩,Z1508,(R Z2434 u127 127),Z3456⟩,⟨Z796,Z1752,Z2647,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1025,(R Z2060 u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u1 Z392 1),Z3987,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u56 Z1201 56),Z2260,Z3303⟩,⟨⟨Z664,Z4099,Z664,Z664⟩,Z1536,(R Z2484 u110 110),Z3521⟩,⟨(R u65 Z845 65),Z1791,Z2683,Z3724⟩⟩,⟨⟨⟨Z189,Z3925,Z189,Z189⟩,Z1089,Z2122,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z462 u12 12),Z4007,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2299,Z3326⟩,⟨⟨(R Z703 u110 110),Z4121,(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2541,Z3578⟩,⟨(R u26 Z879 26),Z1850,(R u101 Z2736 101),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z922 27),(R u37 Z1913 37),Z2797⟩,⟨⟨(R u71 Z320 71),(R Z3951 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),Z2177,(R u57 Z3123 57)⟩,⟨⟨(R Z545 u91 91),Z4063,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1494,Z2351,Z3408⟩,⟨⟨Z762,(R Z4150 u60 60),Z762,Z762⟩,Z1712,(R Z2615 u59 59),Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,Z973,Z2011,(R u56 Z2862 56)⟩,⟨⟨(R u71 Z362 71),Z3971,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1186 56),Z2225,Z3193⟩,⟨⟨(R Z625 u5 5),Z4085,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1515,Z2439,Z3472⟩,⟨Z802,Z1756,(R u56 Z2653 56),Z3674⟩⟩,⟨⟨⟨Z154,Z3908,Z154,Z154⟩,(R Z1049 u5 5),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z3991,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1220,Z2264,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z675,Z4106,Z675,Z675⟩,Z1546,(R u57 Z2490 57),Z3531⟩,⟨(R u65 Z853 65),Z1817,Z2693,Z3752⟩⟩,⟨⟨⟨Z247,Z3929,Z247,Z247⟩,Z1102,Z2130,(R u92 Z3085 92)⟩,⟨⟨Z477,Z4011,Z477,Z477⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2325 u110 110),Z3333⟩,⟨⟨(R u7 Z710 7),(R Z4127 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1639 92),(R Z2563 u58 58),Z3593⟩,⟨(R u26 Z884 26),Z1868,(R u56 Z2755 56),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z932 27),(R u101 Z1937 101),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z331 71),(R Z3955 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1161 71),Z2188,(R u121 Z3138 121)⟩,⟨⟨(R u92 Z584 92),Z4068,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1498,(R u63 Z2388 63),Z3427⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1727,Z2627,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z992 u28 28),Z2026,(R u56 Z2869 56)⟩,⟨⟨(R u71 Z366 71),Z3975,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1193,Z2251,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z635,Z4089,Z635,Z635⟩,(R u26 Z1519 26),Z2453,Z3501⟩,⟨Z809,Z1760,(R u56 Z2660 56),Z3710⟩⟩,⟨⟨⟨Z178,Z3915,Z178,Z178⟩,Z1058,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨Z436,(R Z3996 u60 60),Z436,Z436⟩,(R u121 Z1280 121),Z2268,Z3317⟩,⟨⟨Z680,(R Z4111 u60 60),Z680,Z680⟩,Z1582,(R u57 Z2503 57),Z3566⟩,⟨Z865,Z1831,(R u37 Z2703 37),Z3759⟩⟩,⟨⟨⟨Z267,Z3935,Z267,Z267⟩,Z1115,(R Z2140 u58 58),(R u92 Z3096 92)⟩,⟨⟨(R Z487 u90 90),Z4050,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u92 Z1439 92),Z2335,Z3337⟩,⟨⟨(R u7 Z723 7),Z4133,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u92 Z1650 92),Z2579,Z3604⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u56 Z2764 56),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z911 u90 90),(R u101 Z1898 101),(R u56 Z2769 56)⟩,⟨⟨Z290,(R Z3944 u12 12),Z290,Z290⟩,Z1125,Z2152,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u27 Z505 27),Z4055,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1447,Z2343,Z3372⟩,⟨⟨(R u71 Z742 71),Z4140,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,(R u37 (R u7 Z1971 7) 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u7 Z339 7),Z3964,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),Z2218,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z594,Z4073,Z594,Z594⟩,(R u26 Z1505 26),Z2409,Z3446⟩,⟨Z787,Z1749,Z2644,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1011 92),Z2048,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z386,Z3984,Z386,Z386⟩,(R u56 Z1198 56),Z2257,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z653,Z4094,Z653,Z653⟩,Z1530,(R Z2461 u64 64),Z3512⟩,⟨(R u1 Z827 1),Z1773,Z2677,Z3718⟩⟩,⟨⟨⟨Z186,Z3922,Z186,Z186⟩,(R Z1075 u69 69),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z458,Z4004,Z458,Z458⟩,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R u37 Z2278 37),Z3323⟩,⟨⟨(R Z700 u110 110),Z4118,(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u121 Z2525 121),Z3574⟩,⟨(R u26 Z875 26),Z1843,(R u101 Z2729 101),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,Z1905,Z2786⟩,⟨⟨(R u7 Z304 7),(R Z3948 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R (R Z2168 u110 110) u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z520,Z4059,Z520,Z520⟩,Z1485,Z2347,Z3386⟩,⟨⟨(R u71 Z751 71),Z4145,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2607,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z969 u91 91),(R u101 (R u71 Z1997 71) 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u7 Z343 7),Z3968,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1177,Z2222,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z609,Z4079,Z609,Z609⟩,(R u26 Z1511 26),Z2435,Z3467⟩,⟨Z797,Z1753,(R u56 Z2648 56),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,(R Z2061 u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z3988,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 Z1202 56),Z2261,Z3306⟩,⟨⟨Z665,Z4100,Z665,Z665⟩,Z1540,(R Z2485 u110 110),Z3524⟩,⟨(R u65 Z847 65),Z1799,Z2687,Z3733⟩⟩,⟨⟨⟨Z190,Z3926,Z190,Z190⟩,Z1091,Z2124,(R u121 Z3027 121)⟩,⟨⟨Z467,Z4008,Z467,Z467⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),(R u101 Z2313 101),Z3327⟩,⟨⟨(R Z704 u110 110),Z4122,(R Z704 u110 110),(R Z704 u110 110)⟩,(R (R Z1632 u28 28) u64 64),Z2547,Z3579⟩,⟨Z880,Z1856,Z2748,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,Z924,Z1931,Z2798⟩,⟨⟨(R u71 Z321 71),(R Z3952 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1141 7),Z2179,(R u57 Z3124 57)⟩,⟨⟨(R u92 Z575 92),Z4065,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1495,Z2382,Z3412⟩,⟨⟨Z768,Z4151,Z768,Z768⟩,Z1723,(R Z2616 u59 59),Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,Z974,Z2022,(R u56 Z2863 56)⟩,⟨⟨(R u71 Z363 71),Z3972,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1187,Z2228,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z628,Z4086,Z628,Z628⟩,Z1516,Z2442,Z3488⟩,⟨Z803,Z1757,(R u56 Z2654 56),Z3675⟩⟩,⟨⟨⟨Z157,Z3909,Z157,Z157⟩,Z1051,(R u57 Z2070 57),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z418 65),Z3992,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1222,Z2265,(R Z3313 u127 127)⟩,⟨⟨Z676,Z4107,Z676,Z676⟩,(R Z1547 u90 90),(R u57 Z2493 57),Z3534⟩,⟨(R u65 Z856 65),Z1818,(R Z2696 u120 120),Z3756⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,Z1105,Z2132,(R u92 Z3087 92)⟩,⟨⟨Z479,Z4012,Z479,Z479⟩,(R (R (R u27 (R Z1367 u25 25) 27) u31 31) u59 59),Z2330,Z3334⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1642,(R Z2565 u58 58),Z3594⟩,⟨Z887,Z1869,(R u56 Z2757 56),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z935 27),(R u101 Z1938 101),Z2806⟩,⟨⟨(R u71 Z332 71),(R (R Z3957 u12 12) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1163 71),(R Z2191 u59 59),(R u121 Z3149 121)⟩,⟨⟨(R u92 Z586 92),Z4069,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1500,(R u63 Z2392 63),Z3428⟩,⟨⟨Z778,(R Z4159 u60 60),Z778,Z778⟩,Z1729,Z2630,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z994 u28 28),(R u56 Z2028 56),(R u56 Z2871 56)⟩,⟨⟨(R u71 Z367 71),(R Z3977 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1194,Z2252,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z644,Z4090,Z644,Z644⟩,Z1520,(R Z2456 u64 64),Z3505⟩,⟨Z811,Z1761,Z2663,Z3712⟩⟩,⟨⟨⟨Z181,Z3916,Z181,Z181⟩,Z1060,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨Z440,Z3997,Z440,Z440⟩,(R (R Z1282 u90 90) u91 91),Z2269,Z3318⟩,⟨⟨Z683,Z4112,Z683,Z683⟩,(R (R Z1604 u91 91) u127 127),Z2511,Z3568⟩,⟨(R u26 Z866 26),Z1833,(R u37 Z2710 37),Z3760⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3936,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1120,(R Z2141 u58 58),(R u92 Z3097 92)⟩,⟨⟨(R Z489 u90 90),Z4051,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u92 Z1440 92),Z2339,Z3339⟩,⟨⟨(R Z728 u31 31),Z4134,(R Z728 u31 31),(R Z728 u31 31)⟩,(R u92 Z1651 92),Z2580,Z3613⟩,⟨Z902,(R u101 Z1889 101),(R u56 Z2765 56),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z912 u90 90),(R u101 Z1899 101),Z2770⟩,⟨⟨Z291,(R Z3945 u12 12),Z291,Z291⟩,Z1126,(R (R Z2164 u110 110) u122 122),(R u57 Z3110 57)⟩,⟨⟨(R u27 Z509 27),Z4056,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R Z1469 u25 25) u31 31),Z2344,Z3382⟩,⟨⟨(R u71 Z745 71),Z4141,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,(R u37 (R u7 Z1973 7) 37),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z340 7),Z3965,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),Z2219,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,(R u26 Z1506 26),Z2421,Z3449⟩,⟨Z791,Z1750,Z2645,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,Z2055,(R u56 Z2882 56)⟩,⟨⟨Z387,Z3985,Z387,Z387⟩,Z1199,Z2258,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z654,(R Z4097 u60 60),Z654,Z654⟩,Z1534,(R Z2482 u110 110),Z3514⟩,⟨(R u65 Z840 65),Z1787,Z2681,Z3719⟩⟩,⟨⟨⟨Z187,Z3923,Z187,Z187⟩,Z1076,Z2112,(R u121 Z2943 121)⟩,⟨⟨(R u26 Z459 26),Z4005,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u37 Z2285 37),Z3324⟩,⟨⟨(R Z701 u110 110),Z4119,(R Z701 u110 110),(R Z701 u110 110)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u121 Z2529 121),Z3575⟩,⟨Z877,Z1844,(R u101 Z2732 101),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z919 27),(R u37 Z1907 37),Z2788⟩,⟨⟨(R u7 Z314 7),(R Z3949 u12 12),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1132 7),(R (R Z2169 u110 110) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z523,Z4060,Z523,Z523⟩,Z1487,Z2348,Z3388⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,(R u101 (R u65 Z1703 65) 101),Z2610,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u101 (R u71 Z1999 71) 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u7 Z344 7),Z3969,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,Z2223,Z3186⟩,⟨⟨Z615,Z4080,Z615,Z615⟩,(R u26 Z1512 26),Z2436,Z3469⟩,⟨Z798,Z1754,Z2650,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R Z2062 u120 120),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z402 1),Z3989,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1209,Z2262,Z3309⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,Z1541,(R Z2487 u110 110),Z3525⟩,⟨(R u65 Z849 65),Z1813,Z2688,Z3735⟩⟩,⟨⟨⟨Z191,Z3927,Z191,Z191⟩,Z1098,Z2126,(R u121 Z3028 121)⟩,⟨⟨Z470,Z4009,Z470,Z470⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),(R u101 Z2316 101),Z3328⟩,⟨⟨Z705,Z4123,Z705,Z705⟩,(R u92 Z1637 92),Z2557,Z3589⟩,⟨(R u26 Z881 26),Z1865,Z2753,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z926 27),(R u101 Z1932 101),Z2799⟩,⟨⟨(R u71 Z327 71),(R Z3953 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1145 7),Z2183,(R u121 Z3136 121)⟩,⟨⟨(R u92 Z578 92),Z4066,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1496,Z2383,Z3424⟩,⟨⟨Z772,Z4153,Z772,Z772⟩,Z1724,(R Z2618 u59 59),Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,(R u56 Z2023 56),(R u56 Z2865 56)⟩,⟨⟨(R u71 Z364 71),Z3973,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1189 56),Z2234,(R Z3206 u122 122)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,(R u26 Z1517 26),Z2444,Z3491⟩,⟨Z804,Z1758,Z2657,Z3707⟩⟩,⟨⟨⟨Z160,Z3910,Z160,Z160⟩,Z1054,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z421 65),Z3993,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1233 u120 120),Z2266,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z678,Z4108,Z678,Z678⟩,(R Z1552 u90 90),(R u57 Z2497 57),Z3563⟩,⟨Z859,Z1819,(R Z2698 u120 120),Z3757⟩⟩,⟨⟨⟨Z262,(R Z3933 u60 60),Z262,Z262⟩,Z1108,Z2135,(R u92 Z3088 92)⟩,⟨⟨Z481,(R Z4014 u60 60),Z481,Z481⟩,(R u92 Z1437 92),Z2332,Z3335⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u92 Z1644 92),(R Z2566 u58 58),Z3596⟩,⟨Z891,Z1870,Z2758,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z940,(R u101 Z1941 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3958 u12 12),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),(R Z2193 u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u92 Z588 92),Z4070,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u26 Z1501 26),(R u63 Z2394 63),Z3430⟩,⟨⟨(R Z779 u12 12),Z4160,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1731,Z2641,Z3656⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,(R Z995 u28 28),Z2029,(R u56 Z2875 56)⟩,⟨⟨(R u71 Z368 71),Z3978,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1195 56),Z2253,(R u63 Z3225 63)⟩,⟨⟨(R Z647 u69 69),Z4091,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1524,(R Z2458 u64 64),Z3508⟩,⟨(R u1 Z814 1),Z1762,(R u56 Z2666 56),Z3713⟩⟩,⟨⟨⟨Z182,Z3919,Z182,Z182⟩,Z1064,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R u26 Z446 26),Z4001,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u26 Z1305 26),Z2270,Z3319⟩,⟨⟨Z689,Z4114,Z689,Z689⟩,Z1606,(R u121 Z2516 121),Z3569⟩,⟨Z868,Z1839,(R u37 Z2712 37),Z3761⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3939 u12 12),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1121,(R Z2142 u58 58),(R u92 Z3098 92)⟩,⟨⟨(R Z490 u90 90),Z4052,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u92 (R (R Z1441 u90 90) u91 91) 92),Z2340,Z3341⟩,⟨⟨(R u71 Z733 71),Z4135,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1652,Z2586,Z3614⟩,⟨Z903,(R u101 Z1890 101),(R u56 Z2766 56),Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
