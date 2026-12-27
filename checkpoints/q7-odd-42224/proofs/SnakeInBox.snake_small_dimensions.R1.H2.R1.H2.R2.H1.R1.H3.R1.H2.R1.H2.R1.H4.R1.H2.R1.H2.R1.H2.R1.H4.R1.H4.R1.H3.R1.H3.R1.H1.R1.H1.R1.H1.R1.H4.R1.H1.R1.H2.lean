import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2458079 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10469629980) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 1925327) (lf 13651140118577370775602)) (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (lf 3691405331) (lf 1794139) (lf 9445881521099734106302)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224218816401005428890) (lf 59930430971941) (lf 3522869)) (node (lf 95119098552483) (lf 140200551833775) (lf 132507057873125) (lf 3473789))) (node (node (node (lf 78582687194285503361908741) (lf 13892911144) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719403) (lf 1695823) (lf 974903)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 1387141674136010772) (lf 1843357) (lf 1157564758318907584)) (node (lf 2214846487) (lf 139101174472891) (lf 131407277777123) (lf 3178821)) (node (lf 6641602578041397330052) (lf 141300197744801) (lf 9298240007368016167116) (lf 12080701492))) (node (node (node (lf 1368199) (lf 14362706006) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 132505178579089) (lf 8523849851)) (node (node (lf 99516339626117) (lf 16107044931) (lf 99516339626117) (lf 99516339626117)) (lf 11437512780695877238806) (lf 123710025162911) (lf 3211535)) (node (lf 35736342749213) (lf 139100905906333) (lf 7047274537) (lf 3408225)) (node (lf 127005875298467) (lf 1613893) (lf 140203773485231) (lf 15436144742))) (node (node (node (lf 918820095555379332) (lf 126455917625396) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390276241) (lf 14094467220) (lf 1711436586065690684)) (node (node (lf 48929945346069) (lf 16913129596) (lf 48929945346069) (lf 48929945346069)) (lf 106115288703145) (lf 17248821471) (lf 3178789)) (node (lf 2886000675) (lf 69823216705583) (lf 7449960491) (lf 3342703)) (node (lf 101716168335497) (lf 1044949476048404616) (lf 141303419347177) (lf 1695768)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (lf 12148170899) (lf 2056411) (lf 9408965512754617893054)) (node (node (lf 10478020867438799962132) (lf 139653412798566) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35738222026781) (lf 13134568224772871192612) (lf 3522871)) (node (lf 125905692565667) (lf 9371810785588483047582) (lf 130307900350637) (lf 3383707))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 7449468971) (lf 909391) (lf 17114783975)) (node (node (lf 12013723795) (lf 139650862661696) (lf 12013723795) (lf 12013723795)) (lf 103916265447573) (lf 1679517) (lf 3227907)) (node (lf 6375858207) (lf 103916399599773) (lf 9076870068535266394310) (lf 3195211)) (node (lf 1368103) (lf 9445602264933595545776) (lf 1957999) (lf 12886007872))) (node (node (node (lf 22541666230281) (lf 16107536496) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 132506252353681) (lf 8523833403)) (node (node (lf 810733704834072708) (lf 17047249022) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107859607) (lf 140202699579551) (lf 3178773)) (node (lf 53328528777241) (lf 35738356244535) (lf 7584161833) (lf 3539297)) (node (lf 8486322024707295297670) (lf 13758931077) (lf 9372026984762097385646) (lf 16912539772))) (node (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833297) (lf 103367511432038389123694614) (lf 17249050861)) (node (node (lf 10330573015638421454868) (lf 125358687682646) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105565532881064) (lf 1859683) (lf 3408169)) (node (lf 15235063971) (lf 106115691405471) (lf 15906726059) (lf 3482023)) (node (lf 6789194545579406164104) (lf 647245) (lf 9445818464107210014896) (lf 15435874328)))) (node (node (node (node (lf 1597587) (lf 139648446742556) (lf 1597587) (lf 1597587)) (lf 130304007577765) (lf 1712333) (lf 1859795)) (node (node (lf 14026940553) (lf 131953878499386) (lf 14026940553) (lf 14026940553)) (lf 12550824099) (lf 14967070875) (lf 141304358904033)) (node (lf 10537361557) (lf 68723570860061) (lf 1044961022799544484) (lf 3277119)) (node (lf 125905692598437) (lf 1441187619047702560) (lf 132507057823917) (lf 3539327))) (node (node (node (lf 13221666949) (lf 12081004596) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 1958095) (lf 16577781943)) (node (node (lf 29139004465171) (lf 14362001475) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571348) (lf 53332690034775) (lf 3449251)) (node (lf 14966595743) (lf 106115557138589) (lf 9076870068535266164902) (lf 3244369)) (node (lf 56628540137507) (lf 9445602263833815416992) (lf 110620845065368920025317422) (lf 1695879))) (node (node (node (lf 11342585993) (lf 102266661453876) (lf 11342585993) (lf 11342585993)) (lf 11216124835161333678096) (lf 1728659) (lf 16980598971)) (node (node (lf 84023517546408279781031942) (lf 15034081376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076653869361651925158) (lf 1843297) (lf 3424537)) (node (lf 53330676293657) (lf 35738356211759) (lf 16175145191) (lf 3457381)) (node (lf 57727649128457) (lf 13758931077) (lf 62129722695729) (lf 1409048))) (node (node (node (lf 1302663) (lf 13893025846) (lf 1302663) (lf 1302663)) (lf 132504104607889) (lf 1108007568553951382) (lf 14093884496544902529086)) (node (node (lf 32437539397651) (lf 139652339056726) (lf 32437539397651) (lf 32437539397651)) (lf 94905178115550791936065562) (lf 15772459235) (lf 3244331)) (node (lf 8338730055520019054755) (lf 140200686117047) (lf 15772442795) (lf 3252619)) (node (lf 8560118009301034123400) (lf 876623) (lf 9445818463007429755056) (lf 92369446043676)))) (node (node (node (node (lf 4630585349) (lf 102265856147496) (lf 4630585349) (lf 4630585349)) (lf 8707655931444491223180) (lf 13758931085) (lf 2023543)) (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 29140480991253) (lf 2072795) (lf 141304224686273)) (node (lf 12684894365) (lf 68723570810909) (lf 61029942616103) (lf 3440961)) (node (lf 99517413499013) (lf 141300197744829) (lf 139104127590605) (lf 10470088732))) (node (node (node (lf 188423) (lf 1409091) (lf 188423) (lf 188423)) (lf 16040452267) (lf 12396644407632502292496) (lf 966744)) (node (node (lf 10182728842672787832836) (lf 15301640259) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1499191) (lf 105785658223678075989245982) (lf 3547567)) (node (lf 12819095703) (lf 139101174472861) (lf 7047274597) (lf 3244383)) (node (lf 100617059377319) (lf 1614019) (lf 140203907735783) (lf 15033491552))) (node (node (node (lf 95117487743109) (lf 13893009460) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 1728709) (lf 16846250171)) (node (node (lf 118209782210711) (lf 15436734566) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 1585320401457250336) (lf 3326235)) (node (lf 123708011454621) (lf 69823350956063) (lf 132506789388457) (lf 3211631)) (node (lf 10920940892388331913224) (lf 8486466157489704943750) (lf 13577312605488242360368) (lf 12885426200))) (node (node (node (lf 927837191354318982) (lf 126456051843126) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959857203) (lf 6510288983) (lf 141304358953151)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 7010609527555859234970) (lf 15772442787) (lf 3391797)) (node (lf 29139809902597) (lf 105015911309471) (lf 68726792478821) (lf 3375485)) (node (lf 102816082665643) (lf 1679555) (lf 1007715) (lf 102265050841116))))) (node (node (node (node (node (lf 1106053) (lf 13892812828) (lf 1106053) (lf 1106053)) (lf 129205167055019) (lf 1794243) (lf 2056439)) (node (node (lf 3288604689) (lf 13087752250) (lf 3288604689) (lf 3288604689)) (lf 12282405043) (lf 6376087635) (lf 9445881521099733975230)) (node (node (lf 981886983952621714) (lf 139653278580836) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 13134568226422340206660) (lf 3359031)) (node (lf 99517145063587) (lf 140200551833759) (lf 139104396091627) (lf 3506557))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 663631) (lf 8523800679)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 103916265447603) (lf 16980385997) (lf 1157563658807279808)) (node (lf 2080595991) (lf 103916399665325) (lf 128108608643239) (lf 3195205)) (node (lf 8412490009117514285188) (lf 106115557171377) (lf 9298240007368016167084) (lf 12214919222))) (node (node (node (lf 1630343) (lf 15033794656) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 16175079633) (lf 8389615723)) (node (node (lf 10537312389) (lf 16107724912) (lf 10537312389) (lf 10537312389)) (lf 11437512784544503480342) (lf 140202833862815) (lf 3244303)) (node (lf 35736342749209) (lf 9298023808194401632412) (lf 7584161893) (lf 3473761)) (node (lf 127005875364007) (lf 1459208065340948484) (lf 140203773452463) (lf 16107044871))) (node (node (node (lf 647185) (lf 131953475846196) (lf 647185) (lf 647185)) (lf 132503030833321) (lf 1761367) (lf 208915598884924)) (node (node (lf 48930482233367) (lf 17046683727) (lf 48930482233367) (lf 48930482233367)) (lf 105565532897460) (lf 15101321377) (lf 3227943)) (node (lf 11208532131) (lf 96114251522628260181950494) (lf 16040960235) (lf 3375473)) (node (lf 128105521160357) (lf 127556637982856) (lf 141303419347153) (lf 14362001432)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 5436448837) (lf 2056419)) (node (node (lf 14026940557) (lf 123157785346106) (lf 14026940557) (lf 14026940557)) (lf 12550856883) (lf 1794203) (lf 141304359002353)) (node (node (lf 10478020867438799962124) (lf 138554572243056) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 68723839311931) (lf 13134568226422339960868) (lf 3359035)) (node (lf 125906229436579) (lf 1581121) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 1712335) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 1695811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973625493) (lf 2072733) (lf 3252619)) (node (lf 10805829787) (lf 139100906021037) (lf 9076870068535266394278) (lf 3244363)) (node (lf 30239321546787) (lf 9445602264933595545760) (lf 69826572574827) (lf 1597575))) (node (node (node (lf 9739988966106397196292) (lf 16912842876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62126769446953) (lf 12470404365078690807826) (lf 17114833147)) (node (node (lf 1237015) (lf 14362001487) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 8265145767599913156766) (lf 3211543)) (node (lf 35736342732817) (lf 35738356244527) (lf 132506789404901) (lf 3375461)) (node (lf 1384489) (lf 1876165) (lf 9372022478413690945710) (lf 17046757502))) (node (node (node (lf 1302673) (lf 105565330604086) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 135804653068439) (lf 1153060609606910140)) (node (node (lf 10330573015638421454856) (lf 126458199326806) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1531963) (lf 6913040483) (lf 3457321)) (node (lf 11476983971) (lf 140200686117051) (lf 16040943843) (lf 3506545)) (node (lf 8560118009301034123428) (lf 745549) (lf 8892402629997261095088) (lf 16107044888)))) (node (node (node (node (lf 1597603) (lf 11544100904) (lf 1597603) (lf 1597603)) (lf 130303739076749) (lf 15906513101) (lf 1859763)) (node (node (lf 11879587985) (lf 138550948364346) (lf 11879587985) (lf 11879587985)) (lf 12550824083) (lf 1843419) (lf 141304358904001)) (node (lf 10537361549) (lf 35738221977629) (lf 1062975421309026468) (lf 3350935)) (node (lf 99517145063557) (lf 1441187619047604256) (lf 139104396091597) (lf 196615))) (node (node (node (lf 13221798021) (lf 12215222326) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 1712209) (lf 16577650871)) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 69825498701911) (lf 3482023)) (node (lf 10671579287) (lf 139101174472885) (lf 9076870067985174806694) (lf 3342675)) (node (lf 88859811084653856798556166) (lf 565315) (lf 132507192090855) (lf 14362001415))) (node (node (node (lf 756683911430455428) (lf 105565196386356) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318524526761) (lf 14698602707) (lf 17114816747)) (node (node (lf 100615985488019) (lf 15301640271) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925142) (lf 53332690018385) (lf 3490073)) (node (lf 106113677910173) (lf 35738356211743) (lf 132506789404841) (lf 3539301)) (node (lf 10920940892388331929636) (lf 15369543813) (lf 62129454063665) (lf 12080021528))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 1108003719927611542) (lf 14093884496544902398014)) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559979) (lf 15369789603) (lf 3309867)) (node (lf 1351717) (lf 140200686117039) (lf 9224444023324234498218) (lf 3449251)) (node (lf 8560118009301034107016) (lf 876635) (lf 1007735) (lf 11544002588)))) (node (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488486540) (lf 1941709) (lf 1040503)) (node (node (lf 1543675923) (lf 13893107776) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125476) (lf 1794205) (lf 141304224555201)) (node (lf 12684861589) (lf 106115557187765) (lf 108203214782563847118798918) (lf 3506497)) (node (lf 125906229502117) (lf 106115691389105) (lf 139104127590573) (lf 11275395112))) (node (node (node (lf 319495) (lf 1597612) (lf 319495) (lf 319495)) (lf 12819226791) (lf 12396716465226540220432) (lf 7919698008)) (node (node (lf 99516339626131) (lf 15302418532) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 123710025195735) (lf 3211529)) (node (lf 14966579351) (lf 103915996946589) (lf 57731273498665) (lf 3277151)) (node (lf 127005338443943) (lf 1630403) (lf 132507192058031) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 1728661) (lf 16846119099)) (node (node (lf 819742003734659206) (lf 16107044943) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115288719541) (lf 12986944728738332016672) (lf 3391773)) (node (lf 123708011454609) (lf 34638576148527) (lf 15638241449) (lf 3244399)) (node (lf 101716168335525) (lf 14027382981) (lf 13577312604388730732592) (lf 548888))) (node (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 53332287348761) (lf 140204578824415)) (node (node (lf 102814874558611) (lf 139653010145376) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029098) (lf 8634112179769926238370) (lf 3424565)) (node (lf 55528894308389) (lf 140200551866551) (lf 68727060930661) (lf 3391869)) (node (lf 129204361732267) (lf 1794253) (lf 1007667) (lf 105563585773596))))) (node (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 1925315) (lf 2023651)) (node (node (lf 5436219409) (lf 12482895930) (lf 5436219409) (lf 5436219409)) (lf 12550840499) (lf 1827035) (lf 9445881521099197104318)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 13134568226422340206628) (lf 3408183)) (node (lf 125905424130211) (lf 7084410014100092207262) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 647239) (lf 8523800631)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 101716973740181) (lf 15101173917) (lf 3162371)) (node (lf 4228112407) (lf 103916399665309) (lf 131407143526599) (lf 3227973)) (node (lf 8412526037914533249156) (lf 141300197728417) (lf 9298226494919463764140) (lf 12482723847))) (node (node (node (lf 1122313) (lf 15302230116) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 15101206673) (lf 8389615707)) (node (node (lf 12147990677) (lf 16912449603) (lf 12147990677) (lf 12147990677)) (lf 105015777091751) (lf 140202699612375) (lf 3260687)) (node (lf 53330676293663) (lf 9298023808193998979228) (lf 62129454227497) (lf 3490145)) (node (lf 6715398561535624495238) (lf 1679557) (lf 8855513644349823500462) (lf 16107233392))) (node (node (node (lf 647199) (lf 138550545711156) (lf 647199) (lf 647199)) (lf 106114751766673) (lf 52232775720983) (lf 1711436586065690684)) (node (node (lf 48930482233365) (lf 17047347326) (lf 48930482233365) (lf 48930482233365)) (lf 101717040857256) (lf 123710025113761) (lf 3326247)) (node (lf 11476967587) (lf 106115691405495) (lf 15906726115) (lf 3408241)) (node (lf 128105521225897) (lf 127557309087880) (lf 141303419117745) (lf 15033171992)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 103915728511147) (lf 7315497029) (lf 2056403)) (node (node (lf 10805715081) (lf 125356808634426) (lf 10805715081) (lf 10805715081)) (lf 12282388643) (lf 14967070931) (lf 141304359002337)) (node (node (lf 10478020867438799912972) (lf 139654083887216) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 33539064504349) (lf 1062977070778040516) (lf 3440955)) (node (lf 99517413531813) (lf 35738356260913) (lf 139104396091621) (lf 3441023))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 1695943) (lf 17114783927)) (node (node (lf 1220629) (lf 1597519) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 1135030266031079580) (lf 3293443)) (node (lf 10805829783) (lf 139100906021021) (lf 8781695141208057757862) (lf 3342667)) (node (lf 30239724216359) (lf 9445602264933595480224) (lf 69826572574823) (lf 1695751))) (node (node (node (lf 9731907717) (lf 17047060606) (lf 9731907717) (lf 9731907717)) (lf 62126769446929) (lf 1761491) (lf 16980599019)) (node (node (lf 30238650343447) (lf 14362992726) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 9371954918371161129118) (lf 3277079)) (node (lf 53330676293661) (lf 35738356244511) (lf 15638257893) (lf 3391845)) (node (lf 57727649128487) (lf 1613957) (lf 1974385) (lf 10469212184))) (node (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 1108007568553951430) (lf 2089087)) (node (node (lf 10330573015638421438472) (lf 131955757547606) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 94905178124558541550665770) (lf 7181475939) (lf 3522857)) (node (lf 12013854883) (lf 106115691372719) (lf 16846282987) (lf 3359091)) (node (lf 8560081976655523119240) (lf 876621) (lf 9445818464107209818288) (lf 16912449560)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 6936768500368374268044) (lf 1679557) (lf 1728691)) (node (node (lf 14027071633) (lf 139650460008506) (lf 14027071633) (lf 14027071633)) (lf 6863008549520194945170) (lf 16980386011) (lf 141304358772929)) (node (lf 12684861595) (lf 68723839311925) (lf 1062977070777794724) (lf 3375425)) (node (lf 125906229469349) (lf 1441187618913386528) (lf 139104396091565) (lf 1105944))) (node (node (node (lf 7231862348606289805445) (lf 12483657786) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745452199) (lf 62128917192781) (lf 7919698008)) (node (node (lf 29138736029701) (lf 15033172035) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 53332690001951) (lf 3490053)) (node (lf 12819095707) (lf 106115557073053) (lf 1908841) (lf 3490135)) (node (lf 100616656707747) (lf 680003) (lf 140203907735787) (lf 14362402902))) (node (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (lf 106114751783085) (lf 14430134419) (lf 17114816731)) (node (node (lf 118208171532435) (lf 15302516836) (lf 118208171532435) (lf 118208171532435)) (lf 9076626847213796245654) (lf 1585320401457315920) (lf 3522841)) (node (lf 123708011454623) (lf 69823350956087) (lf 15638257833) (lf 3359079)) (node (lf 89464347790445215167578120) (lf 1630279) (lf 13577312605488510992464) (lf 12214255640))) (node (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 1108007568553853078) (lf 14093884496544365527102)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 138001528610971) (lf 15772475619) (lf 3178801)) (node (lf 29139809902627) (lf 140200686117023) (lf 1941613) (lf 3187075)) (node (lf 1400875) (lf 12175328519692063703106) (lf 974947) (lf 98966515908636)))) (node (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 8707709974640019669132) (lf 1679501) (lf 974951)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 1387141674136125460) (lf 1843405) (lf 141303419248833)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 108203214782563847118798886) (lf 3522881)) (node (lf 125905692565637) (lf 106115691389089) (lf 130307497500845) (lf 1409031))) (node (node (node (lf 1122439) (lf 1409103) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 16174948557) (lf 852056)) (node (node (lf 10537312403) (lf 15435874371) (lf 10537312403) (lf 10537312403)) (lf 11437512784544503578662) (lf 140202833862875) (lf 3326221)) (node (lf 14966841503) (lf 139100905971885) (lf 7584161895) (lf 3318163)) (node (lf 127005875314855) (lf 1728707) (lf 140203907735727) (lf 15301927012))) (node (node (node (lf 95118293049477) (lf 123157382692916) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607919) (lf 14161584277) (lf 2072701)) (node (node (lf 963857191810515078) (lf 16107823216) (lf 963857191810515078) (lf 963857191810515078)) (lf 101717107974313) (lf 1585320401054597152) (lf 3490077)) (node (lf 1008894837821505680) (lf 34638576148511) (lf 16175145129) (lf 3285391)) (node (lf 92919941079177) (lf 127557309087940) (lf 132507192107241) (lf 1597464))) (node (node (node (lf 3288473613) (lf 138550679928886) (lf 3288473613) (lf 3288473613)) (lf 3557187603) (lf 5973401625) (lf 140203773386943)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029082) (lf 1876069) (lf 3473717)) (node (lf 55528894275589) (lf 140200551866543) (lf 68727060930637) (lf 3416479)) (node (lf 102815948431523) (lf 1925325) (lf 811059) (lf 10469531676))))) (node (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 1925339) (lf 2023635)) (node (node (lf 9731940489) (lf 13893058618) (lf 9731940489) (lf 9731940489)) (lf 12148170915) (lf 1794259) (lf 9445881518900173848766)) (node (node (lf 85835946946058649289785356) (lf 138553901154406) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026805) (lf 13134550210374361710628) (lf 3424567)) (node (lf 99517413499043) (lf 9371810785588751483038) (lf 139104127639781) (lf 3359103))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 778319) (lf 7986667575)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 103916265447589) (lf 2072781) (lf 3195139)) (node (lf 6375596055) (lf 139100906021045) (lf 131407143526567) (lf 3342661)) (node (lf 8412526040113556504708) (lf 7121298999747529801888) (lf 9298240007367613317292) (lf 12483354682))) (node (node (node (lf 22541666164741) (lf 15436447846) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446959) (lf 16174948497) (lf 8389615675)) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (lf 105015777091735) (lf 140202699612319) (lf 3293455)) (node (lf 35736342732825) (lf 1564735) (lf 7047258153) (lf 3514795)) (node (lf 8486285992611741450374) (lf 15369609413) (lf 9372026984762365821102) (lf 16912449543))) (node (node (node (lf 647215) (lf 139650057355316) (lf 647215) (lf 647215)) (lf 132504104607917) (lf 47834326425623) (lf 208915598770236)) (node (node (lf 10330320810210796666888) (lf 123159664394326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105565532897448) (lf 1153045214564843680) (lf 3375401)) (node (lf 12013838499) (lf 106115691405487) (lf 16846266603) (lf 3457393)) (node (lf 128105521160329) (lf 127557309071496) (lf 9445818464107210014928) (lf 15301640216)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 130303739125925) (lf 7315496973) (lf 2056371)) (node (node (lf 11879456905) (lf 126456320278586) (lf 11879456905) (lf 11879456905)) (lf 12282388627) (lf 16846151899) (lf 141304359002305)) (node (node (lf 10805813403) (lf 139654889193596) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 1062977070778040484) (lf 3522875)) (node (lf 95119098552453) (lf 1441187619047702576) (lf 132507057823949) (lf 3506559))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 1827023) (lf 16577781975)) (node (node (lf 29138736029715) (lf 1695939) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571364) (lf 1826911) (lf 3326211)) (node (lf 12819112095) (lf 106115557138605) (lf 9076843046387410583718) (lf 3178833)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 69826572574767) (lf 1105999))) (node (node (node (lf 11342520453) (lf 100067638165556) (lf 11342520453) (lf 11342520453)) (lf 11216124826914795094032) (lf 1794259) (lf 16980599003)) (node (node (lf 47832447000599) (lf 15033172047) (lf 47832447000599) (lf 47832447000599)) (lf 7010591510958326464662) (lf 9371950412022486253726) (lf 3408153)) (node (lf 35736342700049) (lf 69823350956091) (lf 128108608659625) (lf 3424613)) (node (lf 57727649128485) (lf 15369609413) (lf 62129856913457) (lf 11274616856))) (node (node (node (lf 1695889) (lf 12214460470) (lf 1695889) (lf 1695889)) (lf 132503030800529) (lf 999917328870719638) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 15504023779) (lf 3195179)) (node (lf 15235113123) (lf 106115691372703) (lf 16040943787) (lf 3424627)) (node (lf 8560118005452542083208) (lf 745551) (lf 9445818464106941382832) (lf 17046683672)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 8707709976289488486564) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 14027202705) (lf 13087801408) (lf 14027202705) (lf 14027202705)) (lf 1482805) (lf 15101288605) (lf 141304224686305)) (node (lf 10805813389) (lf 68723839311901) (lf 1892455) (lf 3408193)) (node (lf 125905424130181) (lf 106115691421881) (lf 132507057627309) (lf 10469212167))) (node (node (node (lf 73735) (lf 12886310976) (lf 73735) (lf 73735)) (lf 12819226795) (lf 62128917192721) (lf 966760)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163456660) (lf 105784551419033653416149022) (lf 3514795)) (node (lf 14966579355) (lf 139101174472877) (lf 62129454243941) (lf 3211615)) (node (lf 127004935774371) (lf 811075) (lf 132507192090799) (lf 15033171975))) (node (node (node (lf 1207006482650996740) (lf 12080242740) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 132503030849709) (lf 14698569875) (lf 17114816699)) (node (node (lf 118209782145171) (lf 15435874383) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651826838) (lf 1585320401457315872) (lf 3244315)) (node (lf 106113677893777) (lf 69823350956079) (lf 16175145189) (lf 3424615)) (node (lf 10920940888539839889416) (lf 15503909063) (lf 13577312605488510992432) (lf 12482723864))) (node (node (node (lf 1695919) (lf 125356540198966) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 9076798001593970114710) (lf 14093884494345342271550)) (node (node (lf 87421711769747) (lf 131956428636256) (lf 87421711769747) (lf 87421711769747)) (lf 102816351084699) (lf 15504007331) (lf 3375413)) (node (lf 55528894275619) (lf 105015911309487) (lf 68727060930667) (lf 3219847)) (node (lf 1342130966160039970) (lf 1695949) (lf 974899) (lf 100066027552796)))) (node (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 15906480269) (lf 974935)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 2072801) (lf 1157564759124345056)) (node (lf 2214846491) (lf 106115557187741) (lf 108203214755541699262988326) (lf 3547567)) (node (lf 125906229436549) (lf 141300197744825) (lf 139104127393965) (lf 1409159))) (node (node (node (lf 1237127) (lf 1695916) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 14027432081) (lf 2056315)) (node (node (lf 12147925139) (lf 15436636262) (lf 12147925139) (lf 12147925139)) (lf 11437512784544503578646) (lf 140202833862871) (lf 3162383)) (node (lf 1318945) (lf 139100905971869) (lf 62129454243881) (lf 3375457)) (node (lf 100617059360931) (lf 1859779) (lf 140203773485287) (lf 15435874311))) (node (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 1613973) (lf 208915598884972)) (node (node (lf 963870386419851398) (lf 16912449615) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115288719529) (lf 15101321425) (lf 3522845)) (node (lf 2617548835) (lf 69823216705591) (lf 1925227) (lf 3309935)) (node (lf 101716705222823) (lf 114362498449544) (lf 132507192107185) (lf 647192))) (node (node (node (lf 3288473609) (lf 139650191573046) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 6510288921) (lf 9445881521099734106334)) (node (node (lf 120409073868947) (lf 131956697071716) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150619963546) (lf 57731139264549) (lf 3506485)) (node (lf 10773348921001831055364) (lf 140200551866527) (lf 68726792429645) (lf 3441021)) (node (lf 129204227498147) (lf 1794255) (lf 679987) (lf 13087506460))))))
set_option maxRecDepth 524288 in
private def p2458079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ace35986ea953f151c31d49dd8a8e277254ec1bd05a12a6e0ca82e1055d2a660cd82b4952f06344264a9581ae0b52549c309151d2a46310887e8e571cac1fa4a8f828e0e4253fc0a714fd2a3630e89089517153c2874a898aba17c2495c64b11922394326892a950f06d41684a85879e144a541c05f043d0d6e0d6835b05792a0611a816b041529fe09981028da71d1c3694935926a1b4253ec4ef0c5e0f5c2a6852e94f7191c1a4866112820e3a53cc5050bf2198250ac66b082a285253bc15112e2198252cc28b06ca0bf2525c0a30e23122c080436380d20d8c362875d0e211b2604980788173000405c86a50eea1b22524c33312e5289627783cb0a9a144250dc197128f0f4c2884809949629244a38809144a203429e880b07ae286a512ca4b1492251c5124809949629244a38a77149629244a38809144b296431c4809949614d440685430a9220243f884ef14da14bc0de8a2494ef202c53ac61d0c7129b630c863894d3186c31c4947900e14d440187ff128e29a440283d70c5e29b4406844307ba29c41e2840914e716cc27a852894e312ec537c45308d929b631783d70a6a150c4048a6b92aa0f2c26f83dc94d311f43e64a6786aa0e3a532c94d147d251e4a3880a94c70f2c1ee4947900e14f44068539101214d440187ff128d2986381877884b7096c03c4a5f8a3219c24a3c3cb128e29762c08a5b89e21432524ca4914b62032524ca4b0a6a150c2a4853d10121fc440584ef149218e430c861f0c4220143fb83d7037a14ba52dca4b14b2292431c4a598a6a186430d861d0c3e1884408880b100a1fdc2dc83d70a5214c427781bd1012151c3f84a538b7206f42954a4b94a6292c40349e78c96279a529ca530c6d295e138825d00f12956223807894a7293c40886190c3a187c405880514a312fc1eb8954949f186c31b4a4d812608cc03c4a4b8c7a292623f87cc948f09e4183829a948b13ac2824a438eee1a9a520c2fd09221a2251fc6410cc128f63b9877e8cef0f5c4f086110a5d19d633b85f30ce928ee32482ec947316f412d85ee946f18941af82be946b17ec3314a338dba01e41bcc0f906f20bf236ec1f90db928c61e5850c945f27243ea49738d1e25ca516c3d708ed28ae279850e8e531ca41fa46dd86ee0bea35bc6b70db928a60ca82b2944f18b41694a2594221fda511c37d06fe01e2510c4bf0c561a0a50fc1fd060128763288657121d26ee2fb863886cf0d9c4dd4a018256280250dc9ef1009280617e8301025e280250cc25300f1285e1bd82d2942b19343278408942718844cd4a118c4218e2507c307106928363c3877894170dcc1ba807894130c543f64a0783fa085a502c3151095280e131819103e5280611b807893ff272440b49c7904e271c41449fd89de14324fdc33d13f3061c15a49f78b36143a3bec61d0c3e20a41eb88228db71df436d49f593120a824f9c5750bd527c62c6850e93df187c31c49ed84c616542f849eb831a098c0f949e9867a0aba4f3c5b90d0127962a1863493c7195c18149e187ae18bc23949df8a86277630f863493b7187c31b49d98c4224824ebc6470cc5275616989d38c060bf24e8c32f055d273e3b48780939b06d414682d4939718844c149c98c4218da4e3c4eb0a72141a4e2c3710c5a1a024e1c5390c69270600a83b907760f8a4dfc621137b09dc15e49bb86d201e24dbc1b9136e0db416bc60905ad26e6118812f00f126de1b682ce936b1acc37e49b3885610b41f246df8d721b7a4d8c61d130526be12c8078935b1d943a6c77d0e9926ae0c182ae93530dac17e49a7850e0aba4d2c99313470f2c28849a188861a742f8499f862e199a4cec62b08e1266e23c863893331fac4cbc5430c6d26561eb852e932714d431b4991817e220a4c7c25f031a0b840f4498d931a097c13188a4931b20dc13688489317166c3354989923a1c5a377c7770ddd261e0c68844930b110c1f249838a7a18da441c45101551d3e3b9874e8f4f220c3d3801493031a3444f497f8cde1e1c39f497d8e061b9a4bdc4f90c2d25e609b81008d8301a41fa86c10eee1ca24bbc2d105aa04e406e497592720afa4b9c64b0cd525c64a083948ef7135c38dc71b0e8b1d1c3a2474189ae1dec3be874092df1134239496d927e1d924b5c7870ec525a614480bf05611d5e3b987568e131ae438447878f121e1a4b3c7570ee61e324b2c6510c2d258e277854f0a55258609980a701b512ce25984d692bf051c1ca495d895e19ba4adc44d08e125663c687078ee61c1a4abc29d0e031ae438046f98df21df43674955889a11b23b6c76d0c01254e06282b492a305540ad8078929f16440cd850e929b1ac43bf494b84f20a724a4c21f04360594105494789261274204494592820e424a1c66312831c5c49fc77d0ef524f630e863692770b841d447558f121d5249cc7150e071e243814937800a003c0d149358ee61c62499c00100d21a9c3bb86c08d570004354c6ab0d5124c628286fd125f1da43a8492d84ee0a7238ec6b90e3924ae24c84a7081124a623b80cb057d249e035806d07091ac635886fa924b191c3304923889209bc2f749218a7218da48fc6190c6d24763be86f8923701a412786bf0eea1bd248cc165040e10162028014922f11e423f87e2922b21cc23c88749227244447e853d11fd24462a185391209) (q (ReplayFast.packedGroup 6 0x22fe3f7847f11f522ee3cc847f0ee922de48b88e708fa1f92459c2770f420a7448e8704915f11e446648ad89e2185a44bc28b06f6278a436c2930522100a42ac0fd0cb62bfa41dc27b04fa1aaa40ec28b06f61ffe32b82fa8fbb195c4d447c9863a095413287ae8f7318244e947b18526220a3d7c36700f203e417c47ab85220c023d4c60d08c11e8613b82be8a5b14b4302853081ff03fc20146e1805a01820bfcadf0d561b84395857f02fd069610d82150b0a1644009800903491e7e3498b028f370ca4519407580e201d200ac7c500291e663dc87dc8eef1f243bb47758f2a1dd23b9c7a30ee51dc63d487708edf1e843b747698f6a1da23b3c7c10ecd1d1e3cc87468e7b1ef439e47358f961cd2399c79b0e651ca63cf872888131ec420447138f5e1c4a1ddc04307750f6621683d88e471ec439144098f561022009c013081100260048408802300442044015918600523eec8b700291dde46380148eeb1f7400a477390da00523b8c89700291dbe42a80148ed322cc00a4767917e00523a3c7ff00291cf645d80148e6b232400a4733903a0052394c83b00291c8e45780148e2722b400a4403880600521ddc3bb00290ef61de801487f30fe400a43b9877200521dfc3bf00291abe38986ae8dcb1c4c37246d98e261b6235ec7130d7901a639e806880031cf400046e38ee21b8a38fc7770e511a9e3bb86a68ddb1ddc39146b58eea1ad2363c71f0dd918063b9860080431d1c01046c38e8e1cd235fc7690ecd18063b7860088971ccc22540698d8e01a235ac6bf00d11ab6361806880431ad401040018d5a0002357c6af00012c1e2178b0c96072dc458f4a4196062c1a519c28b146528561dc8a149403196c520407580ea280233bc62f0ced275614589d496f718744904b7184ce2dc257fc36515fd2b962ae8ae495fb18a457e4a458a72291236ec28b0db927ee14389fa946f09fc51b4a038ab2280a0d9c03b0365112e1da844a8877108c21d45b1885216c225cc427097112de21384b687870ecc1e1404b806e012a21cc4230871034601c80d096df0dec5b74a4d88622932029c03d00a5037601f80dc81b700fc06d40df807e037a0e3c041038d171621885c4838b01040e241c980820722266c42f0999171e21885c68b9310c42e444fb877e13ea267c42f099d132e21784ca87b30eec1ec45cb8862172a575c23915d5292e0888a4a92c300fc4b04b7986e21a4c1d74b778b5a2dd6275851c96e718bc1eb85288d8b1b140344a438002290c3654b718d262c825b7c62d0cae1a225b6cb2b12192dae0dd82408d4f1a9c0004b698a8e152447f4b6783fe085a5b2c54713912d8e55e80ef0f0a0bbc387c71f0e1d2d862a386368f13150c4e4470b8f121c2a4dcc09313712d7e06b82d28d4b00040bf86a50eea1b823b6c7890ed92d76134825700f12d6e0fe82fa8daf196417d46a983fe05c2079c0f300021aa436b4b59895e11b25abcb2b10912d5631980d905a52d4e307868296a312242428682969f106c20e821a969b198c4a682a09697183c1684b498a92293a5a3ca4f11512d16145832916812d0e1458b418cb2080417d4b3f8f9e05ec3f34b3d8822106c2f64b3b8c3a14f431a4b378b22145259ac6590ac615a459b8680963f0c7c59a8b1e96730c6418787f8966f182417d4b358cae0dac18f825d0d26295c07c82f905fa18241488aeb0d012cce34985b90bd12cc62c881910a292cbe3f58afb0f9d11d657d881288df11bc3038474965b1904331475d8c422bea362c75d0d892cae2a4863c96532bec47b42ff942220ca17cc2ff0c1e0be2548c61b15212c9e244848b05f92c9630f862110e525664ac8ae0964709dc5794b138b2e17b2583cb0716252c8618e8b1f86d60eb258ec5510b7217ba58dc5b50b0a17b258cc5410c751bae14f86eb03a52c5e0dc82d0962b190437d4b138bde17c420d85630811121e243848508d92a3630d8a8c96231054587c41107b925762d4895c86db0dbc1b68078961b1a5426f84c314ae17b2585c60d0cfd2c263108878960f0ee41dd83dc935f09ac4d74b058c5a1a1434184310c1e15b416881bd0b891a1e1c0838300f11a1634386030d092c0e218842b0bdd2c062a185050bea18d257acaf50fd12bfe145831f05f92bf60dd85c30a552bee2a4863695f313bc2944af78aae143257ac1bd14f92bce37d829c95e313bc56d4a3d937618e414e85f30df71bec51e866295df032c576c4af08e12bae2b7820695d306040fe821495cf07f40b84ae584de2b8e02881f095c319043394adf8eea1a9400047258ee21c9256ec47913bd2b6e31485b90a5126de16f89b695b309dc0598acc95af097c1d44ad585c20ada569c31511511cb605980ec87eb1cb41fa4ad188fe18e2567c47d0c712b3614e86f901cd2b2e49c839095930a1419182b481db03b437c829c958f09e4183829c958b09dc1604ac381660c3414e4ac1865e213255fc65914b12af618789d69577118430a82b495730d1c16c4ab78c2a118255ac60305a129ee3a88504936b0c2c53d494b861e252a375c9b50dd52ace330896d0bb52ac60da8976955f033c31382be939f099412a80788ea3273c3a846d58af61982368c7730da11ae635c86d4955b1c5c1c84aab8df203b2554c47f0c792a9e275851a954b03141584aa38a8618f2550c2730759) (ReplayFast.packedGroup 6 0x141420683c298af18dc30e8c5698eb089426e84d7010a04a43564c738dc61ab2638c4bf0c5611b255cc39101962ae2637c68b0c52279a636c29b09fe18da635c0b1053931a60bb86aa98cf152c4fe494f8a96253a62ec15718b931962d984f516e5318e13682e103d531862d984f50a551d6629a86390c3a187c310861b111e222443488950eb222442dc8c6109de22342a3881907ae06f42964c618a6a2dca3acc5490eb206f440c4a8384c62a0a62fc54311211d662a1875898bb054c03c4c5b8d3a110c2f74a5589de16440c8850e8bb72c746298a54810301fc04085da949b0dc431683ab07522d4c5264af18a962bc262ccc5118af223c31b861b112a187c444863d0c32113462a888b097e0f5c2364c5588fe1f5a629c5b90c5219fc09e868098a31874627c5410c6d278e443849d09262dc237ac2770535191613185e8849f0d441a986b50dea198c333864513c6093a626c1510729312e3a88a3e988709dc3208c43155d278e2be89e2835706b40d58932989304ec06d446f897e11b4237860d08aa036c09c86828f4f0a1c14487a68bff0f145b84469819e2abc2ff8468935b15ec4d64c478c8a198a622c64118871c1449f8662955702cc0a38aab05413106150829b016a20ea5a9c12d02622d4a28ec5a90a3930fe1258c3b8a8a05ec0e945778aee30ea61ec24713c61b0461dc6430cc116be2d785ab0d811d063a086629873008c01781ee986f14dc31185ad154d2dde29b8b76986b28fc1aa894498670cbc5e34b5396a60b4a618c28d0c62070416c471b88e611b409d80a101b5136e38d84da93d306344f4443789ea185a21ac437086913660a684d8985f262414e439382a20e4a616c157185709ac1d84ab1850e0b745584a158b1a19ac50a860b0a1930a60c4819d0809309e277852e93e315644f846018c021dfa0a2c353028a0e425e1c30b1785308611a8c20984b05f414f4b5b85222d6a611c29301f60bf2610c16b040d096e137825a983f09dc1aa82be935b26b42814c1d831a0a1419182ae98371b4c3a280e915de135a60cc44307cd305e30486130a5214cc2aa816d82da071220ac4150f511bb62fd86708d770a3414783b88097006423f804b07861bb435d4c1588fa18ea589c26908822c4a609c3cb181e1442608c4bf12a9303e308846092e325c43334bc5866a0ec24b5c66f12d617522e0c5c10d0125b651f896d0bad2f0e1828315062e214441a87f9178606640c387a7178a0a241584c0d925e1e043304c0b8cc225b42ea4c098af605ec603c661129a0a6a602c267065e0ec2601c23d038930060cd8b3692ff25fc26a4bff833e1ca205dc80b018202ea5fec0d708aa27824afc24b12bd115e22b82890c2d2fee534890897f30f5c4734bf78a8e211205dc80b01761d9a4a7c4ef129d1d6653e888c823f0d3408f83908ddf1bbc3ac85b0823f047c17744ed89da140a1aec8ed14fa24121adc27f06b5033613f80cd06b91ff62da86530cfd1e5e3cb87fd0d8109161228357071d2fd62a88bf38c6213dc0e0852a97870abc15b8289050e2f0a4e8c19b13a12fc62df868897df0c2c187885297db0d7c3384beb901a0cec4244a2786e2289a5f4c807017603043cc4be785121dca5f2c423085217525f1c61d15f52f8646988b90f761b025efc4530c2d2f7630d8634945b18bc51642518dea09420a7c14f0d592f6e279851286bb0d7415f4bd985060b6c1b882d097af2384009800900221dda5eac47f16552df6327864d0fc200245be4bd38c9a193c5c24bd1970a164c4524b8997122f3e2ca859f17952f362c68599179723740098009002200525d8cbcb0b2a2ec228ec1a90a392f2e424858d10890d061a08830979318844274bc785060b6c1574bc581762f0e06087a696fb1f84326864f16f92f061848bbf829a0e425dec0bb01821dd201bc039006e03aa5ddc28305b60ac25dcc5470c792ede347869b11f526064c088a8976b2ecc486869711f52ece346868b11ed2ec62cd88fe975f0ef41df8616975b108c21384da9757238c3478898975323cc0cd8842971f18bc2a68b8e869709141a5838e974f2e9c454868b11492e9e34786991219290e52180d0876f10a4213866e876b0ed41db876c974b20845d24ac7860e2b1a5d2c009002600443994b93869e2e4a5d1c5ad0c4619ba57bc3c715ed2e864c4829a973f0d3c5494b8591362e12563cac7069e2e7a5a0c00916812e7e4c48390972f2e5c2394b9d86ae0d643564b8790b22e1a5cdc151028e201a5ccc871002600240088772935b26b42eb4b9781b213342364b95833e251a5c9c64917192e46294852f047a171a5c7c3d709de29f4294823d0b8e07142b181630a1d08ce11985c4971b188c2d68670971705a430b4b7180122dc25c4c83f1092164c5bfc00916fd2e1e009801100121dba5c2c013002200243b8475f80d21d7c2d84b83850e061c1574b81851202ec1584435886a1b02000c56100021bcc0fb4b7f8022004c3944b7d802600443ba4b71802600443d34b41802600443a34b1f8fe60c2441a427380d609ca586c62505792c0e31485bf0a512bfe4798547104928ce194805b0429278e12385770d81274e2df84f50ae516861e980330b42087a36bc1fd0dae004a4d4c29316820042464c8d108fe1f82457c8af11a1231e3ba847d0ed1230e43a847f0fa9))) (q (q (ReplayFast.packedGroup 6 0x129c5cc483b816e20ea436c32901fa196c4368a1e99c715243a785050bea2bea3ffc36b0ffd104e2f784130bd133860cd89e297cf08143d549158d2616d434245b780ba087a101c28717cd043e10184a119ce126c3d18871021e054c62e8ce10b6e194c1b98ce2821f339c087884f0f4621c448a865319d60b8440b8cef075a0dcc3d1887118a2176c43c4ceb87620eac1388a0a821f043c1018ceb04ba0eb41b9891499d7339c3d1887119da01e46758585106533b66768cef84ce20ca676c203021e0eb41ba891499d7080c6738271122a16d422385ec922b1284670420399ce1a4c548887f0d3a29a431b891518ae21e46288539102e21dc08bc581197d043e67587a310e231740a98a57021e045c0ab8ce7040621a413c8abd061e1e14380829b19da07ec4194ced82e60854419420386ce080c17c4ceb895621f23d5c6590f5533a62c0850e99cf12a424d8b9899cb196c07e82fc99c73224342862b0995338643f88c314d1310623f8a688d9b1b1436680d0870f0c54620417999660b440b88237070d05d60bc81750d55337e314852d0a52182c27b89c506c60712573c29109ee06045734c1f8c4a307a66ec5bd0bd1336e2cb858517ad32d610085850b6615ca640c6110a190f46607850c805b0f440164801801a20025a9c62d16a531d632b86530caa2dc22d3c041008614b22d1c42d086214b21fec5a307fa169a61ec24d1879093e1c6824e92bb18bc4ae45a1975a31d2016c02d0b4116be21485ae886b108c21a44698c4e11a20d5c03b035530b63138c14957f0b7c55f413385be04ca558c00b19011c8616f8c2c87670ecc39047a58d161e92400c00f15611e5e4008796972f18cc5cb47af863e1eba36bc2910dad31662a78c5893af0c444eb4c9b8ab6326a5a9c38316a52a0e2cb8a829943187c4cd4ac384f22b0a64ec55b193932263498c8898cf18b46504af78b1e2bda03ac06b00e92a563198a9498cb18cc65a4c578aa231925e7c58d18cd2f362c58bce976f161c5e64981976e26024e9c65313a52c0e27a8b0296ff20fc5bf4b71910e2dc23d3c65918ad1b8614287a68833106437043d980860f62665c8e50012332a66cc3331429335e100830099ab02440294cd387961182668c09507c9333e2c5866a95972b2c4de4ccd892612740094ccb91ca004c0088734999318142874cc7837a18c46134cc58b36087a661c36505160b4265dc63318f12afe2aa8631037a0f5c55f852f04d6096465d4abf837a15544ca86130c0a06f42aa8abe9983156c2864cbf8796296e2ad8a5a985b0724616836c997b0f4c28984f10932129c0044c278a9e309a65dc613197125de651897699730db45aa8078996f0a2c0dc837705a130e6168861508d92b5e19b8ad683930ea41d5825918b900c60038023187200c40f98511045e13bc0e44cb588aa035c23b4cb385aa04e41684cb18fda1f4c18a87d8995f195c1bd8680995b0ec41d4837318b932ae14780dc99531fdc19a8832994f1a0433f813d099532962288ca50c2a0aca652c18303260ef23d8c0fb0f611d4650d84f10952126c004450388c20f0428187510ccd328e01f804105a932860dc838105a1321e0b982b2981b15ec6068c86993f07ac01281f0950f0a345434c93837a0b52647c84b061e20c263cc0a718f12afe64782d103e201441b6413385160d9418f82d305a206e40da8c9304be09ac03c87af02662afc103495d87ae2dcc4ae846c993b013c0cb81f2993706544d14c998306064c39a49ab850e26aa4b6c57b12d9325e3288285064e0bf264ac3311775312e2bd8c4b190d324e18f8c5d074d32461eb83e2991f00f402081f0991b0d941d44c8b8ad2081a644c3730b7a1a02643c57b09d614dc2824b778c462dda640c28f06da3202642c2890e6932066408078990710c4217867e8b97158c2e54c8181a60b4a63fc05103e531e609980dc98ef12f432a868298bf0a341dd41ef83d6023c0f74c5b86320c4c4534a95851e2a5262cc4ef032e06141dd852e9683247449f829b0bf61992401c80316810b5e18a824b071d0b3e16b82ce8d9304ac36445318c5e15541eb853098af194432d8bd697bf08dc11d817096cf19543158bde961710b421784310c562c2c23b4adf8316269a14ac01305292aae008800901910a56008800908120a545d749e78b0a2d9a4f1c33b12a526862ae85e88c87190c2bc86608eb318744e140ed81da222c3eb847f0eb218f22ffc319016611fc51e40ed893e03b21b1c62906c503b62ff80ed110213f462b85350a72150c447889104da268462d89e30b66106c2d249e3910214d42a18891134216144f145ff8bfe20624ddc5b513891e963258c530c52279c52b83730bb51c8656f8721078517fe2a38c5886c7170c1b9868081db1f5c1b1817b10322dec447855502e60c4c05981470bfe222c23f87a5072a090c31c85f70c4203b44348045037a07b23d2c717123a26ec14e45ff96f6223c2ff86190c3e186c4448a51112917fe1b1817b10322dec44785550c6e17fc62f436398ae31e435887190dfe1b4c18987a5110a14d429c8543111e224463b87d7028e17fc445847f07220e54534863901d22aac1128621024a01fc1b145ff8bfe222463ec61f159d17fe221888707ae319431783dd14e217fa63dc62f12a931e618982a118ef02cc3eb440d8a0e) (ReplayFast.packedGroup 6 0x27c2037c83f00ee23742158431182e17ac216806f04c626cc1ee802700a5320e216842f12aa22ba542c54113910fde21783f708622a1263dc5a311b1312e302817097830d245e04bbf86262efa464c42d085e232261dc19b1591305e29a88dd0c6e18742a888d88b6f063c2db4ad5831a2b52301c42d0862182c301853296b309fc6764b0b885a10bc63d4a33818a32524f5c42d085e11f44f5407791ba01dc2f08993085a10bc21886190c361874310861f11ca236443888cd0d0a28cc585860b059a14ca23bc0cb08ed2d1e4e4887094c32334237c62b08dd0786217843114c101de0f08b4711aa151c0e588dd085a01dc217843116b223945bd88d915b6168c314860b0c2213dc34481c5059a11dc4ed88cc96b307845a38a1911a92d1e46e8591107d262623e87e090db071c16c4401862a28fa0f0c8dd104220fc0f0859110da23521ffc3ff080210bc1fb84310c8e19045b88b6f11c921b64c4886c83c3237441f882104c62ba40f084310856264c2f74a6186e21a124f5c8cd119318cc4aa41e19042237441f85910bc2232442c89eb031a2ba446a842d00ee10c449088d9036e26cc60b804f03c2298415949eb831a0b7414181b513d60acc0118a61817e1c8a464c8dd10422ba441f859111aa0ffc5e68cdb0aea232443881bd12422362464cae9035218e4464869d0d22226c472831515ce298451f4ae98c3a18845744b4185ba3072586c09b05812bbe216842b14c52ba646c81bd10e12b9e13b835516192a161a3834918ea1a2253cc2dd055d28ce3168c8293ff2dbc43849898aa6168a436cb7b11b11f2617089aa8f5708fc2e446f996d220aa374c98912590b0e3c4881685770b0c2fb82ba8a7f1bf4358892f0efe29e220bc6f901d10bd63aa8787186e2e8c1ea8b5884232bbc33941d38a86293a02fc329001a001c43681fd00be312c25582f512da14fc0e989010a8e27fc2a3881d0dd1074e194800d000e21b40fe805f18960bd44b6853f052233d410881a516d2074c5278b69121a207416bc9c910f5074e194800d000e21b40fe805f18960bd44b6853f052233d410881a516d2074c5278867103a272442741d386520034003886d03fa017c62582f512da14fc1488cf5042206945b48a4f05ea25b402f853f001a0a4419481fd000e21b46258cf5082e13dc0e9817102e608440d2821b0aea2da41a387ab0f92207416b897d939221da16bc2d7139221aa3e4c90305ae22a23d5c7ff06ca2a4431b4211852207f417a84f703a605c420b896d00be14fc67a8329001a001c4368c4b04861f2410887ab026a2d744be8b6909ee05c40b98347095228cc4e9801294672d1c5428a33149e240a542c863121a0c543208943071d28ce2bd8a4f1682219a4bec00d00be07f417a896d0a7e12ac194800710da312c480854712fa20744ffca4f121d25f625581fd001a017c17a896d0a7e0ca4003886d18962a12374c9c910f9074e20b834705ea25b402f853f052233d4194800d000e21b40fe8c4b0352058c0e08215043a090c2ba87ab026a2d740e946d78c4230ec4be89bc83a71b5c0e986e791fe1d7443b41d38a8e05ec0e986e70dd21c0c3a685050bfa17d415e8a328daf217c5b2884e882f017c194800d000e21b40fe8b5b0dae0be430689ff02c6105c10e4a8592022d9443e4a198a8e293a4ffc29119ea0ca4006800710da07f402f8c4b05ea1b5c5ad860d05f225b429f8cf906520be407c86570c061f245ae82e905a22a4457d86370a8e23fa3cdc31510d5017e006800710da0ca402f879b0dad25b60db8ae68a7f0ca4006800710da07f4625853f12da03e43d5453f852233d4194800d000e21b40fe8c4b104e069429f496d904e0ca45ae853f9056150c527882f103a27fa17ac4ab052233d40fe800d000e21b419482f516b61b5c17c860b0cae017c54280f919fa286440a8827105220bc29f882d0a7225b229fc329001a001c43682f50dae017c0fe82f901f2286467e8b5b0c162a1432b84ab052233d410a81a502e633fc29f496d84861f245ae881b10560c542d6896c943300345748261143133f619482f516b6182c006800710da1b5c5428657151a33f4680cb6111f933f62a0832905ea2d6c32b8cfc99ff07f419482f901f20034003886d0dae017c5ad860d139e33e610d8417882e0442519cafb10f50bd667c8329001a001c43681fd0f36312c1488cf50f560bd45198cfe99f31e6c194800d15d209841188cf90f5533fe67f837b0a7627fc29d8c51139221e267fc53b19f90b5e16b8ce30e3133f6546863699f731043f5453f902a209c416882b105e20a429f881a989706245ef821c96830c541c78b410e2d28ce14881fd06520bec18081350f360034003886d16ba28cc0d24a858312167454247ab83fa0034003886d06521eac254801297bf1624625479b83fa0034003886d06520a4402f805b00260d9c51184f90f56196409a879b07122f7c11f82130ae528ce0fe800d000e21b4194829103022ba4519805f002613e43d58bdf19f304d403c4cf78b3e162c00941a58436165c0d24cf5830e278a625c59d002514fe18a8c4a8a7733d429d88fd0a7e23fa29dc53b0a8a241267ac827105614dc414411182221182285c57b0a1533ce1e680c308c133c620d866a99df17cc3304ced86be2c32675c91d127e28d414e4a1f8932)) (q (ReplayFast.packedGroup 6 0x113423684c517be209c31e85350a862c0c4158ba50d1616e42c9843d0bcd011e217861d008e228c47a847f0092015e5dc88fc8093054422685f70c320f2c23084ab015a306c40586ff06260a72023c621014210bc22682970bea17dc30c83d713c2255406584c517be302c1658aa911e605ec2558b9b100e02cc189829f159a1bfc37e8049008e1adc49783f7021a1414393840f0d7a015a165c64b0c3221ac2538b850b7e13d429982cb0c2d302e29a854716d221dc63785b9059a14b25efc3d7089a0f2c2a68461094e12ac58189de885f187430f88b711d610bc301cbb911d110be27e854d09de10bc51840a18c3620bc05086190c36187c4788a8d07ae29c4391860309422042391c3d718ae1c8c1e28cca8143186c30f88f1151a0f5c5488619089a02825d0cbb912052d7601f804308e52d1e34386830d0213242de8078968317cc36a4a4d949a2712396c5f70e592c2e145837b10b12be627781910a212bbe2f985f718112ba62dc852a95a7129c5c2495791f2210c19b897289b717bc21984da8a07140c3c280ad12ad136e0a884db07212afe1498798956331242364aab8c16186c0c8850f0b3a159c2448cca94c724fc67746038c3622a4301890c94c317cc331406f80de2afa4d7c06f135d295e0378cd8944701bc67b4a1580de2f7a0d2c06f0349282e0378cac93ff01bc666405f80de017a364c06f0d9127ae0378cbc839301bc0e449df80de2aaa14ac06f052904ce0378132939f01bc55849bd80de32e23a8c06f0ea11c8603787208bb701bc2ed49b980de31723d2c06f0f4926d60378a1484b701bc12d400980de0022008c06f002126a603789a8931301bc4e747af80de1eba009c06f00250db6037836c92a301bc4dc468780de1a1a499c06f144524c60378a0a8f3f01bc3cf48e580de2d72470c06f14ad2366037895086cf01bc1b3407980de01e246ac4ef0b2228c2468c9310535233648383151145232602783c919211e6e3cd887c915f04742458102915705ec2bd85049137281441b43e7809a0f2421f83e6910f316c40783150ff521c6569890e90b301bc5938011001210245d7483f8af6302a410c091012e07c2401c48f0c2d1f8658a829a8f5b13d432c8cb48a8b17d42fb817b0a8a15ec498829e8e47154422183dc8c0717dc0598313185e257a2d1cbb110961644485453790fa12ac3fb44318bee2e841ca442f91d210b62cd88408857203c206c4a909362f5a1ffc4ab0932129c40143f78bea1032126c61107ae02864aa8485172d01be050806f085a10bc12688cd12aa2c2c31588d919762392126c06f11a211e44ef83f711a90286050849f11c107861a4838e8143078412688e50142226c1ff842f08621864574861d0c42236443886031905078631c824d11ca028444d842d115e1a540f0898914c1093612683f787fe10b4215855b14c5093603781d311a902861fb80a110e2093446a878900dd0fde12688d500de0c2c443854313fe18da126c24d0c322bba126c3ff049a0fdc443853710e2028418a8859168220fa1fbc30b07ed14de12689c887ff232441043f781422d1a126c06f085a10c429a853d15f22362050c06f0142186431888d90a7a18d44f587e0814309341fb88d50506232441082dd032a0acc05081b507fe02fc12640a18506232441082dd032a0acc16a80a10506232441082dd032a0acc06388c910421c8c210c4f319350fde03783f70a6e23621fbc3f7049a0a0c464882105ba10b421881bd0c6214cc16a84f701420ffe063872287ef01bc1ff857b0cc21dfc3a7824d192a236431882831192208416e842d086206f42d185330a6a13a46438504849b01bc4648821085a10c442c83f7110e191c66d88d9188a23542bd86610f0a1c044de88e50c52093443881bd0b4614cc29a84e90c22252c0568502849b216403783f7110e191c62288d50af619843c287010e3a1de4385827911561eb42108349136a24b437a811f05de0934123801b02ee027449949bd90b201bc1fb88870c8e311446a857b0cc2336c46c834f18f626f44384c4599b6236442c88c9104210b4218854f09de168c29481bd0c5221c447283551889336e4d8806e992b01bc29bc53712790fde42c83f711ca32541aa887111ca31ec46c806f197714f45274c7b919231ec4104c9590b20fdc622887111ca190403788c9104232542bd88d5165a1de43c38b8d11b206f42a785a2992b190403788c9104210043bc8787171a236463dc1bd0b46299e29a8a4e937b1894320806f0ef21e1438187870e3a1c044de867114ce1bd4496822b049a33b2622c8e50c4a311463d43f7885e10c45b788710c4210c42178b6f10e20fdc64a892d0dee1c0c63d4c9580de10c42178b6f10e2336c1fb8c95048e093465d87790f0a1c0c3808ced0de932ee03786670af62354577c6370a6a2bba1fbc87119760fda676c01b11561eb421083910f4226f404d812102be24ca66dc8710e2a1c0c3108cbb07ee31ee4de81a900de18dc29a853d18f532ee03786190c52260c46c4c9580de0e3c1fb862913962362464c06f11921d7443848c980de2bec30f88c91199320e1b88688982f15f433349ff885e10c430d862113fe23924f8c31712bd26ce1688cbb059d20ee41d82a0915f22bc3158c8291bb062c0cf8451077905ae0b581c48e5b05243964077832a) (ReplayFast.packedGroup 6 0x15162fb8619053a1bfc35886d30e322ae4074432d865a0bf2126cc7905b1028630d88bf0142240c30f88f1008e2a3454881bd0c322a8c4868553049a2652104c4a70153126466540a18c362a342778619008e2a440de854f0a56309c30f88f1089a286c02b86170ada028416c823f0b8e295442640a18c36187c478844d0c322a342778a91008e06f4613854f1436015c30b852b0ada035c55583bb18b205c428882391892196c1044057851e317a023c61b008e015c417861f0c42208c40b837101521a5425f8a210c1a0282054c61b00ae20bc023861f10461874414882508fe02a44138aa3185e20aa054c0570c3a20a430f8823104a02a42ff8a050fe102a602b80470c3620bc31088170c3a20a4416868f07a2187c411861906e2192c34184c5094e2e9202bc0470c32015c05486950c3a18842a28371164a21e425f84930e46194c2df867e8a8b1a5430c8c770a8a12fc51086530e4712744ff800900220eec4aa45458c3e187434a861918ee2c9447583d1081b127414f43d18ca63172054c0a907a2015c30d8a8d1206187c47884a10926204405985450e462432054c8ab01521954329860d00ae0a5c24e84a118920a564ef846081b7004400a40a9808e015c45582970c3202a424e840c8153113425f899d0d2a28841b8837506d6036c0548493115a127414a48ab80ae186c30c8a8d0c3e23c42a683d714d50f4602b80470c3222ac34a861f0c42127c43e88ef06e2288463b865307a111be1eb846e9157015c30d849f121d103634a861f0c3a186459288eb06e2271463b85bf053d0f4624e8bd6853f002400880130ed10686008800900261e620b6cb2b1209015e5cb80570c96187c30e8047034209c414f83d102da20242ff840d11cd0f4630e8b9700ae192c0d08271053e255a138c271120d0a7e5cb80570ca6195462481a10cae192c1e8829e8e5b2c4425643d18cae2ce4217429f8c3e23e44778893101e11fc186872d008a153464841a18c3a068414f8c0711e90a7e0d08b9700ae195c30f80470bee0a7c1e888e711e62bfc445817b061e0a6c37e892f1156103661788f6853f068414f8b9683432e5c02b86550ca61834305861d052e103447a847f0c7a14d42a489a3146224142c7859119e6004c0d0440d972e015c329864b16161032165c009034109c647a85ff101505b62f985f717aa201c47983191811015e138816d172e188430e80470be6015c47a887511e62bfc30188f7115615ec3a7877f0cbd015e138861d08fe015c1388b97008e2f541658c7a821f21ec654810e859711fc0238c2f059531ee30f8b250c0623b2138c16d172e1874023827118f623d44038319085d31ee310861d0bfe202c3fb860317aa2032138c61f0c3a09c447a8a0511cd09c60b68b970c42187c30e80470c322f54585887911d609c44824c4987a60f3c2048c1b8022004c1dc427186e21a4c34184c5089a155c5ae8271168d2c2e277861f140a10bc512854d164a0c141878a311112306c420416d972e05b414fc29f12af2c2c47c46038d2616e44e2429f808e17d42fb84ab0c06201c4798aff016605ec14f86fd125e14142ba89568c0711fc30e83d100ad164e008801300121d9a1e8c04707a230bc5b48aa887a311fc30f860282db2e5c30f861d008e186462483d111f2241c477847f089a05b42c943d18c42187c30e80470c3231ec23f83d098f71a3c25388f511ce21d4277844d06e2271430b86830b7e0a3c14684c500121e6262ec5bf13890f4634786210c3a0a5c1e58b2b18b621e448289c50b1a155c2da8499094e277c1e84c5b89de15345188499176d312630f861d0956241c50288ee972f186c47d8b97121e17fc408861f11e222fc5468a05174122ae2fa88aa972f186c5488a8d0c3e23c422683d709322e5a622c4f30c2d05b6644869309de16e42a586170a5627140b64c3f879e167428a4c2f8d260f5c2dc855119bd09c613884471481306e107881c8143187c41186190efa11b2023c61f0c3a011c05086191836228c528889c983702840238c1b062a17cc2fb86630f0a1c0414e80b30942202250bc28b142d14fe29f829a9837187c30e8619093e241c52888ee981712844054977838225da51ec5b90aa2179a2c9cb2b1215073e0d48c3e808f028402381cf105a209430e861f0c4217fc23f88291046205c3f88593104e2a8c41585b9089a2fd45fe8cf30e65164e30e8829147a206a0e7c593039e228444f8bb988fe2ee20e7c593008e17cc2fb81cf11f223cc18a817b0df60a6a5e8c77f0cc5073e23f8bd1039d301e23f805697bf154456d41cf839e2c2e23f8b0a97a30c54585cbb91201164e30e80470b2623e444f88f5147b0c5421745938c3e18740508593114e228c44e85ff140a1fea50ec6570d79281622683cb0a9a0f5c1f183dd19e633522c9c47f0c3605442c941cf88fe17cc2fb86630f0a1c743808c4d0536073c31e4727862a0c1c3cd8893143a1af614586168b27188430f861d0796164c48388cd11d6113435bc461015a28f22c9c4fd0c3215342778a25146205cc2c9842f0862092c2d1459389de15345188a25060a0c541838a050f36224c0c4859d0b122874585442f8be617dc2a684ef144a103e51881730aea301a1fbc8a50b062f42165cb690c79011e05082970c32011c412861d0c3e1df423f88291046)))) (q (q (ReplayFast.packedGroup 6 0x12433141cf808218843ea81cb052e0ba43ec88c30bee186438086c70536291c02487d706f60a2c63782d1039e1faa138c0410fca1fdc31087d50c3e1f8c4618619089a09c43f5843101ae16e41eb8c5717ea15444aa8775098a0f3458780088863010430f89e10fc509c602087d903962cfc2e6824b086209c425587cc8fef010430f87e311861f643fb861914a123262c485128fef0104277861f0fc6230c46487eb0b721fda464c0410fca092c020861f0fc6072c5028a250f9a05cc13848c38c3601043f748ab888e2c72023c655008d220653d866090e30f4c0ce85128c8b154c32248058caa131433f47f78a962dca3cdc19113ed1c9e0088774848f0d44123838e8e4716fc00446ff80120044009873c8da708044e946b789363122346c32b0cd5025e2f380970bd119ee578858d179e0f6c51e45db838214ba29bc0790d0e2d52237c8ad189110c602087cf0fda01243f58aef0fcd09c6189814d086104ce2a78a1a809328243ec4047898a1a0a020c619008e0104024861d0c4219ec34a8271034e21e425f837105be1a0c3428a870c1e194c09985da84e3186402380490cf6010434a8537097e09c423745378d2a186429b8b248cf7187c02480470c361f2c5488a8d00de23c22edcc67137a171446c826b16f114de0de837105be09c416782d1098632aa138c1bd06e20b7c5a58682809309c430e862110f2010454681a7097e011c30c844d16ba11c406c80490d220c1e2ae844304b6124c520404984e2010430e849f120e0c1c47e80490bee24145a087850e020a74206c0b318150c1e138861d0c4221e40208a8d034e12fc02382970c32113423880d7079612842ad8461093a124c06489df09e2286a138c2711522010430c8a51164909c618382710092011c0de80410c3214dc20645a789261c8a206c61f081a23ba281c5530b7214b2206c61f085e23a42d385bf0b7223b4281844f0819169e2aa861f085e23a430c85a70a56182c308850311da1a442ed45038bea17dc2a18b410af6140a2edc44318a6248c51c8078860f186c30f88f1008e06f402086190aaa0f5c2978a7109ea1274665410f8b7e13d429940498092043c30e8b08821f186c0248a8d034e010430c82b9021e187445188cd060e1a34447837b1441012602482710c421e6a024c0470c36186413888710a6e0122050c29701422fbc18a88808143028445340498c3e227418a804884e3127c020424d8d1e192c52641338016000c3b3410f852e182c306864b0cae1c9c4538bef1101028618388928093187c126889c808302840238049021e1874310887911ea0dc416f847f008223f4099827115462414349826d07520cd44234133808e188430e85db10f10106087861d11ea11fc02380490c4221e40d380a10c321adc48382710082223c187867a80830b7c099804119851ade02385db85be0dc43478ad7108d10b62c38512834f187430f88ea821f02840238619034e1884087853710e9043e31081a700920284023847f0d6e17fc2ed87f7085a21dc551810e885b186421646b78c42069c0508047143e186402380a10a6e069a2d0c613037a14bc64f8056885b14dc22683d707961c6c23041a78092028402386190c3e2c9445b81bd06e20b7c168860f0c2a0cb42168c7a8093028402386190c3a187c31080491146227429b886a8093012430e81a70b4223d2355c6531159168623f81510c3e187447588bd0f7e0c542f985f70cf623f436980b5015e1bfc358829b0c7a05dc28086ab19de29dc3c287830e3a1d142d083908cf711341e586b6834f012431081a7100a19ec43a85ff0fee315c673480580920c54310867b118621ec551842f10ed19ee0d380a10bb7011c2a2c6190a6f06f42268bfd07ae15542988b5d08da14bc58184c50cf6184c27b8baf119200220d3c049062a187c0238619164a22dc47381bd0bfe201421788e9154623b42a98c61093612a414f40498c42187c30e80a1008e0a5c30c80491146227443588a7089a06f4325832d0a6e22942a985b918c2169c5f981a68a6f012430c80470c3a228c310886b0c3e227422680a1114e192c19688a1113e136e23f8aa2865b153c2778a1b14aa185a024c6210c3e18740508049065a241c43c88eb089a1a2c32580470c3215745ae8b47088e27b4423432d808e028419686210c32154c2dc85a70a6e230c43a887d0c961a2c637867f18a60d1c257825b09b514de02380a10a6e16e40de8530834f1a2c5a3867f04de13142f785e9082602442ca8009034e07b229bc5530b72169c30f8b2511de192c3458c6f18a60e0412d85da865b188430e8619062614dc45581bd0aa631844ca424d8c3e187430c8b2511d623bc0de824c8093187419689570a8a241c47a847f0c3a0124489863c8a8b028402386190a8a23e422683d70aaa11b458184c51557129c0d045458c4202840238545143f21f41eb85551606287a2a2c15108fe028402381bd0c320f5c2aa852f1606184c2a280b31329255e0508957065929ae1bd828b05b129560de8057184d255e189804712ae0f5c2aa8b03132b0ffc215495786261874455c9070956202a196c61f116e23bc476861f0c3a23ac0238555065a10b655188e8865b13bc2168a30849b192c1898307100a22241bd828b049a0cb237fc5f317a11b4e18a85f30bee2bca2b6cc490a21) (q (ReplayFast.packedGroup 6 0x25e624889789a3b05945754a018c5a2dbc5008978818303040cf82b49a3722c43d986c09a332bac3404d178ade308221dc4b907d610ea1dbc3b70c82237a68ac2dd01ed340e32c8d0299af196466b4d1191ca086a376c3170dd92cf63bc8d110f0916be1c587ed196216bc18b830b0f9a1f4459e87d693e719043c28791147e27cc3384d138a0228fa688c7030f0e1c740a54d0f90c20f5c42d4d0d925a1bdc35887030f0e1c640a546ed862621920a5c6750076186c1c7839102960504376891a896711ec25949658c662592685c18d05cd34261e5855b032a144460986050c1613cc023402387960f8c1ee809100a600940118c129a0f190436a4d05815a24b23b0c7610fea0ca44184a0986b22822681c569060133fe326894499f30a1467c4ce18506338267ec659115933e6192895299ef163c2864cf5818e02fc3cc4cef828e02cc5634b09816622ca321c14701660c4c584440189522e920bfc17702fa0c540bf427d8b2e17c20bfc91d127e0a742008643188e09f40bf4ced817a030c3cc49f5828e02cc4fa839099d30a141928aa499cf031c05f801499c7031415b4cdf89e233a266dc033077133663208315199b1de43314cc989e216045184cbd817a030c3ba4b0b8952126c58545af861616bc3eb4cb9818e02fc3ba476186460c943f946e58fce1b3630d8920845709fc381870b0f0e2d6451d86710456158425285b10dca1d8204fc123013e1b3265ac2dd1539324e16e8631192505be2b8816f09f532b60c68ac8995700240098bae8cf7035c33d44a584fe19242528b588f37153c3cd42f3830a0bca654c57b19c51fde31887f694af1a6452b4bbd850a2ef2124c31304910846020821085e70a341794179851a05e252fc04114bd2b2e0208aca865b18c41964031832e00c2459c0411165326e0208638947b003451e47f7851a1fda2d0c6090b4102ae14780aa96970cac5a54b4589de2d121bcc28b06f1234602888d0940f0c8c5034b0b86522c2a099c6090265298618b8a60943b18b450e4af98a9e2be246ac54b11a91e8602087a0992b010457d4b4f8c662d3a4a2c49f12892016315880494d718b45354a178c5a285a087c629021d176e31885da8b4713f42d147c986661f2256ac32f15a932461438cf482d708d40b542038506080a3cdc4ef0f35321e2a487ce94f70c9c53d4c8384fa0a7263fc03f01b201e263dc14b072931e6129807892c71fa44b187e68b9f1de43c287870e3a19c42e7838e950b2a1443d4c778b3a16245c34c6b8b2a1a3262fc59916fd31762ba8a3e829f066456440bb901602ec42341438286053a252c2ed036705840d940bb80be02ec56481990ece125c2528b0b9616196400840f78aba096c61d81b903d502ae06980f7015530ee2ae825b18fe01e2617c1b503d530262ba8a44930b15744c24c078316067c00a4c03868a0bea54ec63115392ffe5ff818d0306064c3944bff902606640c387329457062c5154bbd8646066c15746cd80721b325a7c45501ae11c24f9c5a913e52cf602f8bbc941b283432f4949969e107459e823912912fce0c9818300292fbe144872897a30a0c16e82b0972f0a0c16e89e88b5f30ec3e8457d8afa16ba5a5c58b0402085a287c4f10a1d258e31881bd12c52d1e280863691bb0f2c46e8a2495cf0f2c55d88dd91ba1182124c71d0e020e540ba82488f171e2c49f8b2c94bf0d54381878714be2b9a216c4f108592d162a78510954f14e455346758852109c33a4b3f832233224f6c9ed05690846381878704221e8209ac2fb026a0c0259cc14d062e0e4215dc14d05752c3e2268cd2826b04d40804341867e0d02585c29301f6335c00846ed8446089c37682bc940f061c5034b098dd20e42555c18b17fd251624c8aaa85770c5c4a28b2c807700e401d82ba8cf70a4c33d4389825e0e22577c52f0a52058c6014aed850a259256bc355069e21a233dc4550cf50bce0da8a8709e605e4179817095a7150c4794a778796156c1f148d18aba29da2fcc5fb0bf2234255ccaed174529ee195883094ef111c1f24a7189322b4a122c71d0e0209123f8c7f10676204a491cc5110490916189824502eb05d413e8c6a848b091441d839112460e5252ac3cb0aae0f72528c47914d1293662888148d5b14d44d1424984921ab2523c163175d28f60c081e904a6098403c4a39837207a250fc18303261e62504c3571235270e4e1885e8d1b19443464a058a8218f24fbc8af026a04724f6c1990f31274e19e884292ef053418b874092af03b4446492384922e7241dc14102961ab20bac175107523362c888f2907720ec14d48c3902a0c5441648558ca219aa2edc4f70bb5203e012803307c11fde0078976808f02fc0638bae8083011c30e80410fd119ee07d80aa808f011c31080410fa904ce309813314a915163ec868f06e20b7c56b87d0808f010446180470f9e187c2a287e2885f129c39341cf90960cd44074047808e073c0e588c30c42187c02087e30faa1fb433d842f0fce2bbc61787ea8cf70dc418783190fae1f343e88855168a12a439343d1866e262a023c1cf0082011c19b87d0808f19ec46181cf0d1e192c31080410c321f541b883d1008e33c4393c00900261c9a33dc61f00821f8a218c6530caa004a138c68b0cf5073e0e580410be61fdc3f38b3f039e1e14138849f0fda) (ReplayFast.packedGroup 6 0x34922b5c32110a914ee24c842e8a17311c1c78391028230f2283c28305ba28a227dc5430a150d8619e81871446087a114c36105da08a4338447780822d8221dc62915d102962ce85890021028e05180a519ad10c602086368813196409a440187f6101c2d242c788fe2a7a162c7550f0e2ddc61b8b8d174606a41ea8347095e30e2153c0bf159105a60208ad0825306d451e41198c5a154c5294037862e11fc0818c4d044a29a40a886390c7a32842f98a6112ee1e143c1842702521ae43a2803709ba02142e986c50d6a1cec397843a82071c5c49f8a610c7101c669f8bc68057067c0c583bc804b18b451982830956128424d84a9004a00ac308860d089a1164655810305ba0a9c45b80710c5a144c2c085630d461a04695867e820718b4141802b0c1a114422684a1018a0acc6518ca50206067c69a4103916e01c631e86390c3e23a42a38822805718b414180c500561aac35b402b818a0a0c316849b0952040c08a8cf3023201c401582b28233045408c813112f632aa098c7670a721cf208cc6530862002437f85390ecd045629a8437002232ac00480130dfe182c1dd854315b6036a081c0c5050618b424d84a9020610dc0088cab0012102400983b90f51040e250863d0c6e1874060c8f508fe1fa2038c025022a12a424d84a1050603140558883058e035c265402b818a11840128115067612a424d84a1095618b45198283054e2e2c0198ca3124e0ee40d180111106319c32980d700f2185c1ec84fb11a2040a012c4a909361284255862d14660a0c062895317a205cc012844d171600ac002800b0cf602ac00880d70ca610dc45688830c2e068c08984e90aca15ac2b8821b04862394351853b0d020d1c49c83c10c7a02540608071113e03ae23f87d880e30c2c038838e818323e423f87ec812b315444540718e2e1d3428389c718a223f2015c2830c5a12a44a98025089a2e2c0628bd109361284519802b195610dc4568c110ece1cf445d875880571134254849b0942041431f865318ea265420081a1170a1c9c004830b08fe05441dd87410cc612bc23b80ea804b0a0c4a980c50c5a28cc012809500e20e0c3918131026e04ec08e888305b200ac52340258952126c3298431002200946708b7e812b126c1418953095218b4655809519c203040c588ad08a21ca204ac283154a28cc31680c5093612842658723058a12a465588b717a2254c2558119004a32440b28169012a16d42df853b17e1025645b85730cfe0ff42f0852b1a3d009625080c5116e2f440128094823318b414184a9093632ac25084ab146611445c0861702071a8c2b5867e812b1ccc39e89dd0ed100961418aa5018a2f444a984a9093612843168a33000a000c0198009004a00ac6088653116e040c08c84cb0e460dec34388af012a26741ef4723893612845ae41198ca618b4039838306f21c8c08e8a7f026e21b416c41038ca6126c250862d0506031430b81190ad615c408e881d020627dc09b868898230a0c4a98033018a11342304b8b88622e2a5c0c4a90936004431684510506194c30b85710aca003c0058005018a2e044a98bd1058e068c0898d109273114449c4bf1834e18ea5aec6890d0612ac2548d270d4527be512818b033e0eea4e5c12d01b9267631c863d0c3e1df42a388e892730314230486d8c5a0b145f881c68e47113c228860d0c5a01c41c1813110da0ef434484a90e4521b63168073070604b4436492780e202ac1dc41198232069c45b8638823322dc141862d086e0464374849b09520a7c4ee86fe8dd327bc41144018936100221bc653086d0b1e31682831106004416386530c2e15ac3444119818a04645e844fb8996123c20384fa82cf058c0b382d08a4b0a0c16d82d083b305ec0ec4139906604e431085248273188409c86e915a2210a374c62b0d22304442483d71396211a09cc1391065038e37480e301ca22ca374c9390722038437441398272284423f8842827304e45928525959e210209cc38b1a8204e441988310a4a0d1c1a48a210cae20d2292c64309421fca09cc4bf089a26743158b5d182214942d38653144219fc4938139047e01e2292c4bf0c56195c1428a210cfe185c1be856b0a4a17126a0c4bf0c561ff42d34d198c5a195c68c8896979b1a3424c8bcc9a7f25a45ff40358c260a3c50d8402805b0ca402e8035005a080410a46b78d6e1182287c5890a1d2d7e1478b5e9a7b063432b8285159225b40234b378aba06441e58b3698f307bc63c81ea92830d244eb8941167133de6248cf68a0706f4281494d957a25344a54d3b89362f2a69cc4a9093606820e8c1d1125924e61c889390f4131a60be8c68945701044cb41e583ca28aa69bc25b04c6002c001800d0e512e265e68b890b062122229c453098a11c269ac18b175d34ce0208a9e9a63307442649c38c3a270a3bdc77b072134be67583909513111c5444d2d8b2a210a695c383099521a613b827910d134a60d0858311ed131e26386829a4f16d46554d2586f60b4253cc283031a29e2691cc51174934865cb884c9a37222c1a488749a170ad468582b089f713ec30b456f8ade08e42e24cab881200446554441826e1244265427d888209a413e4ceb99d61c5a20bc8cb1a350746067841681b7194c32a80090862036a075c7850e3a1ae41ca80eb03a218f268fc1a70c71))) (q (q (ReplayFast.packedGroup 6 0x228c01580c10ece20a439282e703251d9e060884706460304423818d054e2b2406387671222241413189b511ea279c4ff4911805621e431080c1050a1f042e68911105218dc6848912936b211c06083230206228c01582850fd2342c01b80c51015088e2ab8a308183223c06088f50206228c0158879044626d2060c4d10182271a4c8c2891321040e3f4810311ea11fc4e349a58c422b421d1c2850ffd0aae2218a5482072694482869d020600ac43c844305560e8c4e484930a6a2902155c103005621e44d289050f820b8441489c90a6a151c47e8ae7055612742498cdf0b252696081802b10f218841708afb1051196e24e865a88c718fc32089a512121a5451041038206118a313c627159d24a63818928892b12542c949dd8c9e19342c949c78056284443c49a58c8e1904447836b12112446015875d10f11c3e315868088c7118c4b48767018e1c3c15b4537818e0ada0c9cbbd108d05b61d883ab06de26ba015c19302da031c05f876700560b6c231cb83108d064e081802a82db00ac5dd8103865e211a015c16d0c5a228c14187c1004a202c0158103120e1c9441482dd18ce064c15782b3018e02fc3b38801036a14dc2d28cb300a204a41a1410382062342015c16d0c5a040c47a82830f8200ac3558463018e02fc4ff876680571844228844d0056069c4d244638d5611842498c4882db118c05f845119a6118c05f8a8d0506340441482dd02da0aca231c909151a0a0c3e08463018e1d9c3f489c705ba060c0da8d0911fa29a431b847d122223ac07b86331965271e23180c70ece2a34414870f138e13cc4d2447188fa11c447549c7951a3402231c7e9020623d423189b5893e241a44bc47d14d1118e4518909020623d45fd847d11d61134250846110160f2c18b88fd0e4a258c231882882071344081861b018218e2081c9090206225c49587e9138e11fc41489b50cd633c424c85931656160c48248979146241c3f48037004a202a0b6c18d108d040e45181031052009440587e908fe00dc483868b02d9040e012880b1146271c48387e9006f11fc01b81031671064e16e8025032a06340c181930ece25a42288343142e2874053816f112d271e5cb8846936b0cf4423470f936a211a2e8c549124d088e46b87bf039b191c18586210c6e06cc3c2866282430d2413f8621057a0afc323830b0cc207841c882230ba207340418121123506ce1a4827f0c421c74384870f03c20e4415e82ed023e088c04181cd18e606ca4dac199030e1d9a377c6ef03ed2676483831918152656250849f1016241c059864106322c8a4bdc47d11d5118e2ae84430c8211343e0849d09261284331859310161e140a3871d0d721b7c1ca8391173e118c1218355111e0f3452088790cb613841458633169e185c27c83b888c7110c46b8c1907ba01141ec87e908c611340a38461072a0e44056822506aa043408480e700fa027a4b1c911149d103e31f86fa879f103c1e780410c1618dc29a841b0a19103e207882912c6122465f859292c7159c2448592881f18fc3058963086214d42a4890515ee196c4478279061e103c4d1465b8cb619642c9496388ee23f24acca1517b51c964ac831711fa151c3c2871d0c7a258c12587e908fe1c9447a4963872a051c3f4495991fa151c53086368e4b241447e85470c6e186454681a7097e1c942d3493991fa151c493c43110c1234624f88f490db0a5c250880b19de223c436835510f229a4457c28b08fa23ac319844d079633f424e829589260a52436c147016634ba1c3cc69070d03ae436885301d618e430d86211152009443548818c5210da436c4a1113e03ac64d4855815e320a40ec4ef151516860208b46822f154c2d08a9c813729a44c1801b822e1fa2000c22900360d7c51b8b59147619c404d815f00011b062bb8c47182e1b0461e8c7a878b0f341e28c1a8b83194c2e047a990ca0c443fa4795819e2c223afc8451242211a3a6c0410c3e216a39dc041132628c2398c47d193517e651588668a7f14fc2fc85fd11011cbe3248bec8e4b12fc34887fc8e47155c4da46b7850e27e22f0c7250e61173e22385ee848b196430b41178ba6127c2f085d30c360e2c3ef87db0f261fb432085cf0fa632c425086630f9a1e1412287cf0c6e06f408b45cf8ba61cec2f082830c62174c30d85cf068e0d3c65a87d70f9e124c24e872709ea196450c86170c6e2d243f384590a6a1fac2c089fc8b9f0c5c320861b0b9e1e2c33845cf8ba6186c28b83170c6e19043ef87930926127433187270f0a173c2af871d071e0e44113808302821d7a2f0c7d50ba6186c31b85e10fa61adc3f687230fce151c3c4872f062e1cee25087cc8e5f19041aa85d30942198c59e87cc8e471e5446e8a25031632e235bc49f0ba517863ea85d30bc21f8c24f82770fda1adc1aa861b0e061e1c15f846515c11b1637b87791a260a6a35bccd90fd917862e9862f07ae1f541aa861b12de2554065849f095e307c4ac87ec8ba719b42e98a69116e18bc2f0896e8ba71f941eb85d28cf722dc317844d07ae27842f0c9550276121426645d399421f8a0a5c31306aa343208bc5350626072c0208493093e12743f687270c82198c3bc87850e061e1c38e81170fce150c3f58c610c621f541aa814a822f145c27e81170fd6173c1aa8cbf0faa158c4b145a58c5a) (ReplayFast.packedGroup 6 0x19ee33d802a8ba7174c0154881910200aa08bc117005522f64f7802a823304640154437886e00aa3afc5170ebd10ee21d802a915f34f401545038a0600aa455ca730055228e649802a911f32d40154879953a00aa436ccc700551e6e3cd802a90d323740154861968a00aa423caef00551fde3fb802a834f145c0d34133826600aa414cc5b00551b4e369802a901722ac01546458c8a00aa3f4c5171519043e087802a865b0cb401547cb97be00aa138c2710055180e301802a8f8b2be401545db8bb600aa3e0c8d5005501be037802a8f5b1eb401547bf945a00aa3dec96d00551ed64ae802a8a6314c401547a5984e00aa3d1cc5900550d8e1b1802a8e4b253c015471196e600aa387cb9100551c164fe802a8df730c401546dd98ae00aa365cc6100551b16637802a8d4f2f3c015467798a600aa32dc7a5005518c6578802a8c5f2ff4015462997f200aa2eccb33005517465fa802a8b8b2c0c01545c3971e00aa2dfcb6b005516ee57e802a8b732c7401545b395b600aa2d3ca250055164e33b802a8aef29f4015455593c200aa0e1c1c3005506ee0dd802a836f06dc01541c1838200aa1ebc3d70055154e2dd802a8aa3170c015454f8b7e00aa2a6c5b3005513de27b802a837b06f4015454b8c5200aa299c62f005514be2a9802a8a5b153c015452b8aaa00aa294c6310055149e2a6802a8a47154401541c78a2e071a290c5170b8913d6299802a89df14b401544a38a5600aa24ac52f005511c6294802a88c7145c489440d8b7200aa1ecc52100550f3e293802a874b148c015437789ea00aa183c4ef00550ba628b83d884b7152c015417f86d6195c38741318e160bb2021c28506361f7201fc3ad0756097c1724003800628440bf403d833613c4464400d8a861762005c0b51849000e0068003001622ec0bf8621001a000c01f800b118e11344f0863700860034001800b0a6a00f40118130807b14d4021803d07c60f2c4c287bd0a861f120bfc7a304b618b43e5800d0016000c319817e84b7096c3da800d0006002c30f88c70c71096e021803f12dd05fe4638a6881b3311c2bb8c17123a0e92068c6570d021a0c0688aeb05f60be4149897881a3003c148897905f902ee12b8cdc805700ac1e78906805700ac068840d05d2072c17188a310c21fa405d88f50082235c45e87c10f7e0c54231890513ee202c059814708e223f463e88eb089a0c1c3488909158e29a444780d9108e096c221855d0cb60ddc03d817f0d621c0438c89f314120e520bfc14701660c5442a82a118d205fc5ce8aac86ef0a2c319807903720ddc0fc82d90606035c388430780561fa42068c7d11d6113405d88f508c6241406882e305d21f046a0890914d203641834471805621842318905081a228c18a88d888c7173420680d100560b8c43087e9017623d402086370c72244c23e83cb11d611342508461115e02b44a6888e881b034401588610fd202ec47a804108e224142e8882905be21e413b840d120e267431b8639122611f41e588eb089a118c23080ad13fd11c6238890901a21fa405d88f50056218424f84a1132a241c405887914d202cc16f894d1052223c36288af0a8e23f2238c0bb11ea1a7401588610fd211c41a3836b06e2223c43488791a8223ac5578705123a2b0c6054471817623d43e0849d0926164c2da8915160e161442340d188e2034441485d1120a02ec47a86c50a6a12742498cc90b2511c606887251051103642380bb11ea1a6c24a84a313b90e960ba872a81a300ac43080d108e20e9445183cf120e00ac43080bb11ea26743f4804110da2424423897b032218ac25f855b0a1e169a068c02b10c202ec47a83cf133a241c1d288a30fd2241406888d111f9034648283cf120e00ac43080bb11ea1fa402080d10c821b72068c905079e241c0158861017623d44ce87e901a227dc40586fb024b02cc0208b47054103461d288a3079e241c0158861017623d44ce87e9008222f43df86610c6e1e1429a871d0e021ae442a863908fa10340b9817d02ee1a9c42386cb04c607cc0228c0b10aa02cc0a3892d0722039c09280d0881b00ac43087e9017623d420682a091b300ac43087e9017623d4468c04110da1b7648486911a8225ea238ca2b11f90e961d280bb11ea1f04423825f08e2223c18e83b10752056c1b34471805621843f480bb11ea0e94423825f08e2202c05983cf129a241a238c15917890f3e05d88d081b31fa423e88eb0c6602ec47a80d9098211c21d2c02b10c21fa405d88f50d361a7434a8907133a2424320896311fa0f3c4fb880b016627fc423802b10c209e4447827710f202ec47a87c104be27e446c83a50db927fe0158af310c127e6015886104ee09e443c888f06ca0c741d349f78176128447a497b92f618e224ac0bb11ea249c2518494938f161c65f49b593261eae1e585148b93101c09a86130ae61eac2e482f900e61c4249cc36505160bea493c337199d174601585d092230ec41d5826506cd1d9e13c830f05351c9601589388d8b00ac49345cb8cd60c9624c8b8884570d7c11542f180821b1431b4193888e01b42ae85ef0b962a22081c3211919030613c82f0817700ac43081690fd100ae06080bb120e1944193802b02060a1424c84a70956164c4238201026a02fc68540bb8182064c4058325136a02ec47a41938206)) (q (ReplayFast.packedGroup 6 0x27641014491864e2544143800f0c0a182c27b816f060204d44b0849112b516ee40388f9045e217447b895111e61b2444f81cb061224a44a788fa870b23dc364889f0fca072c47c822f10ba16ec4d5828703060c14193833f1116201c1c288fb122224cc43a892911e625462798076926706d43198cb301ed244645b8a68870b23e4117885d0b7626ac19388f70d922ecc4a783850c5a20021c2c91111e6192c43a89330a7213dc1c2494f91f2192c117885d050e1134315861709f22512499c621126322dc31d45bb91f208bc42e89d3098d0e1629786c50cee16ec1c249298c4219245cf871513b208aa364c8f9045e217419982e10f92131e4b48799143e14da117c22f108509661d184c700f1040e16f86510642040c1b28a59075609643644915904a150457f86a787961a9a3cdc64d06ee15342b9422f91f208bc44f8929122a209447b8041130618dc3cd8ad292530cdc34c859519fe19aa484c279061a0a6a117c8f9045e2094484891580822ca2484cd2d1086209462885cd07162454445890911f62ed4325854b081a148c04b49158f5a2512484c66d122a2422195c62d195d08be47c822f0656210a48cc5b5012d24462c68cbf12890cae13189110956201c48c832b128a129c24c8b4b0fca05cc0c7818113ea1e641a389a8923312ac40382630b2a17344458915176625142da89a0922b23ec67787e4922714e42184911862624262558806869b176c3cc422f845e23e20a0c34d02820e42483c6c50cee0ffc482cd37101523f629a85390463152c04bc6810cfe17a404b813d07fe08c42e4838491eb03f417e45d98a6a14e42ec422f91ee08bc41dc04113051dee1488abe845f08bc2184249874e0bf407c879e845f150c479879b108505d61898701049205d441d4093871621244c683350ef500ce1d5822f025a024c03c4027804e00cc44844059936218a08ac00f03fa017c09a4033914a0454019841b17962434249840491d711fc3f548e58a520b62470ca5111d9159e23186368067101c5c48032840711342998616806724343f5890b0406340c2b48567127221ec31284070aea00cc07d880d11c2218c059831914ca24b2470c96905c221242c483fd8df218da019c203002a00cc09a420385220a4c00a416d879a118208ac8a5040604542038b8902d90df624f88f682db0f342ba8567127221ec485837d10c605b4486800507fa1284202ccfb11ed0ff62038ab7081105b648680c3101a0c645328d04822b080c452820f022a0be420d848b179504561be886306ca04540b6880c86fb001c002828519ce0ad4603819907f9045643d81151219080e1018569041f129c24c8bca840715a4452820f02da080a107c56905160d941be4203901a21ec0038005121a0454431828519ce0ad4603820f07f90456485857504ee0c6451f87850e020a74016c0b30fd5009e4528891040604543478695121623dc013802d0086218c202856902db106c69d4003800605b246ec00312210f1600183c491b3000c66d48d7800631e201ac003006922be00188ae91a3000c68448c78006345245dc003187503de00180f690d3000c434486d80062b9a3d7c00319490936001824c808f000c023406f800601ba3cfc003135d1dee0018a0a8d93000c36441c9800607223b9c00313791c8600187208edf000c4dc465b8006196a35dc0030d751da60018c2881ff000c07f4747800626221dcc00307710efe00183be8807000c20143bd80060ef21fcc00307f11b8600187ae86db000c1b64687800625422e4c0030d0d0ffe00189328747000c498436780061e7a17bc00311c9042600188e081fb000c1b34079800601e2019c05f109100b617b856906d60df2013c68f12161a5447b836b0cae0e8c3ff82f910c6182401386890ac6101407e8108804f1ffc1498291002a18541b582f9026e25e4088800301860f4c019802707fa26240164115914a0dac32b8b35022a1ffc17c86090b921a0a08ac8a506d6195c1ff86850d0604542a543ff914a0dac1ff8b350b93124408443ff86d62cd43dc83fe880b20342ff87ea87ff106c5a88bca86fb106c5938bca84072294448831d1091042620d8bca807300e4521409f8eea00ae01587770b9229a41be402b813e29a439a8003013e10143b783bd07f2100c1dd86390c7a1864310861d0a6a1dcc101802b10da008a04fc003077a1c4c1dc847d11760ffc23084a10e6a02b43a3861b0c82051c18b86630f0a1c7435c86df072a0e44084810d0c6e08941aa807d0a6a027c4e0804501cd101664d829711a222ea1ffc003077a0eec46388ba86fb000c39a838b077a0efc1fc8403080a235c3b4837d07fe0c141848b710dc21ca450e8d0a8ed3235c39a80c50e8e1dec18487688ef7000c2e483bd077e0fe4201840516e229b4576437d80060e2c46b864b077a0efc1fc8403080a12ac3b48b710dc228741938135056a342c48c807306fa040464b4769800610144a2815107fe235c32585c9077a0eec46c87690c562ebc13a820306922f04310877b0e2a12bc49448d9800610146508944918f31c446348d78ede172464d48d581660c6449648d180060ee41de84a101921182464cab108e5172624f88ba8adf16f41b986848a2f145c2e441938a2e064a119c517046505be28b816e822b145c2b7402b822a00aa40ec81d0055) (ReplayFast.packedGroup 6 0x210c31584c5034217040f18a8283b71d54381884300aa227c12f8335022e05e41d6876f042623cc0f288fb0b7a15bc39088750392188403b827f0c8e16fc120853909d606a40ed876d0a3e0b04541821708ce161447384c50341079603b8055113e045c421833502f20724170885d0e4221d412f83ad0ede072c0f288f7042608bc4794213832216442ac8217047217a20f2c7e500ee0d7c1878c4311ce072c41d81bb045e15dc4794179908609d40c781810f321f9402a889f066a045c390887504fe0d1c03b81e502f221740b987670dee1c0c55788e708aa010415f80cb0dfa24bc3c3819111e6097c0e58a2b11ee1574109821b0aea165c2c28a45045e06843df84c511f5084e421805b04260e8c2f488fb0b521cba13ac07703ca05e442e8041068e015444f8843066a045c390887504fe1f9412f82170aea22f43bc87850e061c0431c82bf01c2252a117c30f008209fc323863705e2150c115c539045507961a38055113e210c19a81170e4221d413f80770c8e097c0fa82370ede0ec4170885d061e0bb438686b1129602b40f241179086015444f811710ba031456a41799086015444f833505c22b540828b8317d1045e02a889f045e045c1d081e4822f09e403b830f0082191c3f2884300aa227c19a88b50f6e045c45e87790f0a1c0442a894b0ece02d40b9817911e605dc35786370c7228ac29c84ff116e11f447b86dd0eda2a0c0d084810895045e08b817911e5045e03b80411086015444f825f116a1edc2bd88f70d2623ec000887505be248408b422f80ee0876056894c83cb01dc1a38843066a22d43db81e500b60e8c1b688fb10ea000613c830f0c8e010455e894d0fc21de4381870b0f0e00020f2c279061e191c5b1811c824314e447b8113966e23ca02ac0550fc902ae090863680ab210c02a81e511e602ac0c0818d031e1e6442e85b70082044c31c8637116e14e431740ab80aa210c10e88f704c6164c42e804103ca23cc0558329022618e431b88b70a6a14e422683d719e618bc1a640ab80aa210c10e88f704c6164c42e822f04ea02aa2dbc84300be2c2c3cc411390ea01dc18a80411a36038c31c40ab908601dc69c858513ce085c10f8ced0f3208040fd805b02261144441888b00f2032c55e80ab0ef221d468d87030f4109d602a8843043a23dc131822f00ee164c42e831504ea1dec44586471a722af42c289e70ef2085c3cc870b03ea0a3c68d82ec845f08bc421459390860cec4f186c9045f01742db82150ad234e210ec1e511e6015442185431456217419d8a79045d079602a8179908606442ad850f1a71041e1008589043903be59b884280ab210c02a885d01de244c479883b166e23da077c80700aa21740598077062e2e6c0e588cf116a1edc07788751936190c49688b706a60d44358844d0e321dfc2aa83950d82032c48d807f15b103be02a885d108606f4077888b0f7a05e4083818f0f32035c63e88e682f329ac47d8c9b149e22dc29a8592820f06f402a885d0082210c0658107008a14ac0f6826104a618e463f88b6820f201c02a885d016601dc18b8b9b159a039c2fd86cf123a24fc3308575024a041a077c80700aa2174059894d00ed01561c58843031a015407781e510ea0a0c16e8529037a254460e84f702f10796077805511f6210c0c68077100e0c5c5cd8c350cf615d4083c81d11e503be02a88fb1086063403b8807062e2e6c0778875130a30d433d8c1d159215d44798cf503ca281a077c05511f6186c421818d100e0a0c16e8951183a222c5cf86390e2a22dc3c38b93126623da02ac843031a01544c2828305ba18b44a881b512f62a1a02ac843031a01dc403831717360a141918ac90cae02b467a81fd16b60c041a383ff01de0e441308717042a1b6c02a8106930b01dc40383171116346c4a1c64712862a4a4bdccb30b920144094496f804a04e24b6c3070445258e14182dd056525762948cc292b70a0c16d82b292a7060c0db852f18c517862a581c117b110e6306844d089e329a1e1c40b0786178421c495199ea0aca4a7c2e1134d251e2ad89468b67209431089c91652314429a8aff060e16ec2d949458a561ed2494c1bd05be09b4572836d022d23662ac858109e233f466f850d08a2061446c492596ce312248ac4f3077d17062e085bd0826068221dc25b060e10ea488c54b081a1a0247cc3070c2d22f6187892490d32364230403180621b2614382890f3116ee45e80bf10d1124612d8a568547293c47d422f939221d203bc22f10ba23e4421833d00ee20942dd86c911f6192c151863d116e113448888f30f12314443a828309212446117885d11f20f2c01e89448d9323e403b8a4f0b7720942a4891511ed12464408944870b103433f407780ee0e14479822f10ba23e44218b970f1221d21c2c8f9128a08bc42e819511f20f2c2164077845e217403b88b711f229a447d864b13a60a8a03bc22f10ba23e44e987e5070a244440380770d9208bc42e849119ea0b742dd467b8c4219b453486370a7219ea151c94f11f101de117885d05ba21d447b86c9113e072c47c86130c1e0a141518077111623cc1848929129f2ed43358cf1093234a2488c4ab11f116ee6858842892308bc42e88f9050e060c248833f12a5124647c822f10ba23dc4a888f3050e1f941c282dd10ea16ec44584910ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x22e25487a680ef01dc3f687ef011614ec2c3809589e21cea045c09b0ba501de03b808b0fde174c64d809501372dec3f340958062245c22683cb09520444230849b015a046c65e8727129a2f9c04a408b82d200c203bc65d110e00c40208639101211fc45f87db0f261f7c3ec8b2d05760d5c00d809b0f0a0d640ba8b7b0fd61f3c3f38b370fa100c601880d515fe0a8c05788f70116152c01880d515fe01dc421865d0a46036442e80a7067618dc30f88e70c52113423684c50e59029e06c885d014e210c35b80bb0c2a11444f640bb9086029c05788f70226036442e86b70176022c291854b081a00c4077826904ae0bdc2f281170f9613bc3058613038a0ad42e482c9101e1a243cc81371321045e045803101aa2bfc09040ef815e23dc06c885d0116148c206803101aa2bfc05388f3104a03bc2f58575022e04864ed8628822f148c20687cb09de13a430981a9056a05cc28287530d8e075c02283e481df210c05380af11ee044c06c885d0d6e022c291840d0bc6111c21e80ef0f961714277860b0342022c2a580af11ee1034053884308c234e424284190d12086c1ff823b0415044e01880d515fe029c04580af11ee293c47d840d0a9610e431b861f11ce118436e8805078903be1ed8460814f022c05788f701b2217467a80ef11f6103405385d110e903be01880d515fe293a06cc0d500622bfc21840d5811602bc47b87c1108503260078007019102ee42182b70562066436440af8062209442180bb113e02bc42e832f01b200c441280af10ba02ec44f8843065e33d40c38bc701a903665dd80d58eba21d2067c0c7029d03360bd853e8183028c3b4850e817700c441280c110ea033405d8843004a338447d81d311e5033603b80cd11160c2c3238031104a233c45a87b7100e033c42e87e513e21c5c49f86d518a223cc5d485a6819f0c2c0678717069605040ba87850d81033e49f80d8819b030443a828b071617340188825108601dc32e86a3192a2d245948c5110ba23ec30c861f004a0c8c32b837b0d06239c17e862f12f10306018875d104902ee64a885c815f00c464a8824814f00c42d9408b8062248a02ac26104a601e2018c055113e022c47b803111e62a8c4d88997116e188403788748063022c47b884300aa227c0c8855b00622174218853d0b4d00c6421819115aa0b844e88c330061022e03b80a71116022c0b98843031a21743b386fd125e01040c0818f0f3203bc47980c100aa227c34980af100e097c2ae80cf019a176405d85e90be218ec03c85b5087a22dc06a81a10c56114a067ca891812202a045c0ef11e6030402a889f0d26029c44580af100e210c12f808b019e0b8442e87e500822b0c37b87550aba0144223880b0bde07b429c84eb0a39033e045806b00da22ea045c0c11086022c02a889f0d26029c44580af100e0e8c048885d019b15d403b83110c8e1f9456186b10efe1992045c0ef11e6030402a889f1086097c2ec808b0c3218ac498408b8aba022a048c25f065e24ea045c0c100aa227c34980a71086097c05d85e90be216d404580cd087a0682045c08b0122086454081ec819b195412c40c19086033408980c110ba03342e688fb015e201c03b80a71116072c06788750c4a09fc1888647149e08ac17840cf819a23ec02a889f149e14e44944071865e01c2066c8fb015e201c03b80a7111623dc060885d019a1e14380894b01661f92066c077015e201c053888b00820c4442188bd1a0e15d4479819113062072060c84300aa227c19782e1098e0cbc0c6894e814f210c02a889f04be0c7405387bd030207f414887ff042e23ec31188430c6e26c429c88cd11ed029e02a889f10860c74053885d05c2131a053c055113e210c18e80af018203341b282df014e0574096812b13a9029e02a889f10860c7416f825f06ca0ea41458879168602bc036808d019e23ec3498a270fba14840538a00819f01dc421865d0cda1a7c50186cd11e50336060887500ee02bc40383190fca02cc13b813f193610c445b8535089a045c2aa83d7019604b4566815d008a3342060c055113e210c18e80af100e097c03b88b50f6e033c59083ad0fca23ec1a3836501fa02cc43a807b019a030447b40cf80ee02bc40383190082015444f8843063a097c06783a70fca0b7c0598875125a326c13b86f7116e10c4381844d0a6a045c299855507ae032c4b088c905820a4c0d482fd0c16125208bc84310760482079c53307ae1c6a067c0af100e210c02a889f04be01dc32e834706d60d9407e88fb0d3e033643a8077063201043f280b3125a10c43808535088e27ca060c6410632010449688b30dee1ac43c3877f0ce619c46238661024e15f2057c055015e222c421805f113e0cd412f8b0b0f32063c02e8215040234e2057c84300aa227c19a825f022e05e40e483ad05c21dbc42e81e511f602bc47b80c1107606ec2a885308183015444f811710860cd439088750fca189c47340af83ca23ec02a889f10860cd408b817903920b8442e807704be0eb43b785bd015e1de42ae85e90aea22f2057c11703ca23ec02a889f10860cd412f8179075a1dbc2b7807703920b8442e830f0e4221d43108153027e09fc32387e5020a22d43db87030e1603340ed81f503f603040f188e7116e132c06781d10902195416080b5015e0d8c0d880f283c7) (q (ReplayFast.packedGroup 6 0x20443c2877f0e3a32a44f88173109a30cc454411b8a46046a1f7c5410fd218ea10cc21910110fa614185290c2d0e162a5838486c714d429e836287c7040409a807319150f7625783db8a6611341a641ff83fe162c10b42318a6a150411840ab8c3224842a5400d801a02aa0d9c00d0365073600681cc878f003436042ab801a0aaa0a1c00d02850ede006891a835700340d5424f801a093a1d0c00d17390d2e006871e859700341fa4069801a01a2164c00d0d6909ce006872a838f058c0e3421b878e3302090c333178d044e039827281b3193c326860b18920364090851281b3129c326864f022603645c3819b16fd062e5c281498022004c004809e8227156c326864f1892182c090850c81b319343278c49052e0364293855b02250486327864d0b32166c5bf41138c9a193c2538d2281b3193c326860b0a1a14442cc859b01ab004c16540bb87560ec41b78746815f123440140a9832a261a033c1ed02b600c2032c2dd0506060c0da8a8719660db43cf805103d1018e0f283dc801b02a400688df07e20fbc1f4806700ca018c21380af0c3217cc020861b0c3a187c310885711c6105c437844d004a1e5c1eb862f08da1f7c4bc847f029225dc3a088990622010c44240af822602a605480af028205d447188db0742293a057c00d11be02a41f883ef07d2019c03280630852108c44c80bb11c605fc46d80af10ae0e8406a85f30c3a187c310841710de1134141802506961e5c06c8317107e234a06cc44d11020c1c49240d5815202ec471817f11b60e8431b40bb9132003430d83b711be0fc41f783e900ce0194031878b02f20c5c3cb40a98176234c06a85350742151c29c88db103e0794054854d01b217ba054c1210151046e0f2821b07ae1b741e283dc81ab02a406a8636817702a416488db074203541ed83cb090a02bc42b800d11be11340e284610342238c06380bf023602ec38984f10aea062c28942c981520f2c2ab8a5d0243121409040d587e20fbc1f4806700ca018c30d861f01aa238a054c0a9059206841e5855714ba084c08d40a9801a0f8c30e88d30a7213ac05487570f1a0edc47182c9034207940188213023616d43428687163620f21f1c00d11be0b240d0852303ca00c4109811b14821b742a686871196179c342861f0aea238c3208a0d076d067e293819e8593236c1d082c907b7276c46543a18742150c46943a18a7a14d40578857033f16ec1e585a707c60f740ca819f19a902be1f883ef07d2019c0328063015e10c42a48543103e2f842d3819110790d9e2938363860e28c2164c2c911b50d2e23080c7017e0684109871302360a1c44042c9889a0b24471861b149e260c1a5853308d90d361eb846c869714f41eb42c98c560b2433f81a10426046c4d8854e8593194c32a81218342046a006c00d02b1045e31581c50ff900361a5800d07e20fbc1f4806700ca018c25384990c7a2dec08d853517c213c409040ef83ca17c206ac1c5082d0036006811710ad0036164889907e20fbc1f4806700ca018c214842301aa0d3429a85230a56149c46d881f11a600343b587450c6e293c30f88e3082e0f5c4aa87df01de071206ac2c91132109c21285330a9614a446588e310de03541aa87910f1e1c2436184690fbd0d361b188cb069a225c3ef4363869a19b41eb844d08e6255409d8499045e056218fc3d7089a171418f434d91c61f7c0ac864b07e20fbc1f4806700ca018c23f86391942188420b886f07ae11342ed828312aa17140238485063f0f1423042c9822e215c1f883ef07d2019c0328063063e0b241b388db09222f8218fc11710ae0ccc18f834d02b20d8c213842309aa1d0c35f866b0aea2f9431a88db0c36196c4714367884e0564211834d022e215c199831f09aa1cfc3c385430a8e236c40f865b05c209b447183a9068e19d21b1c4270852108c31f892b0c3625fa1a6c34b02b10c7e09b831f069711fc3ef431f8d32236c164838b17ba2eaa164c11710ae0ccc1f883ef07d2019c03280630a92150c40f8be1153606543e483070512251c38942bb80f204242a985ee85570c5c28542a386be1292114c64904510a561fd8cf684eb0dec68c407185b601c2134c6250e5d000e16f800284c3156459840778d3201da12cc4d10d3d0576268815c84af1344256424189a21a8211dc4d10d4508be26884cc84571344265403189ce00c20adc15b006105560aa8030843712ec0184219892e00c2109c4930061082e224803083f7139401841ed888a00c20f2c4430061078e271803083b7137c01841d7898200c20e8c4c30061072625e8030838b12fc01841b189c200c20d0c49d006105fe348803082f3128401841758d3a00c20acc49f0061053e34b803082831a54018413f82b200c209bc69b006104b61b381590d261dbc2b786571912182418f815711ea16f40bf844080ef1a2c34b8076801b092c00641218b0e28c208dc013002200243894117893e00c4020811395a21f7a088c53307ae125205dc4270852108c320896a815f0104057892111a502be057883b11b502be05780bb103d03be23f815117590366131883c817702ec3ef40d586aa19d205dc04101762b4401840bb8ab20a5c24e83cb05562974174844d09420a52057c541086102a621284290a35029e2c586d2813733c42c580a880ef01040188ad100ed) (ReplayFast.packedGroup 6 0x1fcc28a8bb10b460d142ff817f01a10e7e3e8839f02b205a4074439f81d2212c0b4883507d221141cf821d8796113410e846087d3010451588490c6e18e429c847d02362102055c0ab19f103a6074849f0c36187430f884d1082192c22683e88b0f129c5bf457d8c9615f4424449f893e03a22bec68b0b9515be0e084f70a4604422b6cb190fed154e22880bf0566334c49b451f88fe05620dbc52b036d127e24f87d086ff13cc08a40e9906e1f4441882831096147c16e85370aa61d8401b88d1108a0dfc05680c7017e0ab401581b501d2169423e884d1082186c31989971966231c424437f8506234416e87af08c2084c1e2837f0a52037a2a9c8310a3e14dc3e88343004a14fe426861b15a205e229bc2dd135613fc5e8451f906e212c3e888130a3e1fcc01b85370c5a14fc63e88408a7f11340e2846d18a20f5a28fc81310961f4428f88308a6f02bc425451f804a02ba28ec21319fa06845bf451b83ca067c1748a548a232fdc31d450b82fe24421f4c159094e12645bf837707d220c4282c1690fa10e7e398884085fb14cc24d824587ae1554282895481bf0ddc12240ab852e04143b080c501be186443688450ebe02ac299884d05fa210206fc0df0c3a0a5c0828761018a21b43af437f96f6211206fc49b01be213417e8841089a0f5c2aa8955027608bc0bc42fd8c36266c0bc40df852e04143b082850cae037c17e86811a3a0bea17ec36b106e25bc3e840df850a126c06f844d095210dc5bf40df8cae0a5c0828761050a037c17e82fb01f205945758689045605e206fc02519d203141cf837f05ce037c0e587b117fd141609d822e89ff25a4063872889d7161c62f44e99692139e12d890e89cb05d42de844109c20e8c33e842889c7156c0f944df8282137a270c17509bf11041d744d586da0e640c944d18c2a181c228844d13960b4a266c55b187e143c10989df1825132e19b8cc4898f26cc3dc436f85be0dbc1b6879f15c5071e16782d3038e14a2261ca2b03b9094e1298a388457121411544c181da1fe225fc47d11d907760ee890b097a05620eec1dd097b05a43f544bb889a18ac11b43fd830a04520eec1dd02f220320eec7eb00820ff441584bd0c6e18e423e88ed089a14cc1eb84bb14ee1e940ee85a6897b0ff441581050fd60c540208297122623fc25e86b10efe18e423e88ed04260f2c22684610342199c4ef857514b512f63f5891311fe0ff441580b3020a0c5414b82a102e610661098115094213c40d089de87fb31440e583fd0fd6010431b86390a6a11f420c43fd80820ff21dec45107790ca60c281970029041e194805d0936041c2548008897714d423186f907ae14cc2aa846d027612b40888711047a01e402883e511d607b2256c377095906de27b81b7022110260d480cb081112b622a83d716222f2a252c4510f4512862ad8c1281d703ac3fd43e38022004c1f142c98fb20b843e742518592094219fc90b067e218a234c07718d5000e16f8137000611a40aa879f0751127616f826d093a05d41d4449d82ea11a210fc2df037a257202cc26500b2087a04dc92b013619aa104c19b0b360cf44f58209007a117c54c86b7190910260208ac4854b0d944d98a58822b156c4d140f7822a03dc690890e81ef2a5c08a82dd0fde1024152838b12c6031c05f802b01ee240c179863318fa23c207bc11508121fbc4b180c7017e00ac0da80c51022051c05682dd054a0c1414180e908fa23c43198a8719660d1c07b8391121a1c5c2bd8a63132d03a60a3828305ba03a438c8449068e1d6443c40e985061b44074863d019614e445144978c660db458b87728813102445444938f1218e423f8bb4822b0454204c2e115820a92154c19519bd0a964b489ab193214dc39a4115893a22a443f8a91022a0a9444a82a9121e0c2c24b87ee8553127c3f742a5995a213208ac87f0fde2a4415282a9018a02fc06388110056124c44a8409121e00dc42681a10426045432c8cca8813082424c82050811124e3f783090926128224ec8a915221fbc24e84a1921e127e5688158893b21fc69888950fde2a445e1849795a2124c0bc881089270d244a187ee803f14bc0de86ca803b007c00e82a0844308841db426f8aba018a0ebc15503ae00c20c9c26f032512462ae826d14811236208803088d30db40ad800288cf063416e81bd0a5e098c0f54237838a11b210bc21f042e0224097c12f046d115629983d7090d112618b8a8e888f11f431e44458c362b82221c2f70bd911060aa815b00f110e61aa80e28853082c0184237846e01e2077c55d01dd109e31581c50d05109669b85ee87eb0c7446e83a902b603f21f7c66d015d035618383cb0426169c0cf87c115ee297406a425b8fde02be1f88a6917420fd41f88a6907de0c1c12d86390c32010430f8a9110ce23c4141857707ae1b7457b81c1199602bc6328b950e690fd61f88a6916d90aee0ba815b02aa0aea1f8c3f108fa11fc0e58c5107ea2d2452785350831108e66f856c88330c1c1e5819f0b4e008c1eb88ed0f822bdc52e821301a90fd61fa819f082f325443343fb879629740d0821319950fc662883f115f611f423f83f5149e151c5b4811b11d10fd6478890d0237113429983d7023611b21f8c47d08fe18642f980410c362a4443388f1120611341eb846d023624342bd81790cbe))) (q (q (ReplayFast.packedGroup 6 0x21341348229147616ac0b081f70de21b8c57d82a284370ab40028833050206c43c48845060e0a54425834904fe188438a8703057a06a415f80cb0a960bfc31b8afb05fa14d440984a30436153c5bf42ff8a9613ac17ec0051066188431c8453108211e410941b1855a00144198281052a212c1a4827f0c421c5438182bd03521e1c385838b10920bfc426864b0d1610341c282fd1712072440281b085ff09fc1348229147615840b086ee85fb0014419864b0d1610ec20682f5908a23f44e442ad800a20cc14082951096188431b8983054b14e4424822b10890a5638b893f0c8e0c2c3314281800a20cc1a486210fa22b44549825d82f21fca11cc9a50fa108d61a081d4845b1e2442242078a8614f40cf8844837f06fc15a41d5906203144368845000a20cc31089971092248441880c50a460754226811b07ae14cc17e8487063d075600288330c4205e40e3c9170c7102ae0558830837f2aec1438289079a1ca20b3c4f30522185a0b1c28717dd057600289c9106503a60d0821316fd034e1408b0c8153001417f408181522072036c541102500ce01983a8809724e4145876f046a0a9200bc239109500160748831000a081c00b852500da204c29485410c3218d40748831000a081c00b85250c66048200bc20701d220c400282db0102012c00b8163055a034c090c841022711f43e840d3889a18cc5af8868802f012c00280e91062005c10382db12b6031c05f87d10e5211fc0e081bf09c226c4424404b80da204c0258b56810303a4418800505b62eec5e3816309fd012e0368813002e0014074883114660b6c0258a69109a2de43498b5302ba2814405404b80da204c00b820701d220c400282db09c228140e1401780da204c103800501d220c416d8283002e21240848b551082187c025895b018e02fc3e8872908fa15b2025c20701d220c4141800505b6005c424810916aa210430f825d00da204c0e380d30fa22aac23e8510802f090c0368813040e0014074883105b60a0c2e68549022608b4422812102e624dc14a8bbb060a0ccc18d884b106a15ec3238c0d0cc22acc29487850efe1e0416881670d8e1d3c35f81a90e522c0427d81d5002e102c040804b07850a56103800501d220c416d82ad09fe059c0b1863301ba0b3a090c06d102615240748831000a04844ad884b018e02fc3e88729154624f42f083f0845b01b4409854901d220c41e5822d155624f42d3422d88a202fc230406d800a03a44188283040e223c30e87d105b60e2c0368497108211f431a8b3b0a72263442280a90a0e0dfc64e80bf0e5101b60748831000a0b6c135805100da211405484e280db0014135806d01d220c429b833310960c6c41a86470506081c447861d060a1f4416d85390c6a11fc23e84df09c221044268849089a18cc36a82f50ef1081e0748831000a0dc442682071096293c1168399052a0db41b8828306de23440c98462845b03a441885370529081e0748831000a0dc4426861b05b60ccc090853712d21f444098aab108a147c54f40e981d2081c426822d10262d244098041109218dc14a854706062ec4425422d909a0014020836f1306212426a822c86df06f4295836e840f03a44268207073f212c3e8832b98820562115c5570796129c24c8a5d16fd081e10380e9109a08ac19580050716263442487d10aea31041c7c17501dd0cae0748294848b113412243038a8e15044b68844845703a44268207045614d41818835117a1e14380876702e60a5442480050716263416f87d103d631040dc84e0860721344248005071629a414a898d05be1f44620847d09c221043198cb6852b204c11cc0af0fa108b6002849d18821f42115c0e9043b293c4264165840a05946248b7f0b1e144a103c0e9109a010400286371692260c2a188130a5206f442282df02660b42074c00506e203a442482070456183c10e422b800a1f441b88c9b044f11f423f88410282109a10ec00505be20ec43c420781d2204c64a8848825b1a3c1908cf082331e7c26f40e9840e00141138b7f01d2212c34985cd06e201041c58119108a08ac48889c5025a20d462886391026263416f821d122e1392096c005025a1fcc074884b034217fc3e8422b8082182c4c982948233001448986030c16046423b8812844f1a4c32989ba840f0014349862d06e2010432a8683039213140d8c99b108103a600286930c9627142da83e8800b1f44074820703622114002884903960104568863718a214d406a4207800a325407441b1800a11dc074419783522dd40de4005800a326c074418582fe16e207fc22d044e0e3a002c7d1000a211407480ff1456212207fc47d108211fc07dc913023500163e8839f0516001423f847d10821134319851c800b29a43e8839f0516204c0748297106e2134316837b0cae09d407d81970056114435580051842081c11c8a6b00e62dbc19580d7045606c207dc813073e21340c288490cae03a402083fd13060cb2002c00505f60c0c07f80fb16fe129c1a243fd9026184408a427589e60ff20c2c84d073e204c2ac827509e6061450e844f084509d61cf828b109a18b440988d904ea0fa6253849916fd09d63e8883701d2204c1cf884d0c5a0dec1f4802b0cae0a2c14b849f02fe32bc13a8aeb01f6300a24fc50501d10fa62ac85cd09fa0a5c0cb875107a6) (ReplayFast.packedGroup 6 0x4d623f813502f21fd209ac6ed026a219c432847d10b6113423f821303422cb45c387850e3a11245cf835510a2213c1458659025618cc456885e826b11f442d847f0c5607144aa8d0f0c3a084c0d08b87022e260c431412b8c3611f442d847f132e218c5bd811a82432d0c002411983a20462089c2670009040e18e800481fb0bdc0d240e98d1a0012058c5c905a102ae0a68970815309f4002408195aa001203ac337000901b612f8004801f2b0c4ab40038ca2000c00780048007040c34c82df0ca2093410f87e908c6000c49c816f0c6a0a2c48b844d12c9003e12f81910996107416f828b06ca29640078b4b164e0e9c09580110201012e3b480048087166c0024017949e18f423f8980801f0b7c025836505160922002c14b000a212c007806d02ba02c4422814f033e20c418c825c800b003c42080051066284c0ac400f801e12ac0368305001e075414b8c8f106a075c0368305001e02ac41b87d103aa0a5c647883506d614fa007c08100da02ac41b8005106618843f9800f022620c418c830d109620d403a856a801f1fcc226808100da0c140028833001e20d4188830d109620c40ac80b70fa20844409801710921c8c1138844802f02a4090400f8fe6003c32886590cae212c42680e90376005a007c7f3089a02040368305015620dc07e8831016e003c021830111ea04d403380e917ce15c4394861708d6264209ac84d00da0c14055883704460b84090801681fb02040368305000a20cc3108319109619ac03ac49909d62e244cb8844801f11340368305015620dc05b8075001e1ca44b480bf05c221b40d181be801f02ac41b808100da0c14007897900ce03f417d820501d101d62268005015620dc03683050fa202dc040883304460b844098227108a21b424580bf149604d4394807300d601d41b484f302ca2a820ebc44d03ae01b41828ce519e612a45bf865918460bec102872883af0a441498cf30e5106ee0368305015620dc18c883105c2088a00bc66d002e204a040c14b015620dc0a0884d14ce0204055883702ea21240a08cbb109902060558837026e05040ba821d07ae14cc424884b00da02ac41b80050a92150c4098845060e15dc388870f0376345c2b180811062323c18c88350fe61b840f6805107c9058e0e2842700ce0e8a040c0810b8501b63e881631092052c0368831000a20cc31081d71082146c23e884502b202c431d41d7800a20cc0b1884902960794055883702ea188408d81d702121d7c0f282130aae2902113c621058d088e08987d1000a20cc3108969055e2aac5ff82c71089048642687d108fe048431e4211815620dc19987c905c225a4394420789320842089c6150225058e0368831040e0572054c0ab106e0ccc524864b19e212645bf8565015218ac22686170227058c05bc3cd018e1182054c0ab106e292424c84eb108a056456e884080db0014419862100da212c0548637079614d41118228815301b44258113109a02ac41b884502ba14e42a1865b109101b600288330c421974054806d108a18dc05b80b080db02a4089884d000a20cc13b80ab106e01b40b9829b0d62103c3bf8abd044e20d2036c0a9022621340028833015620dc03680ad129a24b441a840f044f0dac11387d080db169c250806c8227044c1cf41218cda0014419822302b2284c090884084531c1424c84ea844714f415242118a660912089ca4f02262114002883304ee02ac41b8535036214f42a08849102626343e8821102d20e3a108c005106609dc08988450a6a06c43e883cb0a7a212452e858f16fe310410941b1860e169c51881730aea299414d414f8a6a14f417488490796018a089c65d0cda044c4208a4f0a7202c4090c53308aa0912089c65d000a20cc5098a4f016313f405588370a86151c424881302ea09b40f280ef08021242055c00510661884058884b029e21140548113024221341aa8641015609dc21882f10a721c0c3c3815f0f422b84232884082bf113429982108243052c0548121029e211400288330c42057c4cb8848822702c41c5889b0157044c0d880ab1069044e058884b0fe6044c01b87d08227044c0028833029e21143c488490c42086e490811a82bf045c0744113908200144198621022618e20a7c14b029e097208bc17f022d053e1e5814b029e0014419862103422dfc278815f0446296c23a884882bf053c0a581a116fe02c44258317000a20cc31085750b02199c42487850e0218dc4c182070b4e20c40b986f4829f001441986210c72084c05bc47f0fa101b6036815c816302c405b8849029e052e0028239106502de05b81b1106a052c4188285016200141c58499094e19a45bf83cb197e10b417385531555052e05884310a6a14f41838669146102de002822d106502c60028833016208b405b8005106602c431083630c6d02de058800510661264275822c81630c940028833043621341aa8849036220d425587f30ca220e43ce866b02b20c1453d8a13029a2efc24c82770862210456587170b0e0c0c48e814b053602dc058815f0d4a2dec36e421b9092086c24c85870b6a06c441a865107160014419822b05e9086e0d888350afa29ec4248651176211dc4098b7b120d06c6140829510960bac0d88b1f141e08d20d8c00510660a041a4827f0c421c5438182bd0f0e1c2c15681b10436)) (q (ReplayFast.packedGroup 6 0x6a40dc89cf0eea013c1e681970fd609b434c855d075e07cc268802f08c1065e0f78b77122e1d5c2268c7f0f1a2ae20c9c36d05be2a1c16882cf0c2a0a3c3ba804f079a064c3f581ef122e118463f8005005e094a0c9c26d0aba327a094c007125201bc3f5891713c9016608787d905be09ac0288059037a14ac0f84059821e1f640f081930fd60144135806b00061f5c3f7864902b21f9c16f800703de245c162874b0ec6065c2ba8005066e04a424c822f169e1dd40c78058832f16b42a18a450baa05cc26981e90cde259c0cb41ef8a86001c31a41938d32064c49441e1821e1512001c3210005043e00381e10c6e006c3f7864b021e1fac29e8543037a1f9c2d384a50659043e29a801b0fde192c345810f0fce14e43628677120a1722087c01b0fde1a2c325838b0b1a043a0f0c01b0fde1f3c31b8c870a8e15043f582710fcd070e1b683a88383006c3ec41b7949e1fba060c36f018104ae2c58004823f079429182ba8107249c002400d84fe0d241858647052a0e440f08083001a0bb408f8220801b1884386870b0e0e1de4006410f923214ea047c5970009001e30c80410c36187430f87d30fde1f8c14180070fd6103404787ed0d1620142268437085d035e5898004816305fc0e28384811f187402087d30c3e1f8c00387eb0cba186c3f78025011e13dc22685550236035c05b812a811f187430d87ef000e1fac206861f0fc6148c388408785060b74029c9e9000901360d08726800f187c3f1861b0fde187430c83d700a6001c0db81c3011e182c3088377079e0e9405884c9098a01e4004804d0792021a058c7bf059a1a22047c08f0c3a01043e9861f0fc60a0c101408f8c3a014c00381b70386186c3f7861f0fc60f5c30686530caa00241e4808f099201e4026843f07bd023e30c861d0c3e0d343f14087887e0f82029c6190c3a01043e9861b0fde187c3f180b10f9e0f5c14182110c5e1dd40ae85e10bb6070427a87d90a4e16a412587e7010e175c0298764810f05742bd81ee80a7084430c861d00821f4c30d87ef0c3e1f8c05887cf0c5e1dd42f087d907ae07040ae84f50b52176c29387e7000a0a0c0c3817103fa1f5c12585f5127e08740878053010e023c11187ed16ce0d82111c30b168108763f383c1135a07be3f6864b0405043e30d87ef0c3a186430f87e307ae070427a8551021e01043e9828307be07bc37d8c7f087e2d9c39341ef8cfa0f6a0dbc1ef036e1dd20f7c61d0c3e18bc3f141b780821f4c30f87e30c3a18641eb81b709ea184405b41b7836e186430e861b0fde187c3f183d7021e0f642a8821d0b9219f40f78a6f0e4d07be026861d0c3e1f8c1eb81ee843b01043e982830c320b6463f804d16ce1c9c0f7c43f07920f7a0dbc6190c3a01043e9861b0fde187c3f183d7021e0a0c24a84ef0c2215440db877503de0b6463f821d098a0f9c393421d8c3a0f5c30c846c83df0f5c33e846c836f035c632867d11c906660cc800481630f5c14182dd037a06dc29580b110422a540f7880f0ee9084630f87e30c3a08443f58543190e2bd43f342118c3e1f8c30e83d70c361fbc30e86310a061f9c2a387ce8037006c534412d88d2001201ac64d0a75006e00d812d04221fac01a853b0b0632fc372403d807a0012096c12d0f9d00d600d861b006a032662787ce806b1fb410887eb003619b41c582230fce16bc11387d507960874226863308c200d465c82dd05e626aa01ac7ed0c82088c3f385af003608443f582270faa0f2c10e86630f0a1c742268461015a18cc2ac8a5d04c20e2c3e982290b1e1c9c109849b091225343e6834501921f5c5df8035068e2162114c5590a2a32042308173015a2d32113c2110fd6088c3f386410036089c3e9843114be3332113c559032a0aa43d5858f0e4e113c669837f1971088e366801a843b0ba448b826e842332ec00d420788a20ef43d1837e840b0cf4002412d94d2314400d40d1864225cc328836b0d1e04b40688b350c121ee424c83e283db164400241d78c3a2a9a0eac63d0a6a29a443386390c3a187c3a683db1a1e13142e28b11170d06fe2ca80048377110c00241b18ab22cfa0d7c54b0c9623e20b2c113148103560d086fe804f009c0b28547142211f43f3402782ca15240dd81a9035e14d406a83070c4228c44d181bf03aa24340cf886304ee06c4182830f004d07561838a310a96128c2a780050b3a2f2c4cd8212837f0774431819b833600120ddc1af034903560d781650a9214d406a890b060e28c45db8a13042503560d7853502ca072c50980d482cb05940dd85470fcd06ee0d7854903520d740d2c7c1000905960d481af0a8e15240b280af0a8e15240b281a516d223a44808207023506962a48577105223ba0d1c54707ae23a20c4c189000905be009800900220eea0b2c53502ca23a45b483d7081a13ba0b2c43b06b9057627b83be829f102424a414b81b2262a099c191000904ae1fc840304ad03060998878814711fc0ac847d10b611fc09a88530146219c0a081630ca619540d08b868147219423e885b089a11fc336861b0c82028c095885f0796084c0d08b2d170e1de42788787015e20542ad894514ba26c443140a388fe028c42881790f51028e182866d08fa216c226847f0256217c1e5821308c205e40d08b870cb200140608c770402028c2ab85170a4d) (ReplayFast.packedGroup 6 0x22a411a87ef01ee20bc0f88547002e026a11ac0f709ce20ba09fc13f101104c63f780af121a03dc41784e90fde02bc1c582050262026a114c0ed02f624220ffc2871889077e0ff81df0469052e1148249005702fc063802b197104a6226855481df01c40774053837e0814335864d0c9e24ac307814b094e062c37f812904c62e94170805284c7056430d82c683e706240f940af84c6219c057847f04c906de06382570c2606da093c1270971099607b882f04b6243c1048ba0815f02bc0ac890e815f098c43380f7015e20ba131cc9b08fe098c2ab83fa84c711fc23e88f10236244c4814261802a20aa12fc1f1103508ae0cd80430a2507f60cd8171104d066611582b503320ef2041c64d010500160fe8004836306c400240fd81fa001212ec3f5000907fe0ff800484af21c40024107820e001212ac467000908261048004842f085c00240a7814e0012067c0cf0009015602a8004817702ec002409181220012129c7c5000909365c1800484931ef400242458f5a001211fc725000908e63228004807f00fc00240a5814a001211ac235000908b6153800484571adc00242239a16001210fcb0b0009083e53c8004841b235c00241f58a1e00120d7cb370009067661f800480bf017c0024195980a00120c8cc01000906363a38004830f27ec0024181931e00120b6c20d0009059e12a800482c71624002405d80ba00120a7c59d000904e62c280048233060400240db830e0012049c19d000901c6131800480cb0994002402d8676001200ac7eb002a01c403288a5043e21ec016890b0126203406d886301660c6464d89c9125a11f429a86f711da1c0c1eb8533089a1554256814e81b7019406d88a480cb00540ee886300ca21ec16e816280cb1fac0ee8863005a242c049880d00e2005415c862100ca24341aa84490c721c5423e878711da0f7422240658a9622bc09c402d8fd601c400a802d114a087c032402d82b204640ee88630fd600b416e887b0c4200541938285071601c4120866d02ce124c47f4167835e0654430845d056901c603887ea82c73074002407180e208e20aec323000901c600a8093101a01c4142815d028e058a038c071000a0644431890b012620342ff84cc82bb0054142815d02c7229418d8a9a82bb0654038890b0c3a0054049880d062e10846738cad0a0e21ec09c890d186a15d44da40d1940e0012038c0150ca201c448680d103ba218c08c815d0cf2058c673816d08b6059a0b6cb7b11fd058e00a81dd0452218a0aec071002a03440ee8863064e0a1432882fb0326083a068c90d002a024c4528ba7179a0342098c24102b1046600a8bcd000901c6620837c80cb21ec4d2837c805b00540ee8863064e057200ac02d10c612f400a402d81b604c200ac02d10f601940388615051a0a3c0b6801480e304c4016887b00ca01c443184310a6a06346698c1308a20ca2038c131005a21ec0e5807100090196056802d10f62244032828310c605644a6890a80cb04c4016887b0232243430d889105be07d43f58093101a05644858b2d0f0a1c04561886319ce2344032818d0c6a18cc25f402d826200b443180db85c207c40ae402d8126203401687eb0446243464d8131028211f447681630342036a111c89104fe024c406830d053a1bdc3c3870306be2d6451b8795019623b42268555086214641344221847e148208cc1410231087610e800482330b7c1b88c6702322c120fac093101a0c34188800510c627a4485418d85be118c1b7887882632294098818d10f623ac508418d812620340ee886305ba05743f58037040a242a0b8c18d000904c645288910262056448581dd10c6072c3e1815d05ba08b20aec9ab12d2339c1114131914a0774431813105ba21ec0ac88a51122072c3e1822a826322940ee88630126203444881cb0f861fac110833d031a242c323800d10f60a0c4b180c7017e339c0da815d02e207d410681eb0a6a04c41a3834f150e18b4486413186122a4c31b87150bee04c20aec4f302ba08e630e8566846b13e4354422b801a242a110c09302b20d0a049c105012622940ee886317d60882049c09310c60cc41104093871608ac11a890b0672024c09f8137131a0ec2049c7eb0126310448642358fd605a41158235071604fc002898d178908d6049865d04b205e2049c093114a07744318235067e0882049c22b0fd6001404983350282088423f8404844308ac11042358456072c3e18ce9004a2244116c00d10f5016e02d8004845705e411582e1097a218a115c1cb0f8622940ee886305ba031443d84ab121600140068cad112108a66568004844f218c0ee88a484430884671422397e60ada110c96917e5087606c83d083f307e40024215842a0012108ca3d0009063e0c780048407028c3e94201816e1cf204dc09b0009052e0a5800483fb16242ce8bca83e7256400241f1865e00120f7c335000900d601a800483c30a2405f81b7953200120cbcafb0fd5064e10080048253043c00280350d32074c3f5410f800a19445be864d021e1fac06c87e70a86192c0db410f8b3e0cdc34c8267129100d6493853a8007001408787d9066e000c3f586990b2a00d43354059877a0a3c30b40038006321c027c0070c6d000e00189c70a75000e08787d900061f5c16f81590fce07843f7864900b20db454381290326)))) (q (q (ReplayFast.packedGroup 6 0x5a08cc5b5002d045e2068016820f19f400b40ff8d26005a07ec68b002d03ee347801681f3152c00b40e98caa005a072c653002d038e315801681c318b400b40df8cae005a055c3170155035608c81de81831ab412340b582e20852059c541034502be16f80c0814f09b41c740a18d0e085a04ac0270de900160f68004803f14a400f408b8b061e6a03ac075039d01ae00a86f8805b00b4404400b8016326a02fc1c9002d002e005847f00d5002e0208ad10262009c005805f002e29a421c847f08fa23a405085cd10760254045848f07b502863dd8027002e33bc44680a712020fbc4138147016623fc0f2855d00e20284675839480bf002c02080af120217fc02f8638815f192c024400b993611f423f800b145607740ac80fb11dd029e32880488143005c0a380a106b2009c1f78225076e01f405387851659029e05986df0219028601380410722025e38e89f28117084c0ee806b011502566778a2b11d221dc446844d0c660a2c41d80df01a9022e0bc81a1101205246778a2b011620ec1bb408b91d221dc446844d0c661af2035c21300ba022a02fc05f00d6084c045c1a1012a0522035c47d00d623a422680e3011626c40ee408b822e01ce0d082130291017e23e805f00d7002c477844d16f6038a02fc21300ba11f402088e9089a038c0d08149022e159a02ec14f02c60522024c4990092129c0a44049809212ac404805d002e006c67784c104ce29a202ec12b0082056402e84bd0b6a2b4403b838b086214d447e8231012e1f9c0d887ce80bb05a421885490f9e10c44e385430fcd012609684a7029204ac0ac80e900820e2c0ee82411306029a013c313101212ac18988090716028402f8315060a038410f877700ba022c2158193004e01cc03580f906f20be408e83ff0711009e1c580a1062a0c4c21581930abe012407288ef101205e423d8151060a017c10f877700ba126c3e388c5052e063c46180fd1216041c480802709ba12cc26b8017096212d405a8435015e21f2013c31507160c4c40480a100be0c1410f87770856064c02e818f09360a5c07e81071202230c485824b02f2012439f87490e061c74013839310fa0d1c09040e58716028418a83131012017c10f8777089a33ca070c0c3017a1dda013c277008205ec0708027057a0e342a386ea81c30384013c0271391038613b80410716012416080e11a6500ce16d82830a4a00cc16940e38a960f5c11b40b586f60482058c95f0c6e1c5c49f8b4080ff05fc00b403984260f2c0f2855714aa29740d0816e803b010432382790769002e0208ad10016326c23e821a80170c540208297071605a464d847d001615ec11386370a8e14e400e8785004202d459680168043046c411401d808218dc29c853502d2326c23e838b052e002c2bd8227003a16840f285790afe15d418a871d0e0221541c382a1024a09cc072880909020e5412185eb0a9a12a40a4401d924201fa005c16909862dec18a8c9b08fa002c31f86410c8e005c058850b11120d1c1bd80e310e5002e5bd8c9b08fa01fc2e683150082198431b87850a8e1c74380827d10aa0e1c00e80b50eb6005c01080ff0b620fcc0054021862a19843c28701003a21541c3877f0e9e1ae438e87790f0e1e0c5bd80410ce219bc1ab800b0906008401c40b580e2061203fc11b0f65007602085fd18d9002e18a871d02860e441a3870110aa2dec02082970716007414d800b02ee1abc2258039002e01fc31f8a2b0c72089c23f850a80ff18043304039808219043b682f0803b0c5438e8143072a090c1c8870110aa1ae43ad873916f6010414b838b0bf6265c33082270ef21dfc3c187870e9e18e423f8185002e0d641d084b700fe01f433785b107da0072010c75b10aa01041f583f304fe19c41ab83590742050c1ca807f00fa007601c817d016a0074010403984ee09ec1d980390a120a64073427f81fe16c213ecc9b08fa03ec411421b808222c44cb821b118107160e2801684e3183c55a421583e201b410a41998c2a0662137c77f18b905ae0b58572840315bc226862f040109ae62087e684d3126c4044181830201b4540821483f307e4220803e84cf11fc4468213079606840a484f102c614341b385351279099610181d484c718e431b847d0a8623a212fc16d0bd1091e29c8541104d063e02a818f0429041e0498106846b01045e440c5818a2022012c7cf08fe00945348016804b1f3c416802510360b6c4d28816804b1f3c1c5803705ce0094404420984be082410287f1105a08d412384490f9d096e5088816848f20b43f88717127e275a11ac2350dd20d3c00b8247046a12ec3be8638848f1fc41028247105908d611a8205105908d63f88247046a186c124c61f002e208c3be84ba848f00dc3e74235846a208c123802b03e6209c4cb821b04c107ce1e5821303e5091e31b844d19a6209c4cb85390236098211ac47d0f9d08260ae8818830b07940c2420782f2221a0f7c247182e0f1c1a982aa835b07bc40440af849606b41a886d6802f1fbc057801702d2219a07bc52d037a0c1c294832d1436081a057c0f70fde02bc130882f02f20824481801702661062104c0170bf104c60bc880881ef096c48780f7121a005c43380410c6e31442a386a7120503de20b801781ee20bc2738209002d026e11182e7049a00aa00bc9030262) (q (ReplayFast.packedGroup 6 0x2c9431b412f96ca1f52058c013025e050c2a383170161050e0038996825f004c3c485470faa31f431b827d10e5047e07480e5029101e60a8814300f2082c097805f023d055e0d081530426062a0a9c0e5023209020a3c447113904be10a80d70315047e117818f01d203940a181bb011e062a073c119030a085a06ec0bb0c3a032e30f827b113902ee5b08012814f05643f640a3814618f2041ca2b102901163c4801380260114480885f0196020c2ff87e6813f03fc291821f08260962041c0e701ba027c05d80dd013e1f9c02289010106004c42f80cb0632003c08f86b104de029a05dc2df06ca040c05d81e30881047e47f801310be039c06e809f0fce0104218846300de098a06ec01310be020c4138c9511fe037404f40e7810621dc009885f008a240406583190fce2c5446a40dd82ea044c0f2821314ce290206dc2df01aa01b412540d58242050416f80e102aa11040dc89b705a209c41478221038a0372041c083114203540e4801310be010447f843108c61f9c13d826281ab027c413801310be325447f823703ca0504089800881a3183c072823310f100ce0a080328197004c42f813102d21f9a05dc06d05be0e9a022c045013f2284041c01310be002c3f34045808a04dc13580fa80cb15942b18710808b020c24c84a70dfd00a602f822080271f9c02288a100520b6c43b89a5008a228401482e100ca091c4138b6902ea046c474847d013e29a4009409f96d20e6c5348278801300242f64065808a228401482db10ee269402288a1013e00a416d88770c4218ec02288a100520b84413847d00ca23a2059c3ad03f617b204fc029008a2284170882705b61b9a014c045114207c402288a1005221dc5dd8969013e00bc06d873c80530114450802903e207f404f4029934a00a402288a102ea032c0a04029808a22840f8802880cb314408d4033822e17bc209820b04b1004e5b4854104f2045c00940298052011445080650066269443b4033824203840194065988200a2030c0bb02a6055c0c681c28053011445080b3005206541d888ff00ca01b40ed8b49104d00a602288a1027e11040ad812f02f2034441381fd010202d40508029083e0182068c0451142314408f80cb8c362bec47f40b387520eac0b38440813f25a415b82af018e0a1c39e409b82b630aa02ac15105a1011604d8171008a00b406282b504e61f9a022c09b02e2027c44680b312fa0a0c16e8963015a00ac3f381b5028e01540f48045123e0b5454380cb068e039c49a8a9280ab015431b8619196502ce04f888d0136072c06a88b90f7614d406780b310ed033e0b8828305ba083c4b1802b036a060c106816d189632ca059c647062e003414a81ef0a7a06cc3c2409f81aa026c0b880cf029608b404f861d0fce00dc31b846300e20024068409b81aa209c0598199111a05741c582850135066643b87bb18a20732059c7e704fe11fc0598827165623fa059c7e704fe11fc100802d018a0664413826908c20f1431c863d0c32187430f8535016622aa13fc13104031f9c06a803718fa23a4100827d8c36187413dc3d7046108063f38c7d11d2209c57d8c51040223fa13cc07f039614d4123824d83ca045c2f740d584f2240400d8205094e00ac143824d08b609f441380d504f509f649584a70716072c17380e10c2e13e413dc4990dfd09e6480801b00a623fc10287e704e60ad40fe8bd502b1014e07e80528213063c0c2810900be07942f68139011e2e1a02cc45907a61aec237404b89e2062412b80590095096607c811703b604ec12c41918aae0f2c0c842738c2a099c1438289016e027a133c00b04bf028c0ea4259822e03fc0c9424b824205041d7424381c204840f8803283c70a2c0dc84c7196d075e62081c08037075c195801a83af075c5274183830630ba0ebc9010a8614e4035861b0c72075c62087ec83af046c3f6847d11dd072600480a682cb002401885ed090a072408341058b52075a004c2130836002408281390291022e045881a801307940048a4f0a6a084c0ba81648013084c00485df0bba079403f8a40801301fc20d80090482018e30680e901ca090a004c2130836002409c829e8027063c0c28108801304e40044011888205e40f140098836002429a89da8013004c0088009077205bc031424382de0714071846c8483071407181b084630714071895483c705d40f18231088108de628811683b705ec0bc8078827b14bc07c81b10326076c09e8424845f01fc1174231823a063a117c0e1036108860708121034504ee07c860b01d203940b78470825304a409d83da843f148c2e740cd82b2229a045cc95114a022c23b896d1141022e2ba8c95114a022c0f688a08117022c45385470199022e4528077094e12645388bd307ee022c2a6866b0a46097a0e8c473027704ec0e8421b836208840d1421783b6085609c81ba820b04e45c24061820a0182080c1050201054e0a9880880b7016c40440c3818620220abc157101102f605e880883bf12a440441dd8cda09620e8c66d045d073e33685c6839319b426740178d12005a0d8c67f002d068e341801683271a0400b418f8d0a005a0c2c1d1002d05060a0801682ff153c00b417b86ea005a0bcc373002d05461c0801682870e0c00b412d898a005a095c551002d04961b5801682430dc400b411d8b7a) (ReplayFast.packedGroup 6 0xfe3ea81bd0a62071a013c2970f261f6c00a811700e2072c15c800d05c61f5c1228027007e15d42f58ca1087a1f8c0a4812d07b5009e01380410ef21e143818701125a02540b9817d02ee07ac06980b8807f009c333403b8c4218e423c8317188e28d4165834b0db21cdc01d874909b212e4093814506a625d201dc317188e25040a6871d0dbe2ce40a28395049e01f4086810b013a03d200bc3170156267c3c287830e3a1b7c3a28b39028a0d1c11283b7062e053407c808500fa136408684af015a005c20a813a8067005421887d30aba033c517402580261e244cb8007800e1f5200cc0110012004c3ec8025002a0064554853904aa269443540198fb211fc00c40258026002426d87d88033326c42940118022206c00480250016205423f801900a600c6007863c804b1f3c008c0310032004402987eb0032004c0a3801d81c2000a00cc0090032007440d882d001609cc40a8209004a0ac401b80c4806300245dc8012803b004c00c8bb9001100663e78013009e04bc0094011802611dc3e9400982b20022007c0130a8601aa004c05102820044004812105be0354125826d0f3e06140c780d104410026018801d00260144008800910fa18840a0806d012201e412e801910ca1fb400786f70eaa00fa018c01d00a200440a081db013607c4028801100120074018814103b6026c182834710ca00cc43e88ef0f2a029a018c14103b601d404d401d80260144008800910fa0b843f6803b00622194310814100da007400786f70eaa006401fc63b08fa23bc11881c507aa0f5c082818e8033150c00c80148077002402880110fda0b844328141068e04940ed8893007e0c343ca803a807f01441cd839d03b6002400887ed0026050402d803f0032082c616809911de079c0a980a904322f5a01fc05103b6002400887ed0026050400a8543185a00ee4778033838a019a004c01100a2036c0088009002a07240284009801200440288141002602440a1401d81be050408181f9007e0bec0aa860901ba0072018c14100da01e2004c00900a2076c0ad81410852002402881db02b604840088141002600542a1857b006600ec04d830501c6123401884330cce1e0435f85d50b52018c0d8403b85c2050a019c015023e004a004c03300a2076c0a080110012026c182810700be07140bd8121068e004c0f8803b023e0054105807b01ae085414f8795170d00ee0288121002605440bd81db0282082c06b82150e4d00ce02881db0282004400481ad01350026028801100260e5c09081c5164a041c0ed815b132e002400a401d8282037c08181f905f60be41498100803314d429c8032802301440a0801100320984089801d0076063c08e8119088201fc11080e903422e9201dc0510282076c0ad8428803b00640348260803301440a080130586090c04140118032013402a8051028200ec11080e501d20504047803100220072047c41103ca2f2a02ac01300a20064026803b0282090c0e2874d0a8e18ec02f81c508fa23b40d080e7053d00ee009805102820154047818f0146110403f81130075028e628812a811f05040c2805f031a01fc22081fb16ca21ec08e81bb042a023c5cc407f875e0eb40f882e480ab004c028814102f6076c02a887b00ce01ee105805f020e035c10a8b9880ab076c0ad817b031a050403386210a8e071431d847d11da07940b2404d8032004c2a38051028201341218c95014501360098547132e24f402a401980321f5400980510282090c3e9812114561fac03d818f04420464074804c80f701440a0805f0342039c3934079827e06b41d640198032029a039c0f901ca05fc0c9401980a2004c00c81f10f9e18840a089970fd608dc0898009088205e40c780b300be04e404787268013044c0a083ad0012076a00cc0190f9d01a602881410342017c0738ba48033004c09880510eba006423b814110c608dc084403b831e06841098c5102fe2f2a00ec0e503422f2a00cc5470c4205041c58347024a05ec0ed818d00f601cc18c8277045203b437b86fd0c8e0074381870b0d6624bc17782ed007626fc3d0835b01e2048c0b080690356094437981d903ee006405d407390c608dc004c20b001101460ac80cb00a2004c03c826700e6005403f80ee80e7265c30e852b019e015613d8b24805b055c016820e80a3032c03c8013027a1f5407080730fa605c416e828312c6015401581b5139a20046598c7f00a20842039ca2b0862005429c801f00e504f606586210fda1e4c0098079039604f43e98789001a1f5c490814a827b032c3f6879300f2072c0098789002a003403f87d7086214e406f8117027903be039813901dd055e01680c50445054608f8014828f1e243ea4143846a265a08fcb25132d0156070805481a706a406940dd80be068a065c07900261f6406588a5131a01fc0ab80dd028d032e2a186371362032a06ec07f0a6a14e412640558372015205dc57909d902c608b823880f301e400980bb00fe02c413040bb80f21f3c00980b104c2055c63e8822816309244cb407980f2004c053854702b218dc63e861d04f623ba03cc0dd0262004c058807900fe05743f54079802604c406e80b1028603840a881670176187408b807901ba064c0d0811e82cf004c0aec5470c6e31f413e88ec82a3004c027c547009d050e2a382d702ae))) (q (q (ReplayFast.packedGroup 6 0x12006c04300a6020404180868013001c02a8007001200640078001001a2382007c01f00c2113403e86330932129c008800f02de185c022802f00ad0066004801900022a141304009803e001c01981bf094e00b424c8008803326c40004007804e001c00e80190412012406380bf00f61cca00cc2e100310076000802505d2001c001801d0396008c29a8021192a00040d387eb182a23b2010c00117c6218a00ec0070426068400e800300420982012c0070006084c00f844d00fa068401280b7017e021c0098027007a2e92012c025004f3144000402584c20074010c83b000100765c38815006a00fa00cc17100ca004c302860b0c26011c1594007800e000448b81a70c71001e00380150fd9001e0038001089a02dc03e80bf010e004c00c801580021874568401382e2017a003c007002a004c00085ff003331443e740158002013400a4007800e04c200ac9b100290026302800e800f001c0048001004e187403480c10c6d0026000861d001218e2009ca4d0001003e3058613004a32aa004c47f122e00dc03e4007803601d401d806b009e1814305861304d232aa002c13700dd0006028800f000a0074003800b00aa01842948043093229c4000804b00890016002800700820024009806300422cba004c05100121f3c02080630042065a002c0070016001445380130116016418c80ea8027003c028805b037a14ac03f8075003203a401c4005800e01040078051024200240b48013028201cc0318031000a2bec5d24059840e022a02ac0fb00dd014e021806d00f2081404083b908be061a028c05300b2003c02a821300a10166003804100b218e2028c07700d201d407c805b108e0eec028802d078a03940bf816b0031016648b844d01e601f2007c01f00c601540078067006200d4011816f0426245c534402b818e00aa01cc3c5031600c401c402b817e00aa000c0590001021e48a8000810b0644000404b8096000202ec05d0001020e0db800081030784000407f81ee000203ecb0f000101ee0f9800080f308ac00040778126000203ac1330001010e021800080e3066c000406f843a0002036c257000101ae0ce8000800b001400040698312000201ec03d0001019e129800080cb09d4000406386ce0002030c0d90001017e08a800080b70c1c00040558a4e0002029c5a7000101460528000809f07d4000404d835e0002011c023000101264368000808b10b4000403f997e000201dc9a3000100e62898000806b058c00040338aae0002018c14f000100b6286800080531454000402789e60002012c4f1000100860f68000803f0f2c000401b8ab60002009c14101d200a2004c0af0001001e00f801b001200040e08007047e004c597401f803600240008007047e2cbc00081f103c20c1c2968a1b05c22b7c3ba401b80121f4a007c001060e0d9c29381a5001d0026004825e802700040cd80f9060e14b450d8253033a07d40c580e9089e115c0ff83b88013067c00040038072000601680210036002400081d700360024009802508fe245c50c8431004e1f3a000c01b0012075c01080090c36004c000801f021e00d403b89988003006c004861b0006004c00f87d50fda1e4c50982770c820c6421887e305e2000429a8539089a1e1c3eb815f0f6a04a408183470c262c9a010c0310012186c00989210012186c0098b6100360084004826118821f3c3e9808112a632e2001c0030063002400f81c0805b002400d8c410fb5007e00f800880070024001801f9882006a006c9171675000e019800d0a52000c00681ad0036002401687cf05be01840ee801f006100363ea801b14261f8c00d800d001100de06180bd0ee900c60ef82690e4d006e00d802d8026151c016401b8036008600981d30011006e00d801304c21f3c016853918fa008200dc01b001200c430d826100e205640e081e50aba011401b803f006600ec0a5813115ae0c5c04b8448807700ec0e0403f807e0022019c03300250116130855d001200c40e080450016033c1018a68808b09840188009006e070401fc897113900ee005813503a900de009811b006714e4016402b80561dc2018c1c904c100b65278008803709840ac8009003603340e4882c804f14e4037402594d20022008c48703a211b2007c71100ca044411e81ce801b09a40944009802600240138bb9004e00340088009004a003c554402588fe03fc121802504b5009e009802716c2001e3108006804f00341c58011059207c43e78081135632e2008c027040600c400680270406270c00840278082009c5688008804f009c21887d2804f003400985390022003a012c17100da0b840f88091076204940ed80a10112023405a85690301006607c837702fe128a00bc4850435004608b8113013d00360088013001a005c00a81bf01fa2dec0584017803200340088009002601142a18017010e2aa43ea401792560124132400d8022002400c800d0016005c432847f004a00544d2887d14ea0952012c00d001211fc5518012802f0064004800d04e6002c008803708fe00b40ea400d8fda006400880090026009401980150a72045c29a807103961f6c3c9800d0fa60104013803f0a72045c29a80170aea15e42bf85010bd6025421986b10efe00ea006c7930396033c0a587d5001a1f5a013c0150a72045c29a8041004e) (ReplayFast.packedGroup 2 0x322004c009001f00044d8800e80230014038801f042601ec01e802b181e00e2007c005114a000c0008005001e206c2a08aa90fb1003e002804d1149002e000800b197600043118c4f04c1002e0058002801b0814006400b800200140e0847f0c4618e2004c47f00160752003c001080e005a002c0070012)) (q (ReplayFast.packedGroup 1 0x34038800f00160214009801704761814305800700b9000e00089b1000a00240018226802f007c00d8028801300044d88005000218741138009009a) (ReplayFast.packedGroup 0 0x10022000a000c001002a187406480050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458079 : (runProg 6 (evenMask 217) (s2458079,get4 s2458079 0) p2458079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h76 h100 h106 h108 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458079 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3969,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u101 Z1896 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z341 7),Z4050,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1251 57),Z2276,Z3259⟩,⟨⟨(R Z647 u69 69),Z4156,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1498,Z2554,Z3570⟩,⟨Z891,Z1597,Z2780,Z3877⟩⟩,⟨⟨⟨Z61,Z3989,Z61,Z61⟩,(R u7 Z1132 7),Z1958,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u65 Z415 65),Z4073,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1314 u28 28) u58 58),(R u110 (R u106 Z2368 106) 110),(R Z3315 u124 124)⟩,⟨(R u7 Z710 7),Z1530,Z2621,Z3632⟩,⟨Z911,Z1642,Z2800,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4009 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1177,Z2053,(R u57 Z3106 57)⟩,⟨⟨Z483,Z4095,Z483,Z483⟩,(R Z1365 u28 28),Z2415,Z3384⟩,⟨Z761,Z1546,(R u60 Z2656 60),Z3759⟩,⟨Z958,Z1712,Z2847,Z3930⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4029,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1220,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z550,Z4129,Z550,Z550⟩,Z1431,(R u110 Z2464 110),Z3488⟩,⟨(R u1 Z823 1),Z1568,(R u37 Z2716 37),Z3825⟩,⟨Z1004,(R u100 Z1867 100),Z2896,(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1073 u69 69),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z362 71),Z4057,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1271 121),(R u110 (R u101 Z2310 101) 110),Z3263⟩,⟨⟨(R Z675 u46 46),Z4161,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1503,(R Z2566 u58 58),Z3579⟩,⟨Z897,Z1604,Z2786,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z427 65),Z4078,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1326,(R u110 (R u106 Z2373 106) 110),Z3321⟩,⟨(R u7 Z725 7),Z1534,Z2641,Z3663⟩,⟨Z917,Z1654,Z2806,Z3910⟩⟩,⟨⟨⟨Z158,(R Z4013 u22 22),Z158,Z158⟩,Z1199,Z2057,(R u57 Z3118 57)⟩,⟨⟨(R Z487 u76 76),Z4102,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1375,Z2427,Z3412⟩,⟨Z771,Z1554,(R u60 Z2665 60),Z3764⟩,⟨Z969,(R u100 Z1751 100),Z2857,Z3936⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4034,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1224,Z2196,(R u110 Z3198 110)⟩,⟨⟨(R Z569 u28 28),Z4141,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1446 u76 76) u124 124),Z2488,Z3509⟩,⟨(R u65 Z847 65),Z1582,(R u101 Z2736 101),Z3830⟩,⟨Z1017,(R u37 Z1873 37),Z2907,(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1115,(R u110 (R u101 Z1933 101) 110),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z367 71),Z4061,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1279 121),(R u101 Z2317 101),Z3298⟩,⟨(R u110 Z685 110),Z1510,(R Z2591 u122 122),Z3610⟩,⟨Z903,(R (R Z1629 u28 28) u64 64),Z2792,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3999 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z446,Z4087,Z446,Z446⟩,(R Z1337 u122 122),Z2383,Z3333⟩,⟨(R u71 Z740 71),Z1538,Z2645,Z3691⟩,⟨Z932,Z1658,Z2829,Z3920⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4018,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1206 u22 22),(R u121 (R u106 Z2100 106) 121),(R u121 Z3138 121)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,Z1389,Z2435,Z3434⟩,⟨Z777,Z1558,(R u100 Z2679 100),Z3780⟩,⟨Z989,(R u106 Z1756 106),Z2872,(R (R Z3941 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4040,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1228,(R Z2219 u108 108),(R Z3233 u64 64)⟩,⟨⟨Z605,Z4146,Z605,Z605⟩,Z1472,(R u121 Z2519 121),Z3521⟩,⟨Z859,Z1586,(R u101 Z2745 101),Z3854⟩,⟨Z1021,(R u37 Z1880 37),Z2911,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1125,(R u101 Z1938 101),Z2999⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,Z1296,(R u110 (R u106 Z2361 106) 110),Z3305⟩,⟨(R u110 Z694 110),Z1519,Z2601,Z3616⟩,⟨Z907,Z1636,Z2796,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4003 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),(R Z2033 u36 36),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z462 u42 42),Z4091,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1341,Z2408,Z3339⟩,⟨(R u71 Z748 71),Z1542,(R u60 Z2649 60),Z3753⟩,⟨Z948,(R u101 (R u65 Z1692 65) 101),Z2837,Z3926⟩⟩,⟨⟨⟨Z285,Z4024,Z285,Z285⟩,Z1213,(R u110 (R u106 Z2148 106) 110),(R u121 Z3149 121)⟩,⟨⟨Z538,Z4123,Z538,Z538⟩,Z1393,(R (R Z2459 u46 46) u64 64),Z3449⟩,⟨Z800,Z1563,Z2686,Z3820⟩,⟨(R Z996 u28 28),Z1817,(R Z2884 u64 64),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4045,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1242 57),(R u60 Z2229 60),Z3244⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,Z1494,(R u121 Z2532 121),Z3564⟩,⟨Z878,Z1591,Z2758,Z3873⟩,⟨Z1051,(R u101 Z1890 101),(R u57 Z2923 57),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1064,(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z342 7),Z4052,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1265 121),(R u37 Z2287 37),Z3260⟩,⟨⟨(R Z651 u69 69),Z4157,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,(R Z2562 u58 58),Z3572⟩,⟨Z892,Z1598,Z2781,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z418 65),Z4074,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1315,(R u110 Z2369 110),(R Z3316 u124 124)⟩,⟨(R u7 Z716 7),Z1531,Z2624,Z3633⟩,⟨Z913,Z1643,Z2801,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,(R u100 Z2054 100),(R u57 Z3110 57)⟩,⟨⟨(R u106 Z484 106),Z4096,(R u106 Z484 106),(R u106 Z484 106)⟩,(R Z1366 u28 28),Z2418,Z3385⟩,⟨Z764,Z1550,(R u60 Z2658 60),Z3761⟩,⟨Z961,(R (R Z1734 u36 36) u42 42),Z2850,Z3931⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4030,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1221,Z2170,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z553,Z4130,Z553,Z553⟩,(R (R Z1443 u76 76) u124 124),(R u110 Z2465 110),Z3501⟩,⟨(R u65 Z840 65),Z1579,(R u101 Z2729 101),Z3826⟩,⟨Z1011,(R (R u100 Z1868 100) u108 108),Z2899,(R Z3952 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),(R u37 Z1906 37),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z364 71),Z4058,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1274 121),(R u110 (R u101 Z2311 101) 110),Z3292⟩,⟨⟨(R Z676 u46 46),Z4163,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1504,(R Z2567 u58 58),Z3589⟩,⟨Z899,Z1606,Z2788,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3995,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z3037 121)⟩,⟨⟨Z436,Z4082,Z436,Z436⟩,Z1328,(R u110 (R u106 Z2374 106) 110),Z3322⟩,⟨(R u71 Z733 71),Z1535,Z2642,Z3665⟩,⟨Z919,Z1655,Z2808,Z3914⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4015 u22 22),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1200,(R Z2086 u42 42),(R u121 Z3132 121)⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,Z1381,Z2430,Z3424⟩,⟨Z772,Z1555,Z2674,Z3775⟩,⟨Z970,(R u106 (R u100 Z1752 100) 106),Z2858,Z3938⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4035,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,Z2215,(R Z3206 u122 122)⟩,⟨⟨(R Z571 u28 28),Z4142,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1447,(R u57 Z2490 57),Z3512⟩,⟨(R u65 Z849 65),Z1583,(R u101 Z2738 101),Z3831⟩,⟨Z1018,(R u37 Z1875 37),Z2908,(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3980 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1121,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z368 71),Z4063,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1280 121),(R u110 (R u106 Z2356 106) 110),Z3299⟩,⟨(R u110 Z687 110),Z1512,(R Z2592 u122 122),Z3613⟩,⟨Z904,(R (R Z1631 u28 28) u64 64),Z2793,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4000 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),Z2011,(R u121 Z3041 121)⟩,⟨⟨Z452,Z4088,Z452,Z452⟩,(R Z1338 u122 122),Z2388,Z3335⟩,⟨(R u71 Z742 71),Z1539,Z2646,Z3706⟩,⟨Z940,(R u37 (R u1 Z1666 1) 37),Z2833,Z3923⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4019,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1209,(R u121 Z2102 121),(R u121 Z3142 121)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1390,Z2440,Z3437⟩,⟨Z787,Z1559,Z2680,Z3783⟩,⟨(R Z992 u28 28),(R u106 Z1758 106),Z2878,(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4042,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1231,(R Z2220 u108 108),(R Z3234 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4147,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1475,(R u121 Z2523 121),Z3524⟩,⟨Z864,Z1588,Z2748,Z3861⟩,⟨Z1022,(R u37 Z1885 37),(R u57 Z2919 57),(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1126,(R u110 (R u101 Z1939 101) 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u1 Z389 1),Z4069,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1310 u28 28) u58 58),(R u110 (R u106 Z2362 106) 110),Z3306⟩,⟨(R u110 Z697 110),Z1527,Z2615,Z3618⟩,⟨Z908,Z1637,Z2797,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4004 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),(R Z2034 u36 36),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R Z1362 u28 28),Z2409,Z3352⟩,⟨(R u71 Z749 71),Z1543,Z2651,Z3754⟩,⟨Z950,(R u101 (R u65 Z1698 65) 101),Z2839,Z3927⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,Z1215,(R u110 (R u106 Z2150 106) 110),(R u121 Z3150 121)⟩,⟨⟨(R Z540 u76 76),Z4124,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1421,(R Z2460 u64 64),Z3452⟩,⟨Z804,Z1564,(R u100 Z2689 100),Z3821⟩,⟨Z998,(R u100 Z1845 100),(R Z2885 u64 64),(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z334,Z4046,Z334,Z334⟩,(R u57 Z1244 57),Z2230,Z3251⟩,⟨⟨Z631,Z4152,Z631,Z631⟩,Z1495,Z2537,Z3566⟩,⟨Z879,Z1592,Z2764,Z3874⟩,⟨Z1053,(R u101 Z1891 101),(R u57 Z2925 57),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,(R u101 Z1899 101),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z344 7),Z4054,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1268 121),(R u110 (R u101 Z2304 101) 110),Z3261⟩,⟨⟨Z652,Z4158,Z652,Z652⟩,Z1500,(R Z2563 u58 58),Z3574⟩,⟨Z894,Z1600,Z2783,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z421 65),Z4075,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1317,(R u110 Z2370 110),Z3317⟩,⟨(R u7 Z722 7),Z1532,Z2632,Z3635⟩,⟨Z914,Z1648,Z2804,Z3907⟩⟩,⟨⟨⟨Z141,(R Z4011 u22 22),Z141,Z141⟩,Z1187,(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨⟨(R u106 Z485 106),Z4099,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1372,Z2420,Z3386⟩,⟨Z768,Z1552,Z2660,Z3762⟩,⟨Z964,(R u106 (R u100 Z1749 100) 106),Z2855,Z3932⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4032,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1222,Z2177,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z559,Z4131,Z559,Z559⟩,(R (R Z1444 u76 76) u124 124),Z2470,Z3506⟩,⟨(R u65 Z843 65),Z1580,(R u101 Z2732 101),Z3827⟩,⟨Z1014,(R (R u100 Z1869 100) u108 108),Z2905,(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1104,(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z365 71),Z4059,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1276 121),(R u101 Z2313 101),Z3293⟩,⟨⟨(R Z678 u46 46),Z4164,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1506,(R Z2588 u122 122),Z3593⟩,⟨Z901,Z1608,Z2790,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3997,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z3038 121)⟩,⟨⟨Z440,Z4083,Z440,Z440⟩,Z1331,(R u110 Z2379 110),Z3325⟩,⟨(R u71 Z736 71),Z1536,Z2643,Z3670⟩,⟨Z922,Z1656,Z2811,Z3918⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4016 u22 22),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1202,(R u121 (R u106 Z2093 106) 121),(R u121 Z3136 121)⟩,⟨⟨Z499,Z4117,Z499,Z499⟩,Z1384,Z2432,Z3427⟩,⟨Z774,Z1556,(R u100 Z2676 100),Z3776⟩,⟨Z977,(R u106 (R u100 Z1753 100) 106),Z2859,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1226,(R Z2217 u108 108),Z3211⟩,⟨⟨(R Z572 u28 28),Z4143,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1469,(R u57 Z2493 57),Z3515⟩,⟨(R u65 Z851 65),Z1584,(R u101 Z2740 101),Z3833⟩,⟨Z1019,(R u37 Z1876 37),Z2909,(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3981,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1123,(R u110 (R u101 Z1936 101) 110),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z369 71),Z4064,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1282,(R u110 Z2358 110),Z3300⟩,⟨(R u110 Z688 110),Z1513,(R Z2593 u122 122),Z3614⟩,⟨Z905,(R (R Z1632 u28 28) u64 64),Z2794,(R Z3896 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4001 u22 22),Z87,Z87⟩,(R u71 Z1167 71),Z2025,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z454,Z4089,Z454,Z454⟩,(R Z1339 u122 122),Z2389,Z3336⟩,⟨(R u71 Z745 71),Z1540,Z2647,Z3722⟩,⟨Z945,(R u37 (R u1 Z1677 1) 37),Z2834,Z3924⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,Z1210,(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,Z1391,(R (R Z2456 u46 46) u64 64),Z3439⟩,⟨Z794,Z1560,(R u100 Z2683 100),Z3784⟩,⟨Z993,Z1765,(R Z2880 u64 64),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4043,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1235,(R Z2221 u108 108),(R Z3235 u64 64)⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1489,(R u121 Z2525 121),Z3545⟩,⟨Z866,Z1589,Z2753,Z3866⟩,⟨Z1023,(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1127,(R u110 (R u101 Z1940 101) 110),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1311 u28 28) u58 58),(R u110 (R u106 Z2366 106) 110),Z3310⟩,⟨Z699,Z1528,Z2616,Z3619⟩,⟨Z909,Z1638,Z2798,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4006 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),(R u100 Z2049 100),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u106 Z473 106),Z4093,(R u106 Z473 106),(R u106 Z473 106)⟩,(R Z1363 u28 28),Z2411,Z3380⟩,⟨(R u71 Z751 71),Z1544,(R u60 Z2652 60),Z3756⟩,⟨Z952,(R u101 (R u65 Z1703 65) 101),Z2841,Z3928⟩⟩,⟨⟨⟨Z290,Z4027,Z290,Z290⟩,Z1217,(R u106 Z2152 106),Z3158⟩,⟨⟨(R Z541 u76 76),Z4125,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1422,(R (R Z2461 u46 46) u64 64),Z3456⟩,⟨(R Z806 u76 76),Z1565,(R u100 Z2692 100),Z3823⟩,⟨Z999,(R (R u100 Z1865 100) u108 108),Z2886,(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4048,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1245 57),(R u60 Z2233 60),Z3257⟩,⟨⟨Z635,Z4153,Z635,Z635⟩,Z1496,Z2541,Z3568⟩,⟨Z884,Z1594,Z2767,Z3875⟩,⟨Z1054,(R u101 Z1892 101),(R u57 Z2927 57),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z361 71),Z4055,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1270 121),(R u110 (R u101 Z2307 101) 110),Z3262⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,Z1501,(R Z2565 u58 58),Z3575⟩,⟨Z895,Z1603,Z2784,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z424 65),Z4077,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1325,(R u110 (R u106 Z2372 106) 110),Z3319⟩,⟨(R u7 Z723 7),Z1533,Z2633,Z3641⟩,⟨Z915,Z1653,Z2805,Z3908⟩⟩,⟨⟨⟨Z155,(R Z4012 u22 22),Z155,Z155⟩,Z1191,(R u100 Z2056 100),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z486 106),Z4100,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1373,Z2424,Z3388⟩,⟨Z770,Z1553,(R u60 Z2662 60),Z3763⟩,⟨Z966,(R u100 Z1750 100),Z2856,Z3935⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4033,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1223,Z2185,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4140,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1445 u76 76) u124 124),(R Z2486 u108 108),Z3508⟩,⟨(R u65 Z845 65),Z1581,(R u101 Z2734 101),Z3829⟩,⟨Z1016,(R (R u100 Z1870 100) u108 108),Z2906,(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1109,(R u37 Z1915 37),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z366 71),Z4060,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1277 121),(R u101 Z2316 101),Z3294⟩,⟨⟨(R u110 Z682 110),Z4167,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1507,(R Z2589 u122 122),Z3596⟩,⟨Z902,(R (R Z1628 u28 28) u64 64),Z2791,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121)⟩,⟨⟨Z443,Z4084,Z443,Z443⟩,(R Z1336 u122 122),Z2382,Z3327⟩,⟨(R u71 Z739 71),Z1537,Z2644,Z3689⟩,⟨Z926,Z1657,Z2815,Z3919⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4017,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1205 u22 22),(R u121 (R u106 Z2096 106) 121),(R u121 Z3137 121)⟩,⟨⟨Z503,Z4118,Z503,Z503⟩,Z1388,Z2434,Z3433⟩,⟨Z775,Z1557,Z2677,Z3778⟩,⟨Z983,(R u106 Z1755 106),Z2866,(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4039,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1227,(R Z2218 u108 108),(R Z3232 u64 64)⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,Z1470,(R u121 Z2516 121),Z3519⟩,⟨(R u65 Z856 65),Z1585,(R u101 Z2742 101),Z3837⟩,⟨Z1020,(R u37 Z1879 37),Z2910,(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3982,Z35,Z35⟩,Z1124,(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4066,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1288,(R u110 Z2359 110),Z3304⟩,⟨(R u110 Z693 110),Z1516,Z2594,Z3615⟩,⟨Z906,Z1633,Z2795,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4002 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),Z2031,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z457,Z4090,Z457,Z457⟩,(R Z1340 u122 122),Z2404,Z3337⟩,⟨(R u71 Z746 71),Z1541,Z2648,Z3752⟩,⟨Z947,(R u37 (R u1 Z1678 1) 37),Z2836,Z3925⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4023,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1212,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨Z535,Z4122,Z535,Z535⟩,Z1392,(R (R Z2458 u46 46) u64 64),Z3445⟩,⟨Z798,Z1562,(R u100 Z2685 100),Z3787⟩,⟨(R Z994 u28 28),(R u100 Z1799 100),(R Z2881 u64 64),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4044,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1239 57),Z2222,(R Z3236 u64 64)⟩,⟨⟨Z626,Z4149,Z626,Z626⟩,Z1490,(R u121 Z2529 121),Z3563⟩,⟨Z873,Z1590,Z2755,Z3868⟩,⟨(R (R Z1046 u5 5) u22 22),(R u101 Z1889 101),(R u57 Z2922 57),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R u101 Z1941 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z398 1),Z4072,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1312 u28 28) u58 58),(R u110 (R u106 Z2367 106) 110),(R Z3311 u124 124)⟩,⟨(R u7 Z707 7),Z1529,Z2618,Z3620⟩,⟨Z910,Z1639,Z2799,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4007 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),(R u100 Z2050 100),Z3105⟩,⟨⟨(R u106 Z476 106),Z4094,(R u106 Z476 106),(R u106 Z476 106)⟩,(R Z1364 u28 28),Z2414,Z3382⟩,⟨Z758,Z1545,Z2654,Z3758⟩,⟨Z954,(R u101 (R u65 Z1704 65) 101),Z2843,Z3929⟩⟩,⟨⟨⟨Z293,Z4028,Z293,Z293⟩,Z1219,(R u110 (R u106 Z2161 106) 110),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z544 u76 76),Z4128,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1425,(R u110 Z2463 110),Z3458⟩,⟨(R u1 Z814 1),Z1566,Z2700,Z3824⟩,⟨Z1001,(R (R u100 Z1866 100) u108 108),Z2889,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4049,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),(R u60 Z2242 60),Z3258⟩,⟨⟨Z644,Z4154,Z644,Z644⟩,Z1497,Z2545,Z3569⟩,⟨(R Z887 u22 22),Z1595,Z2770,Z3876⟩,⟨Z1056,(R u101 Z1895 101),(R u57 Z2928 57),Z3967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458079 ok2458079)
