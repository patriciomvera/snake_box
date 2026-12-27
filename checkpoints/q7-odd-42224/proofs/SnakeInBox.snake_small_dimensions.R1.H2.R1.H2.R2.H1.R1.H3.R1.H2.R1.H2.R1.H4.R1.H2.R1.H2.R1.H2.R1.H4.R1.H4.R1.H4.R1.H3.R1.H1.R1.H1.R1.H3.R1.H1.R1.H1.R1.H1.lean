import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224686305) (lf 286739) (lf 286739)) (lf 123708011454617) (lf 139101174472885) (lf 1053968771944571042)) (node (node (lf 5436088337) (lf 3227941) (lf 5436088337) (lf 5436088337)) (lf 11879637157) (lf 141300197744829) (lf 9224444023324234498218)) (node (node (lf 30238650343447) (lf 3277151) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 7584096337) (lf 1974385)) (node (node (lf 10478164982626875818004) (lf 117660629778496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11363446580124630417428) (lf 6376087579) (lf 2056315))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 12013838499) (lf 35738356244511) (lf 1062977070778040484)) (node (node (lf 1812111379) (lf 3244337) (lf 1812111379) (lf 1812111379)) (lf 32438747504683) (lf 55531042086981) (lf 59930162339885)) (node (node (lf 819742003801809042) (lf 3539303) (lf 819742003801809042) (lf 819742003801809042)) (lf 62125695688749) (lf 5839151123) (lf 132507192107185)) (node (lf 6375612447) (lf 93696104730989123407855638) (lf 68725718556701) (lf 17114816699))) (node (node (node (lf 10268844169) (lf 3211535) (lf 10268844169) (lf 10268844169)) (lf 10773348923200854310916) (lf 106115691405487) (lf 127008828350631)) (node (node (lf 46732801122323) (lf 3277119) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064430763) (lf 581701) (lf 139104127590573)) (node (node (lf 84122707067016) (lf 3424627) (lf 84122707067016) (lf 84122707067016)) (lf 16174686381) (lf 117112082825364) (lf 974899)) (node (lf 14966579351) (lf 31339772813337) (lf 123710025162911) (lf 140754468946156))) (node (node (node (lf 95118293049477) (lf 3195163) (lf 95118293049477) (lf 95118293049477)) (lf 125906229436549) (lf 9371810785588751548590) (lf 16175145189)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (lf 130304812884133) (lf 5167947789) (lf 13503521126143666995246)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 3691405331) (lf 1108007568553853078) (lf 1859763)) (node (lf 53330676293657) (lf 9224227824150620029082) (lf 1153045214564843680) (lf 141304358756543)))) (node (node (node (node (lf 1335443) (lf 1157564759124345056) (lf 1335443) (lf 1335443)) (lf 8265006124671624773776) (lf 103915996946589) (lf 59930162274341)) (node (node (lf 10805715085) (lf 3260711) (lf 10805715085) (lf 10805715085)) (lf 15637815463) (lf 869299194305052832) (lf 62129722712109)) (node (node (lf 47832447049751) (lf 3490145) (lf 47832447049751) (lf 47832447049751)) (lf 11879702695) (lf 132506252353741) (lf 62129856913457)) (node (node (lf 88521223397517) (lf 1753174) (lf 88521223397517) (lf 88521223397517)) (lf 103915996995733) (lf 16846119067) (lf 8389615675))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 69823350956087) (lf 1062977070777794724)) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (lf 10994736874783114616866) (lf 117111747289221) (lf 139104396091627)) (node (node (lf 1253401) (lf 3244399) (lf 1253401) (lf 1253401)) (lf 62125695672337) (lf 14295916691) (lf 141303419347121)) (node (lf 4228112407) (lf 105015642841255) (lf 69825498701915) (lf 2072701))) (node (node (node (lf 24740957921293) (lf 3326223) (lf 24740957921293) (lf 24740957921293)) (lf 99517413499043) (lf 106115691372703) (lf 8781695141208057757862)) (node (node (lf 29138736029701) (lf 3440961) (lf 29138736029701) (lf 29138736029701)) (lf 26941055131685) (lf 12101532530699875680264) (lf 9298240007368016167084)) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (lf 12953460881) (lf 6376054855) (lf 811091)) (node (lf 35736342749213) (lf 11584834533905444192282) (lf 140202699612319) (lf 140754468831420))) (node (node (node (lf 918828892453707908) (lf 3326235) (lf 918828892453707908) (lf 918828892453707908)) (lf 56628540203047) (lf 9371806279240076607646) (lf 7315742763)) (node (node (lf 99516071190661) (lf 3227987) (lf 99516071190661) (lf 99516071190661)) (lf 8707709976289488486564) (lf 100344827939109294114897932) (lf 140203907735787)) (node (node (lf 981871590655615122) (lf 1245208) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148170915) (lf 5839167513) (lf 8523800679)) (node (lf 123705863954589) (lf 106115557187765) (lf 6913040483) (lf 9445881521099734106334)))) (node (node (node (node (lf 2483101701) (lf 3162371) (lf 2483101701) (lf 2483101701)) (lf 2617548835) (lf 7084401006900703232156) (lf 13134568224772871192612)) (node (node (lf 11879456905) (lf 3244331) (lf 11879456905) (lf 11879456905)) (lf 15637815433) (lf 1153027620231053472) (lf 68727060930661)) (node (node (lf 100615582834835) (lf 3391845) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 131956429430988) (lf 13577312605488510992432)) (node (node (lf 720662262378037388) (lf 1966192) (lf 720662262378037388) (lf 720662262378037388)) (lf 103366241173652) (lf 68725718605853) (lf 8255266875))) (node (node (node (lf 1122313) (lf 3522821) (lf 1122313) (lf 1122313)) (lf 29140078338083) (lf 34638576148511) (lf 108203214782563847118798918)) (node (node (lf 14161207443) (lf 3408183) (lf 14161207443) (lf 14161207443)) (lf 102815948431523) (lf 125358017388676) (lf 139104127639725)) (node (node (lf 84626873552489231146975240) (lf 3375473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11879702701) (lf 1744981) (lf 9445818464107210014896)) (node (lf 10805829787) (lf 135802505322647) (lf 69825364451359) (lf 208915598884956))) (node (node (node (lf 9887797112474236461060) (lf 3227925) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11611185285) (lf 105015911309487) (lf 1908841)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (lf 11068262641749675245580) (lf 1794253) (lf 9298240007367613317292)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8855301943827497320592) (lf 103367511432038389123694614) (lf 2056439)) (node (lf 53330676293663) (lf 11585104749883086422042) (lf 1144037465621446814) (lf 14093884496544902398014))) (node (node (node (lf 1433745) (lf 3490077) (lf 1433745) (lf 1433745)) (lf 12282290339) (lf 35737953509409) (lf 16040960235)) (node (node (lf 117108525670533) (lf 3424597) (lf 117108525670533) (lf 117108525670533)) (lf 8707709976289488437388) (lf 15906480325) (lf 140203907735727)) (node (node (lf 18143888236565) (lf 100067101294636) (lf 18143888236565) (lf 18143888236565)) (lf 12282388627) (lf 794709) (lf 7986798647)) (node (lf 88521223381137) (lf 103916399665325) (lf 6913024035) (lf 9445881518900173848766)))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 6644097059) (lf 9298023808193998979228) (lf 130307766132933)) (node (node (lf 14027202705) (lf 3391789) (lf 14027202705) (lf 14027202705)) (lf 127554490237064) (lf 6778626117) (lf 68727060930605)) (node (node (lf 118209782161559) (lf 3359079) (lf 118209782161559) (lf 118209782161559)) (lf 16040583343) (lf 5839167571) (lf 13577312604388730732592)) (node (lf 846764701413179532) (lf 1499191) (lf 53332555702301) (lf 16980599003))) (node (node (node (lf 1188963496839159812) (lf 3178765) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 55528894341157) (lf 69823216672815) (lf 131407277777095)) (node (node (lf 15944596496403) (lf 3391803) (lf 15944596496403) (lf 15944596496403)) (lf 129205167055019) (lf 179227241136199) (lf 139104396091597)) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (lf 16174686383) (lf 117112149942421) (lf 9445818463007429755056)) (node (lf 10671579287) (lf 1107986125593821334) (lf 123710025195735) (lf 141304224768237))) (node (node (node (lf 95117487743109) (lf 3326231) (lf 95117487743109) (lf 95117487743109)) (lf 15369281669) (lf 140200551866527) (lf 7584161893)) (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (lf 11068532859376786243596) (lf 1679437) (lf 62129856897071)) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (lf 3557187619) (lf 1108007568553951430) (lf 2056419)) (node (lf 35736342732817) (lf 105015911211163) (lf 123710025113761) (lf 141304358985967))) (node (node (node (lf 2214731789) (lf 3244321) (lf 2214731789) (lf 2214731789)) (lf 15503646887) (lf 1441187619047604256) (lf 16846282987)) (node (node (lf 7822122132367603810436) (lf 3277149) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449485359) (lf 1712209) (lf 140203773452463)) (node (node (lf 51129237069845) (lf 100067638165556) (lf 51129237069845) (lf 51129237069845)) (lf 1482805) (lf 1794139) (lf 17114783927)) (node (lf 123705863938193) (lf 139100906021037) (lf 15369789603) (lf 141304359002305))))) (node (node (node (node (node (lf 141839281831940) (lf 141304224686273) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454609) (lf 106115557073053) (lf 1876069)) (node (node (lf 5436219409) (lf 3309861) (lf 5436219409) (lf 5436219409)) (lf 11208532105) (lf 141300197744817) (lf 1941613)) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (lf 7449468967) (lf 6510223377) (lf 62129856946281)) (node (node (lf 10478164982626875817996) (lf 1572928) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1387137825643986964) (lf 6107586587) (lf 8523849851))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (lf 15235063971) (lf 69823350956091) (lf 8707908163813707907236)) (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (lf 32438613270563) (lf 55530505150469) (lf 68726792233005)) (node (node (lf 963857191877664914) (lf 3539307) (lf 963857191877664914) (lf 963857191877664914)) (lf 62126769446959) (lf 12470404365078758055954) (lf 132507192074417)) (node (lf 2080595991) (lf 93696104703966975552176150) (lf 68725718491165) (lf 16846250171))) (node (node (node (lf 83572548509828) (lf 3244303) (lf 83572548509828) (lf 83572548509828)) (lf 11611185315) (lf 106115691405471) (lf 131407143297191)) (node (node (lf 15944596496389) (lf 3350935) (lf 15944596496389) (lf 15944596496389)) (lf 1053944578930204834) (lf 663621) (lf 130307497500845)) (node (node (lf 87971199107208) (lf 3539315) (lf 87971199107208) (lf 87971199107208)) (lf 106114751766673) (lf 14295793812) (lf 1007715)) (node (lf 14966841503) (lf 35737953558553) (lf 140202833862815) (lf 1153060609606910140))) (node (node (node (lf 112711552966797) (lf 3244315) (lf 112711552966797) (lf 112711552966797)) (lf 8412526040113556504708) (lf 9371810785588751548574) (lf 131957033582820)) (node (node (lf 86321931657349) (lf 3440973) (lf 86321931657349) (lf 86321931657349)) (lf 130303739076749) (lf 7315628109) (lf 13503584177088541573166)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 3959840803) (lf 9076798001593970114710) (lf 1728691)) (node (lf 53330676293649) (lf 9224227824150619963546) (lf 1153045214564843680) (lf 140204578824415)))) (node (node (node (node (lf 10872832132) (lf 1157564759124345024) (lf 10872832132) (lf 10872832132)) (lf 8265006124671624741008) (lf 139100905971885) (lf 13134568226422340206660)) (node (node (lf 11879456909) (lf 3309863) (lf 11879456909) (lf 11879456909)) (lf 15637733513) (lf 1153027620231151792) (lf 68726792478821)) (node (node (lf 10256777031044749778962) (lf 3514795) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12819243183) (lf 123709085556881) (lf 62129856716849)) (node (node (lf 103914386186389) (lf 1835104) (lf 103914386186389) (lf 103914386186389)) (lf 99517816152213) (lf 1126021967331868826) (lf 8523833451))) (node (node (node (lf 13221666949) (lf 3457285) (lf 13221666949) (lf 13221666949)) (lf 15235113123) (lf 69823350956079) (lf 1892455)) (node (node (lf 12013707411) (lf 3506485) (lf 12013707411) (lf 12013707411)) (lf 10994736881380318601250) (lf 125907840311429) (lf 132507057873069)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 62126769446929) (lf 14698602707) (lf 132507057660081)) (node (lf 6375596055) (lf 100617327796375) (lf 69825498701911) (lf 68727732019293))) (node (node (node (lf 42334217707533) (lf 3457297) (lf 42334217707533) (lf 42334217707533)) (lf 125905692565667) (lf 140200686117047) (lf 9076843046387410583718)) (node (node (lf 46732801155093) (lf 3473729) (lf 46732801155093) (lf 46732801155093)) (lf 59926672416811) (lf 876621) (lf 8855504637150434525356)) (node (node (lf 32437539397651) (lf 3219847) (lf 32437539397651) (lf 32437539397651)) (lf 16174817457) (lf 6376054807) (lf 811059)) (node (lf 53328528793629) (lf 11585104751532957909034) (lf 140202699579551) (lf 2089087))) (node (node (node (lf 385055) (lf 3375389) (lf 385055) (lf 385055)) (lf 1324087980348203042) (lf 1581121) (lf 7449960547)) (node (node (lf 117108257235077) (lf 3277139) (lf 117108257235077) (lf 117108257235077)) (lf 8707655931444491223180) (lf 14027432133) (lf 132507192090799)) (node (node (lf 981886983952629915) (lf 125354795368476) (lf 981886983952629915) (lf 981886983952629915)) (lf 12148170899) (lf 794711) (lf 8523800663)) (node (lf 106113677910169) (lf 106115557187757) (lf 7181475939) (lf 9445881521099734106302)))) (node (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (lf 2885984291) (lf 9298023808194401697964) (lf 13134568226422339960868)) (node (node (lf 14026940553) (lf 3309867) (lf 14026940553) (lf 14026940553)) (lf 96768164659336) (lf 1153027620096835744) (lf 62129722662989)) (node (node (lf 118207768879251) (lf 3424613) (lf 118207768879251) (lf 118207768879251)) (lf 16040452267) (lf 123159329734800) (lf 111225344864161882050265136)) (node (node (lf 846764701413228692) (lf 2064508) (lf 846764701413228692) (lf 846764701413228692)) (lf 99517749035156) (lf 68725987057749) (lf 8255135803))) (node (node (node (lf 1140924421) (lf 3547567) (lf 1140924421) (lf 1140924421)) (lf 55528357404707) (lf 69823216705591) (lf 108203214782563847118798886)) (node (node (lf 12013756563) (lf 3424567) (lf 12013756563) (lf 12013756563)) (lf 129204227498147) (lf 125358554259588) (lf 139104396091621)) (node (node (lf 88520954929301) (lf 3408241) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783085) (lf 51132995624981) (lf 8892402629997261095088)) (node (lf 10805829783) (lf 855784546461073558) (lf 69825364418591) (lf 1711436586065690716))) (node (node (node (lf 9887797121270329483268) (lf 3227927) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15369347237) (lf 105015911309471) (lf 62129454243941)) (node (node (lf 46732801122309) (lf 3227975) (lf 46732801122309) (lf 46732801122309)) (lf 11068532859376786292772) (lf 1925325) (lf 1957999)) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1466419) (lf 122609976631495) (lf 2023651)) (node (lf 18143888220177) (lf 94905178124557991190806554) (lf 1144036915530088606) (lf 14093884496544365527102))) (node (node (node (lf 1433759) (lf 3522845) (lf 1433759) (lf 1433759)) (lf 15503515811) (lf 11806208975238511067168) (lf 15906726115)) (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (lf 1433647) (lf 13758931085) (lf 140203773485287)) (node (node (lf 18143888236557) (lf 102266124582956) (lf 18143888236557) (lf 18143888236557)) (lf 12550824099) (lf 6510256153) (lf 7986667575)) (node (lf 106113677893785) (lf 103916399665309) (lf 13060772241828668530722) (lf 9408965512754617893054)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3260675) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6644129827) (lf 1564735) (lf 130307766132901)) (node (node (lf 7674638256168252833928) (lf 3457325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127555161342088) (lf 6778691653) (lf 62129722466349)) (node (node (lf 100615985488019) (lf 3408231) (lf 100615985488019) (lf 100615985488019)) (lf 8781505959783715651750) (lf 6107603027) (lf 132507192107241)) (node (lf 2214846491) (lf 65425170178103) (lf 68725987057693) (lf 16980598971))) (node (node (node (lf 84122371432581) (lf 3195149) (lf 84122371432581) (lf 84122371432581)) (lf 55528357404677) (lf 69823216672799) (lf 131407277777063)) (node (node (lf 29138736029715) (lf 3440955) (lf 29138736029715) (lf 29138736029715)) (lf 129205167022243) (lf 1753287) (lf 139104396091565)) (node (node (lf 720660063086346376) (lf 3539313) (lf 720660063086346376) (lf 720660063086346376)) (lf 132504104607919) (lf 14295908548) (lf 1007735)) (node (lf 12819095707) (lf 1107989974220062870) (lf 140202833862875) (lf 141304224768189))) (node (node (node (lf 95118293082253) (lf 3408153) (lf 95118293082253) (lf 95118293082253)) (lf 99517413499013) (lf 140200551833775) (lf 132506789404901)) (node (node (lf 117108257235091) (lf 3244363) (lf 117108257235091) (lf 117108257235091)) (lf 130304812884139) (lf 5436448837) (lf 69826572574767)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 3557187603) (lf 999917328870719638) (lf 2056403)) (node (lf 53328528777233) (lf 102816351084699) (lf 140752589668560) (lf 141304358985951))) (node (node (node (lf 3288473613) (lf 3359011) (lf 3288473613) (lf 3288473613)) (lf 127005875298467) (lf 1441187618644951072) (lf 16040943787)) (node (node (lf 7822230218758660702340) (lf 3342685) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3154468903) (lf 6510223437) (lf 1080995317913796782)) (node (node (lf 51129505521685) (lf 1474612) (lf 51129505521685) (lf 51129505521685)) (lf 31339638464533) (lf 6376104027) (lf 16577781975)) (node (lf 123708011454621) (lf 139100906021021) (lf 15772475619) (lf 141304358904033))))) (node (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 1204357) (lf 1204357)) (lf 7084274890716363292816) (lf 139101174472877) (lf 59930162520101)) (node (node (lf 82209907429036952849055752) (lf 3211559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15637733541) (lf 141300197744801) (lf 62129722712165)) (node (node (lf 30238650327059) (lf 3342687) (lf 30238650327059) (lf 30238650327059)) (lf 7449600047) (lf 7583965201) (lf 62129856946257)) (node (node (lf 10478164980977407000588) (lf 117661971955796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1387139475112755220) (lf 14967070875) (lf 8389615723))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 35738356211759) (lf 1044961022799544484)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (lf 58827831877675) (lf 55531042021381) (lf 110016382146554406048989228)) (node (node (lf 963870386419859607) (lf 3309933) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737416605713) (lf 14430150867) (lf 141303419347177)) (node (lf 4228112411) (lf 93696104730989123407757334) (lf 105180088500219139439820828) (lf 16846119099))) (node (node (node (lf 1155085) (lf 3260687) (lf 1155085) (lf 1155085)) (lf 12148056227) (lf 140200686117051) (lf 9076870068535266394310)) (node (node (lf 29139004497941) (lf 3375425) (lf 29139004497941) (lf 29139004497941)) (lf 1053944579064422562) (lf 860229) (lf 139104127393965)) (node (node (lf 87971199090824) (lf 3252619) (lf 87971199090824) (lf 87971199090824)) (lf 132504104607917) (lf 1761367) (lf 1007699)) (node (lf 8191210140627843104918) (lf 35737953542169) (lf 140202699612375) (lf 140754468946108))) (node (node (node (lf 918820095555379332) (lf 3277083) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368103) (lf 9371810785588751483038) (lf 1925227)) (node (node (lf 99516339658901) (lf 3457357) (lf 99516339658901) (lf 99516339658901)) (lf 130304812884109) (lf 6241755149) (lf 13503584176538450182190)) (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 12282405043) (lf 6510272597) (lf 1126035161941164210)) (node (lf 87046200935750735069642768) (lf 9224218816401005428890) (lf 140752589553824) (lf 140204578824383)))) (node (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 1089541) (lf 1089541)) (lf 8265006124671490523280) (lf 139100905971869) (lf 13134568226422340206628)) (node (node (lf 14026940557) (lf 3326247) (lf 14026940557) (lf 14026940557)) (lf 11879620745) (lf 1153027620231151776) (lf 59930565189677)) (node (node (lf 10256777044239291965458) (lf 3342691) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16040468655) (lf 132505178579089) (lf 62129722499121)) (node (node (lf 103914654638229) (lf 1867876) (lf 103914654638229) (lf 103914654638229)) (lf 103915996881045) (lf 68725987057755) (lf 8523833435))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 69823350956063) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (lf 96218878664867) (lf 125908377182341) (lf 139104127639781)) (node (node (lf 2214797333) (lf 3309935) (lf 2214797333) (lf 2214797333)) (lf 11215908654132681342992) (lf 14430134419) (lf 141303419314353)) (node (lf 6375858207) (lf 105015642742935) (lf 69825498701855) (lf 1711436586065690716))) (node (node (node (lf 24740957888517) (lf 3490065) (lf 24740957888517) (lf 24740957888517)) (lf 125906229436579) (lf 140200686117039) (lf 9076870068535266164902)) (node (node (lf 29139004465157) (lf 3506497) (lf 29139004465157) (lf 29139004465157)) (lf 59926403964965) (lf 876635) (lf 9298240007368015970476)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 16174686353) (lf 52232641470487) (lf 679987)) (node (lf 35736342749209) (lf 11585104751532957909018) (lf 1008928926708973726) (lf 14093884496544902529118))) (node (node (node (lf 148437157003280) (lf 3391773) (lf 148437157003280) (lf 148437157003280)) (lf 1324114368627269666) (lf 35738356228145) (lf 7449960491)) (node (node (lf 117110136316053) (lf 3342675) (lf 117110136316053) (lf 117110136316053)) (lf 8707709976289488486540) (lf 15906513101) (lf 140203907735783)) (node (node (lf 981886983952621714) (lf 1277980) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550856883) (lf 6510272537) (lf 8523800631)) (node (lf 123705863954585) (lf 106115557187741) (lf 6778806307) (lf 9445881521099733975230)))) (node (node (node (node (lf 4630618117) (lf 3195139) (lf 4630618117) (lf 4630618117)) (lf 6644080675) (lf 9298023808194401632412) (lf 130307766132963)) (node (node (lf 11879587985) (lf 3326251) (lf 11879587985) (lf 11879587985)) (lf 127555161342116) (lf 1613893) (lf 62129722662957)) (node (node (lf 100615985504407) (lf 3457381) (lf 100615985504407) (lf 100615985504407)) (lf 12819226791) (lf 131955422757008) (lf 13577312605488510795824)) (node (node (lf 846764701413228684) (lf 2080894) (lf 846764701413228684) (lf 846764701413228684)) (lf 846776247694688404) (lf 53332555767837) (lf 17114833147))) (node (node (node (lf 1677795333) (lf 3383707) (lf 1677795333) (lf 1677795333)) (lf 55528894275619) (lf 69823216705583) (lf 108203214755541699262988326)) (node (node (lf 7748434236364146507923) (lf 3522871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129205167038635) (lf 1630279) (lf 132507057823949)) (node (node (lf 84122774184073) (lf 3441009) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849709) (lf 6241820693) (lf 9445818464107209818288)) (node (lf 12819112095) (lf 1107989974220161190) (lf 12913153249393756520478) (lf 1711436586065690716))) (node (node (node (lf 9887797121271134789636) (lf 3277079) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12148056197) (lf 140200551866551) (lf 7047274597)) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532859376786292748) (lf 1925339) (lf 69826572574827)) (node (node (lf 102815008792731) (lf 3473789) (lf 102815008792731) (lf 102815008792731)) (lf 3691421747) (lf 118211661586583) (lf 2023635)) (node (lf 35736342732825) (lf 105016045559979) (lf 1843297) (lf 14093884494345342271550))) (node (node (node (lf 11678236816) (lf 3522847) (lf 11678236816) (lf 11678236816)) (lf 12282355879) (lf 1441187619047669808) (lf 15906726059)) (node (node (lf 117110136283269) (lf 3539285) (lf 117110136283269) (lf 117110136283269)) (lf 3288719403) (lf 15906480269) (lf 131407411994799)) (node (node (lf 51129505521691) (lf 125355869110316) (lf 51129505521691) (lf 51129505521691)) (lf 12550824083) (lf 696345) (lf 17114783975)) (node (lf 123705863938201) (lf 139100906021045) (lf 15504023779) (lf 141304359002353)))) (node (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 35738356244535) (lf 130307497435301)) (node (node (lf 1204243) (lf 3522861) (lf 1204243) (lf 1204243)) (lf 127555161325704) (lf 5704818693) (lf 68726792429645)) (node (node (lf 118209782145171) (lf 3424615) (lf 118209782145171) (lf 118209782145171)) (lf 1450033) (lf 5704933395) (lf 141303419363565)) (node (lf 2214846487) (lf 93694038668630720082395158) (lf 68725718556749) (lf 17114816747))) (node (node (node (lf 9731907717) (lf 3326221) (lf 9731907717) (lf 9731907717)) (lf 55528894275589) (lf 96114251522628260181950494) (lf 128108608413863)) (node (node (lf 29139004465171) (lf 3473723) (lf 29139004465171) (lf 29139004465171)) (lf 837765199746654370) (lf 1884359) (lf 132507057627309)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953460909) (lf 14295908500) (lf 974947)) (node (lf 14966579355) (lf 9076653868811560468630) (lf 123710025195679) (lf 139105067180221))) (node (node (node (lf 112710479126669) (lf 3424537) (lf 112710479126669) (lf 112710479126669)) (lf 125906229502117) (lf 140200551833759) (lf 15638257893)) (node (node (lf 99516339626131) (lf 3260747) (lf 99516339626131) (lf 99516339626131)) (lf 130303739125901) (lf 6241787981) (lf 69826438324327)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 3959873587) (lf 1108007568553951382) (lf 2056371)) (node (lf 53330676293661) (lf 7010609527555859234970) (lf 123709957996704) (lf 141304358985919))) (node (node (node (lf 3288473609) (lf 3178789) (lf 3288473609) (lf 3288473609)) (lf 127005875364007) (lf 106115691421873) (lf 15772442795)) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (lf 4228243499) (lf 7583965261) (lf 1144046262788374702)) (node (node (lf 51129505521677) (lf 1490998) (lf 51129505521677) (lf 51129505521677)) (lf 1387139475112869924) (lf 6241869907) (lf 16577781943)) (node (lf 106113677861009) (lf 106115557138605) (lf 15504007331) (lf 141304358904001))))) (node (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 1335429) (lf 1335429)) (lf 8265006124671624773784) (lf 139101174472861) (lf 59930430971941)) (node (node (lf 9731940489) (lf 3227943) (lf 9731940489) (lf 9731940489)) (lf 11879637129) (lf 106115557105825) (lf 68727060930667)) (node (node (lf 47832446984211) (lf 3408225) (lf 47832446984211) (lf 47832446984211)) (lf 11879702699) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 10478164982626875768844) (lf 1736788) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103915996995749) (lf 14698569883) (lf 8389615707))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 12013854883) (lf 35738356211743) (lf 1062975421309026468)) (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (lf 58827831894059) (lf 125908377247941) (lf 132507057873125)) (node (node (lf 963870386419851410) (lf 3211631) (lf 963870386419851410) (lf 963870386419851410)) (lf 62126769446957) (lf 14698586323) (lf 132507057856721)) (node (lf 6375596059) (lf 93696104730988573316399126) (lf 1826911) (lf 9372081034554964132026))) (node (node (node (lf 24740152582149) (lf 3293455) (lf 24740152582149) (lf 24740152582149)) (lf 15369281699) (lf 106115691372719) (lf 9076870068535266394278)) (node (node (lf 46731190542357) (lf 3408193) (lf 46731190542357) (lf 46731190542357)) (lf 1417261) (lf 663561) (lf 9298240007368016167116)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 132503030833297) (lf 5839151127) (lf 1007667)) (node (lf 1318945) (lf 1531963) (lf 122610245099679) (lf 139105000063164))) (node (node (node (lf 918828891648401540) (lf 3293467) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540137507) (lf 9371810785588483047582) (lf 7449976939)) (node (node (lf 117108525703317) (lf 3490125) (lf 117108525703317) (lf 117108525703317)) (lf 6936768500368374268044) (lf 7315496973) (lf 132507192090855)) (node (node (lf 837756402579759250) (lf 105563317338136) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550840499) (lf 712789) (lf 2023543)) (node (lf 106113677910173) (lf 9224227823600260169882) (lf 1859683) (lf 140203773386943)))) (node (node (node (node (lf 872488965) (lf 1157563658807279808) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 139100905906333) (lf 13134550210374361710628)) (node (node (lf 10805715081) (lf 3195179) (lf 10805715081) (lf 10805715081)) (lf 15637717129) (lf 9445602264933595480224) (lf 68726792478765)) (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 132506252353681) (lf 13577312605488510992464)) (node (node (lf 6936696433977169445004) (lf 1884262) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103366241173668) (lf 68725718605909) (lf 8523833403))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 34638576148527) (lf 56631493189671)) (node (node (lf 12013723795) (lf 3359031) (lf 12013723795) (lf 12013723795)) (lf 102816082665643) (lf 116561924366468) (lf 130307900350637)) (node (node (lf 1677893641) (lf 3342703) (lf 1677893641) (lf 1677893641)) (lf 11216124826914795126800) (lf 14698569875) (lf 9445818464107210014928)) (node (lf 86441664369572614550798358) (lf 135802505322663) (lf 69825364451415) (lf 208915598884972))) (node (node (node (lf 42334217805837) (lf 3178773) (lf 42334217805837) (lf 42334217805837)) (lf 12148121765) (lf 140200686117023) (lf 9076870067985174806694)) (node (node (lf 46731190509573) (lf 3522881) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416805) (lf 181426532859980) (lf 9298226494919463764140)) (node (node (lf 32437673615379) (lf 3391869) (lf 32437673615379) (lf 32437673615379)) (lf 132504104607889) (lf 52232641372183) (lf 13651140118577370775602)) (node (lf 53328528793625) (lf 11585104751532957843482) (lf 1144037465621479582) (lf 14093884496544902529086))) (node (node (node (lf 1302673) (lf 3440925) (lf 1302673) (lf 1302673)) (lf 11745419427) (lf 35738356162593) (lf 109412288176133265261609002)) (node (node (lf 99516339626117) (lf 3375445) (lf 99516339626117) (lf 99516339626117)) (lf 8707709974640019669132) (lf 14027432077) (lf 132507192058031)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (lf 12282388643) (lf 712729) (lf 7986798679)) (node (lf 123708011454623) (lf 139101174472891) (lf 7181492323) (lf 9445881521099197104318)))) (node (node (node (node (lf 2483200005) (lf 3227907) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 9298010295745849426076) (lf 130307497681061)) (node (node (lf 14027071633) (lf 3375405) (lf 14027071633) (lf 14027071633)) (lf 1044931881714614408) (lf 5704884293) (lf 68727060930637)) (node (node (lf 118208171548823) (lf 3539301) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 1728595) (lf 13577312605488242360368)) (node (lf 846763051944411276) (lf 103366241058964) (lf 68725987057741) (lf 16980599019))) (node (node (node (lf 1677860873) (lf 3227913) (lf 1677860873) (lf 1677860873)) (lf 29140078338053) (lf 69823216705567) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (lf 102816082649251) (lf 6912925767) (lf 132507057823917)) (node (node (lf 88520954929289) (lf 3457393) (lf 88520954929289) (lf 88520954929289)) (lf 12953460911) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (lf 14966595743) (lf 1107989974220161174) (lf 12913288357382577635358) (lf 208915598770268))) (node (node (node (lf 86321394720901) (lf 3293463) (lf 86321394720901) (lf 86321394720901)) (lf 15369412773) (lf 140200551866543) (lf 7584161895)) (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (lf 11068532857727317475340) (lf 15705260236) (lf 69826572574823)) (node (node (lf 120407194837147) (lf 3506557) (lf 120407194837147) (lf 120407194837147)) (lf 3959857203) (lf 122609976533143) (lf 2023603)) (node (lf 53328528777241) (lf 105016045559963) (lf 12986944728738600452128) (lf 115457101795695841518534718))) (node (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (lf 15503581351) (lf 1441187619047669792) (lf 16040943843)) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719399) (lf 1062963875027648652) (lf 140203773485231)) (node (node (lf 15944730714125) (lf 1409068) (lf 15944730714125) (lf 15944730714125)) (lf 6863008549520194945170) (lf 794649) (lf 17114783959)) (node (lf 106113677893777) (lf 103916399599773) (lf 15772459235) (lf 141304359002337)))) (node (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 35738356244527) (lf 1062977070778040516)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (lf 1400875) (lf 6778560517) (lf 68726792429613)) (node (node (lf 118209782210711) (lf 3457383) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622125) (lf 6107619411) (lf 132507192107217)) (node (lf 4228128799) (lf 93696104730989123407855654) (lf 51132995575837) (lf 17114816731))) (node (node (node (lf 10268778629) (lf 3162383) (lf 10268778629) (lf 10268778629)) (lf 10773132750418740527108) (lf 106115691405495) (lf 131407143526599)) (node (node (lf 46731190509587) (lf 3522875) (lf 46731190509587) (lf 46731190509587)) (lf 1053937981860438178) (lf 15436792007) (lf 139104127590605)) (node (node (lf 87971199107220) (lf 3391859) (lf 87971199107220) (lf 87971199107220)) (lf 11879686289) (lf 117112082825364) (lf 974931)) (node (lf 12819095703) (lf 35737953558581) (lf 140202833862871) (lf 141304224653501))) (node (node (node (lf 112711552868493) (lf 3522841) (lf 112711552868493) (lf 112711552868493)) (lf 125905692565637) (lf 7084410014100092207262) (lf 16175145191)) (node (node (lf 117108525670547) (lf 3293515) (lf 117108525670547) (lf 117108525670547)) (lf 130304812916909) (lf 6241755205) (lf 69826438291503)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 3691405347) (lf 1108003719927611542) (lf 1859795)) (node (lf 35736342700049) (lf 9224227824150620029098) (lf 140752589668512) (lf 141304358887615))) (node (node (node (lf 3288604689) (lf 3195173) (lf 3288604689) (lf 3288604689)) (lf 1035927981531652258) (lf 106115691421857) (lf 16846250155)) (node (node (lf 30238247673875) (lf 3244383) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 62128917192781) (lf 1144045712696983726)) (node (node (lf 10477894764999764770828) (lf 1523770) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1387139475112869908) (lf 6241869851) (lf 16577650871)) (node (lf 123705863905425) (lf 106115557138589) (lf 15772442787) (lf 141304358772929))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c32c8612969702b45a54b6585960f2a5b1c32708f52d860f0847696bf094c3104b5d83e606625adc65d0c412d6608c83b696af01040a14b5586961ce25a9c13705252d4613883b491f3129c31348dd91f22076267881d11b92d3e03182f0969b0c3c11282c4969706e40b649c98eb21f02416c9c910b920a645388a9105220b44a989150f6a1d0c3064b1b8bea197458d4b499652096414c86210c4a13c401084ae93ff07b44ff4b4782320ee25a2c3270d322d02565c78908661db456587ae9687197414a4b418f1210743d78b3f93ba11d229cc539095d2cf63068b3b8e861eba514c7470e8228a251bc355146d2ce60f08a390f5d2cde0fe8a5386921242460c3e914a510f6036843d108a24ac4604b35836e025403a484f800603544088949109d2cb63ad8b2c9667129c29d4b318a4e1502597c4010f892cb629d87970f322cae25384d6965309642568624964f170408b855c964b1b9c2fd8644964716e429585589643045403a4b1f885211d2504ca09116d2c76293853a9637091c310495b92b625744514b19867201d258bc0eb0a7d2c563ac87ea95431e5455048d7869e0cec03a48139026235c2674b1386ae0df2588c32b0a0e1c62587c7830f5d2c361ab8383161727943d74ad1928e254a3eac1bb02cd08363e487c50d521ae45684207840e01bc10647d38faa1cec3e94b098f1e0f2a54cc7410e8e1f42479c9c306f923c64a388f0905f229c4558829105e254c4798a98960f0cf45754b058eda10cc1d04b038e8e1ec2579caf300ea055422983e095e70abc5794b01862a0a6a57fc6d70e1d2bf63ac87c695f71dfc1db4af98bf2188257bc8d9099d2bd61ae841d07992bce22883de90e320bc4384af188ae116403a4aef8fee2bb62df87770fd92bae121829295d320d445b83cc95cf0ac41f24ae581ce2b8e292853c904b20944704a8788822a1a570c5ab0fa12b7e0d883e107ca2af60da8abc95bb0cc403a418b87be062c1f34adb88aa0eda56cc27508a20eca56bc75f0a792b5606e839095a71e5c568c79909ad2b3e20387c4959b16042bf85d695971f44564ca2712992b1e226844f00e9291e14d821f053924665238918958b09d403a4ac385620ba2560c0e712d92afe1ba837300152af618880749577091c14c4ab98bea187a55bc6c10c412ad61248aa490db25444364ab394b20e12558c6b30c412abe1a086bb0e712ab62ed85e5036e0812555c77908ba0eda554c4f10f812a9e13c8298954b102c1c74aa38f2a1f02550c6ed0fd522961c28827904e229251ac7a107cd209e4138a34953f1e0c54ec69f0f5d2a6e3c487b0953314dc3a287b0952f1d4c3104a958ea20f8253dc2d914f61eba549c93912a92a461378296951f09c41b783b8951b112c3bc87ea9517270c3074a8984de01d2543c44300e929f613a8a7d088e2a163ab83ba950709c41b783b295030c2c53fc1b500e929f622383b290e720cc4394a7b92aa226e49c889a94f30cdc03a4a77926624464a8891094eb0a7414d821f04c529ce14f83e494e309141c74a6f9222209c499871894db0da41c748578a4e14f2410c82110ad29ae2cd818694d316fc533c7770ab929962d087b490c3252c4304a63918e22664a8889894c303845274a5f86d603641c84a5d867a093c1494a5b8d821f0a52cc9ad118d295e1298292911f252c4474a55849e25d2529c367071d29460f58074949f14a405a4913928e244a526c34b0e61292e100898a8c5b18b43e7488992562222514ca2908e929260de8168948f25744984a4588661f42521c06d099e2104520c94b11b128fe1da83b9037e048a51ec4950a7d28ee23b89cf074128e64ee847a946f10a44e8c9d108e924264858908946b231c23d4a338a4a157a518c94f126528be5138930945b0dac0708390945703840054a298f9e2846508895a923b251c48e48b5906622d2513c95d12b528961c7839101c2268a511c91d128e2582510c79b0ec9287e2948764943b17d432e864694370dac1b4800a943306e40568120942f14942ae4a1592c222ce4a388b291ef25844a388f6942706ec2c54a1192ba2312456c8331159283e2928558941b22944a8885a94171a0c3d7493d8e9e1ec449e8a0992ba2532503c0db140b14a429e4a018c4a28043104a038b421ec2500c4f1095d27fe0ff807493fb20d428b89fb927a1d3a4fcc34b03d612424fbc0f3072927d602d82f0909301b4412884893e708e41be49f1844a09fa4f7c1ef040601d24f6c34b052927ae1e587af059611d24f4c6b704ba18824f3c3570f6a0dfc4f2c9b312a5278e41788f293c30d5c1bf49df88ee2776463894f92a2253a4edc2570725276628785e093af14bc3b249d5921e274e4ae891893a30e7c4e7c8c5139b257445749cb844618024e4c9471191271e001806d102a252c42048198006205e40c8816938b18344e1c8a9138324e448a49bf86aa0dfa467c833119d26f607e83a09377112c22a8410937301bc038845e936f000c2678817128a236a4dac4010f8526ce41488a693631e243d749af8a1e0d3439b48238006209441149ad92a222924d5c3410e6126a6036832f134f20fc4a4889e934b093c1c741e983f207a403a49a3848a095400549a18cbe09e414d499f84d21b64319499d92fe25dc4c8841d13370c9c23a4999848a002a4cbc3bf12f5) (ReplayFast.packedGroup 6 0x31fe34a8b6698fb19b40368c7b925a1b8256ac36b15a931e627f8a4298ef157463ac52b09ad31ce3368c718006224c1544c6f854a26da636ca270f9d31ae3e287c90f2e1e64634c6c509ad319e2c08462938f0a844e34c65864e1c62631c6710df931860248503107d317e3b6839e98bb166c0ee818098b706e40568126986b0c8c3438a4296fb143c3fd8738961b0db4158824304e208b43a983b9076a0454228807500820cfc1494ad981b60444486813b15b22bde020807495e70ac461a84d695a30dd456884d6952b0d54476837f146f26b44584a358f4a162a4aec7a502ca16e42c549518ab615743bd84bc929717dc3b2494986da115451a494781b62df24a2c35906b620624a1c28b0769250649f82ed09e6150249fc4f10a8123ae3d288eb07c124e61b684550f420f7a49bc03d013524ae3ab8a94924716a42d588e1103a212c41185ed13f5247e1ba8a4e921b0dd4294810f02be02d2485c7b70f5e16442d1878511b5240e1b983e491db0d541d0464d86aa0e7a324c6490ea61932475c165001521f65e5881910fa236c34e824091d30efc51b48e787ee2bca472c7891619230e3cc8c5a8a7300ac29c489591862252446c8c3111921a6461886890b3230c42c483d918620f2267c903099d01b6481806c8007240c00148679206219a40dc92b1035148e4a28522910f25144434881928a2202429c94510a521464a2885091a7251446948d192962bda40ac94b102920ee4a5883a9063252441841af91a206ba00dc8d100352276468889c90f7251c43d48d5928e235243ac95110e922e64a888b89087242c421483f921620fa423c939108d021649c8084903f24e440f48e3927224da46fc939123d08764ae821c8e9f250c3a7487b92821d3a43ac93f0e9d19be491866e8be724342f9452391d2148a426c8ed0a45212e475852289d3238c274484791ca13a2421c8e709d1133e46f84ce843b21ec10e41af90ea06ba042c84b010920fe426808480db211c0364831907e01b2415c84300d9006e418801a903f20ac00d4003903e000a40dc81b00052efe1e08bbe946f1db451b4af386da2bca4cfc771133d2f9e3ba8be68c4719743114c5b8a4e162a56cc36d15b12c161ae8b04956b0da455a49f1861e27c25eec31317b9303e15485b5181e225262cc44b0ffa124262bc6d70bd218ca62ac7ff18a716fc2ef4845908a01b22b0c5a10ac1314613b831a948316d42678a4111f9205640a8002989f256c4f04c4d807a0a4a625c8b912a2257a624c041160d311e15982e8988b0f3445fc8d1117d310e1e688a3116f257445b4a81812a2a02620c33f15b930fe2fc822c987b1d643234c3b823a0eda408c003048220444a4887c93f725744fd4c3989da179219ac347066a01d261bc2b107bd30d63d183de9867043c29780b498630acc1164c2f867e01d240bc0d308c70544001881710c51186231807308c1236626786e111b2252c4934c2d8aba1d7c3234c2b855220962678825112930a601f8142984f169c2ac4c258efe047c1db4c238eba1fb25f8cbf10fda09d4610c75d0769307e3ae83b6983b16fc3f94c1b8232156a60cc36d07ee2b463d182b507bd229e56888a6982f1ba43f542298452089e1138764982b010409d4c138cc21ce2608c5b30b5e290a43bc87700d9303e461890490ef20fc4a48876981b1dec50e4c0b8d6e094c3144be58de61faa2b0c0d117c9156e2ad87550ac130263c187b090ff252c43f48459256211258ac6ed162a2f1a1f1c2af07bb0f8c3ae83dc95a32b4454d4c078d7a1cd2602c10f027d300e089855c8c47094c2fa8622980300843124bff876e0ed408a8ac497fb09d41da4be18f062f825fdc0fd02752fe636987ce97ef06fc03a4bf58892111c03a4bf3869229e25f8c7790fde1fb43ae8679076a09e437d4bef88b6117403a47f18082026a3f7c7f10ea21fba5f6c04102892fae010829297d3140438c4be784ee1be43234be597c20dfa5f1c5f5178d2f864538ad10f612f7e07e85a70ab92f7633d82be97b709643104bd984860ac41734bd7856208b25eac15903252f4e1d6829a97a30d5c1c14bcf8f061f425e6c05b03e206625e5c9491022000a5e4c2790c8e1f7c1da4837928a20da5e3c7750dda19125e2c7750bfa1d925e1c75117831ae43e04bbf86aa03145dc4bbd8f122eee2cd87b091c323842674bb986fe28365068130976f0d9c1f88394976b1a0c3e34bb38eaa14ea53fc3b9076e0c5453f4bb187660a0c1c94baf8ec614fa5d6c02100852eae3a883b497531d1c3a587b5174f24543064ba58bde17c44db4ba3878610741ae8473139e2e525d0c35506f92e7e08080ff138d2e761aa838097370f141c24b6b89362daa5ccc7af172f28c438c4b9582061dcc1d04a93896e18d24d3c271147d0cce1a1833300e90cb619689a700d924565498914915f1a443d7485d928e217242fc4f10a7520ce419885e908321040364835915e20d44628476972713ac39c4b91896e17a43184b8f81da14f25c6c9c307052e2e3ad853c9713039c29e4b8781e60e425c2c0a902d92e0e3ad853a97031d6c2f284eb0a752dfe0de816c96fb044c05a4b7b860e0b025bcc257071d2dde12e839496eb13cc3134b738cb618825b8c11d07712dbe3ca899491b7236c2674b6d83aa11da5b5c5e90c152da608c855e96cf)) (q (ReplayFast.packedGroup 6 0x8d440c432f84720cba685c65b1a1537de0fb8df69bf31b9c2fd8646969f0d045a74df783ce01d25afc5f50d6e2d7a5f1c65b17c537d62df87fb0fd137ce37687750fd2070c3f54df1915a36fa61ac8b1139a253c462883108ed227e1188dbe9063109421388491062227c61a858d0b2e36f4470832f1bdf1e1434787ae986b20c444f87b10f6e1e143c38c3514861a8c1974ded83c211ea6f5c691161d37a648a8b0e9bcf25345874de586aa1db43c18103172a2a5445888b3018a253c4b08b0f0f622f3c3e7857b09c6199c46e4de380e2010a6f0c84112b220546efc8ad1bbb08d41be4ddb865630d634b8c349bb30d1435b861f0c421ce412f84eb095d375e3e78a1507493756079853c996332c43e74d4d8d2235326e9c58f1485374664586d71961320e3b6864b0c8a09943698c830c99373e07385429b9b16346e5c7870f6137262cb86970f6d371e3d887af09c6163446d4dc58e322e5c5cc893b0b1a165c3c288cf1b8711d423d8d61084a078c5214dab8dae36aa5cdc59b172d28365068b9a9b832e6c1be80c9128936fe420882b102a251405d837e91df06cc0db88ee9b3b07dc0f38bf51b392e5e5cb87b69b7702dc0a246878d0e36ea6dec323186a290c6ddc7850f5d36e636d86d5148536de00e8029053136d6010802d053136ce280865715fd0b16128806105e20b9c33a82c49b631f7c18c84648f4f134426985fd0f4e1d926d7c6910cb22e626d6c94f161d36ae6458a230c6d315e3298c5697231dac36b8b909b530dfc6d3c0b70a79369648a87b69b472c3c21489de9b4312543054d9f8b261eda611c3fd191d23be61183b68c131d3c4fd88ad11de25341c185370c121ed26cec3330915366e25786bf1b331f1c3ac86209b2f17e431286210d7e12ba6cac55f0ab2070405381209b27322c3a186309b2312dc31b4d8f849e2a926bfcd7f0c3d0146418883900a12e3e2928b8e9b131e2c6c44cc58d0a33126c6c49f1289362e292853a9b131e345214d878bf61d926c2c78d0f9931e62838c789b070bf421e4d818e721cbc18686fe9aff00b42574d7d83ba175a6bdc1dd01a211ec52c837e9af31e643e24d7788b61bea688c6d30fd129e66bb8d1117ea079c53c848a9aef07dc1a484929aeb032c54a4d73836e174a6b8c9fb114535be2008b789adb0da44d34d6b8bea192a6b4c0fd0b4e25426b3c7630a7935965b78cde9563150430e87c69463198455847b38f6628c438a4d6390f6254a6b0c4271abf074423b4d5d838e05126adc4790e32356647188ca9aaf0c9c34c847913ba1eba6aac315062e1faa112c30f04490e0611e8380986f0dcc61b4d5386ea05641f04d518eda0efc0688d50844b089415f4b19869a2c626a8c4291529353e1aa84290741353664a860a9a97093c1b383f1071d35261b283b4907706040c381a500a620ec4204d478b4e178a6a2c1b30241350e3b18b88964f1d8c3ab8b269a8314ec69fc53d1a7b00ac2584d3b8a12179269ccbf5076a0edc13e8b209a6f147c29089b69a6b1dfc08c8a329a670aec1164d3186de0dc40054d2f86be0d8440a4c07868e14346034d2d8b7e283a695c7a30ff611543bc8c169a531d7c29f4a3994721eda693cb0f1a4b28c43884d23938225543d74d218f5e28c43874d1f8f5e34764f2837c9a370d141fe84929a3317e44f44d17879a029468ac3cb079a19a4434c15110d22382689c365072534465fa848c9a1f10c4217882a9a1b14bc1b587649a1717d44f44d098052002a682c4211a0a11da493c9270dc1341e3c48a029a0b066c1e64d0385f22362680c5eb0c1533961ae810119c933fe374879d0fd133f646d85ed103133ee030819899bb223c42049f5871e0e5c1b5836919b924964fa84888d4b10cc3e744cf8d4a133c4924cf990c2054267bc3d1079606940a84cf58daa1f3a46ec8dd0b4933ce0d183cc99e3167434b87ac99df0dac0054ced8a561d924fac9f517e933ae0a883cc99d3077c4154ce78bf2189a672c4310741332e65c8ccb0d262342671c77906ca112c1da4ce18b4e1f4266fc6b30f8110ee20d87ea887310ec21c884099bb03bc0054cdb91220aaa66cc1dd08ed335e1b2839099ab20544424cd3839a108423b4cd18d821f1a65bc78f035632da0cfc19f03421f42667c78f0b5a32da666c78f086a1b6c3e74ccb9972184c25088d095fb2bf43134cc98da6191a663c25b072d22263c7876d083a0d7423b88c5139a22dc5138b05073e2c241e68cc30fa21f3c07f81010606085c2c0815104da22244324cc58d26236a661c42319213306645841b091132fe2d38cbd8dae1da43e64cbb815203ea65cc6850bd6183265bc4370fa132d63b589889967051c2d3858a996328bc3884caf8f2e1ab43e34cad94b20df2655c42316d932a620687c4994f124c246844906652e160cc8b85032932864f084231941329652c8474904f209c4f04ca393c20784650ca5908ed237e46f88a8993f10ac216882a993b245c3074c9b8ce21bea64cc3b5077206fc64bc0a70245325653b871099271e3c5704c918f1e322a647c365071d323624d860e94231e3c21184751422322a570c76b15c1322e3b486d70f9d32262f48634990f03f41ce4c858376070c2c543d380da21144498865055205441e9421d854617c410e4c83942a1f3a06ec0ef01ba002a640c0cb06fd) (ReplayFast.packedGroup 6 0x3cae17682e70d0608bc3064f29931a264434889929e4f1e6c3e248f984961b0c47c4ae18f062b82792c6af1e49240e1aa8b9485c70ac40038ae707ee0dcc031805b09ae2a1c57885ff12061e8c0dd88e708ce389c18c82e30d013c9636184d69e471a443094e139c260dfa452c0c503aa2292790c355195a2c7a78fc99513161fec4c84f1d8866317a78dc9ad129e2c0e581837e9e3303344a24ae787ee05743d28abf15cd3c5e27a87c69e2b12b45d74f138e6e13b43984f1186220b9a621c23918853c3e15d89029caf26cc72b4f0d86ae3a02785c34b09113c261a5848e9e0f01841784f058fa20c143e64f038f463c0622082b907bd3bfe249848d069e2b1a574c14715d1305e3ce8c1692071e8c4814efd8d4e188277dc78917a227943da4ef9855e0b9a77bc7a502ba0f825fbc36907210c2e249848d061602445fb4ef58b7e300e2968c02821b211442a810c9de71a74778c5970f6d3bbe2c68a429ddb3a1c1da822d0622119243bc87703c93bae20d841d0fda1e844bf4bd786e617f41218bd69a9f1db46a74cc984ca332276ec6bd0d56135a75bc7a30cea0f9a704c15d146935d65b787c091130f0c4444d33878235d222ec77908b91b462ff8d328d931b2426986d09b7b0cac6de4da58cbe38226cdc6551b4912ce6cd84b29b3b100c6ce4bc98ef22f22753c3bf1db9365e3af8ea696bf196c5af4d6d800e365a162c007058931860048d6c9723076c6304af386e62bca477c6531721117622e88ee969f1af45a74b158eea2c5210ec3630439311e3578c4691d71e944754e9b867e3ada390c7211d352dae32a8b6a9c971db47254e7b8ef239ea6fac7771be92da63bf8b6896e717d45b94d3386e634ca4aec52d12b9251e296894695bf01bc56f4b718efe2dc2748c77f1d2131a63588c68921b036c4864e298f4638a2623c24b188d3ba63a8875306220c643404ee788ea11ec20f81e31055246648c863686130a74184827e9dcb27ec4874ee381d209541c94e0b9c16049a770c2b507c9062e3a8875703153b7e3ab83929dbb107454a4835906a193276dc9e50f6d3b660378041024e050a76bc49f047a183a5c4c755171103be56a8a7101de002a76ac4eb0a293b4e4c3852513113b462f486550c1939562bb856b0ae225a44c48d35130d23ae0b283750012001426a88eb1caa0f92767c08100fe1c52492c40312493b362448ecb867a25da764c56b13113b1e4c78ec584f21df46b54ec392ca3b0645f8b089d7f1b041784c4d8692313275ec0f100153aee11c89769d7310fc1b683b49d6f09446264eb58ada2622759ce75052a090c0054eb189021f0257ec4ad15f935ae32e8d6a930315ac4c04eaf8d2a3a8453b8afe9d5b2fd461280749d5738dc02182989d530db413a845107693a9e29d853d0056029c0054ea5880e1f22751c7630ab13a8611c86951ca13a7e1a4803d807a0a7274ec97b078225f274dc2df0ce21b3274cc007003a36dc015829d0c4a0c242fa827e9d2f2b246484e958bfa09cc3234e478542391a726ce4d12bd322632a8c88934f00244d34e9383761192748c52d023a158a646c6550bd23232747c3f702b2065a746c6550bd22a4a745ce211b8d3a2624c849f136d3a1e1dc81bf0769356e0f085011ab52e3634a8239171a3942742c57f07993a0e1b881229d0308e41c14e7f8e761eba6d2c5931b4a2daa73ec52913461d8c1c94e6f895a39ba721ce4312910d4614a8e3706a139ee13a845b076939e611783929cef1a446918e529ceb0a5400f829a9ce719dc3b249a786de269a738c25105392d461b78b509cdf2ca40788d289cdb14a405385409cd709e41dc4e698d322c3a721c0ad1c8536c613c8647076a0ee40df8db09ccf085c1354aab8ed210ac36f87ce8237046c5554e6384b20a72677c3970722091412a8cee9cbb194c7314a7186d229c2077c0ef1cb939962198c929cc71a446934e6194ee183272fc3f30721397612a83969cb7254c48986109bd31a446f48e529cb310cc6484a2b945614f272bc953153d395618882be9ca71a44728c5e90ca61832724c7691c91393e20483969c9b253c54f4e498dae25344e98e489c970d7421983a69c9317a432986329c8f21144328a4302a21e441e64e4587ea10044bf84231305390e0dc8122854f236c153882a9c8316ec3cf87ec9c7f0dbc13d83b89c7b0adc1164e3b8c7a12f2636c7830ed21b5c5878d27129a11b46364e398b261ec271bc29501220a6271ac783177538ce1e2847696e30dc45b84e3184b2091c0054a858f061dac348865919621b5436d87af1b5e253427e8505144e30443e843b3950a0eca717c5251a81310e1ab878918860df2716c6ad0d7e135a715c6b90d52135a714c7a509ad389e1888315045933b63cf877719d92dd627a8b749c4b14bc054858a9c4710244fb4e218f0a1a2c3d74e1f8e92182a70ec11912a133f62f58cfc9c37183c05b8e19892a150a1ddc349066e2fd403a81150775385e5d38a9e9c231dd47084dcb8b22372a70ac2390d3e0df4709c7470f5d34e63be8d389c231be422687ea9c1f1dfc5ac4e0d822a050a705c14503660502704c2790536381e0a2814103662c62702c53d0a7602dc24a8a8b0709380e2df87770ab1380613c877d07692a863fa8775154137fe11a823d128a205405e837e9bfb0df43a5860e9bf7))) (q (q (ReplayFast.packedGroup 6 0x26344c88f290cb204827e2c1fb18a904863b385bf0a4a157439e88a91382182c24a854318aa029c0f78120984309e42258c210fd93ea68048fd8987b0d044bb463d8c7a3e3c6d88995187a3a127c5ce4109ad30f62988fa88c871e7426b463d8c7a3a12320c7950fee1fa231fc6ed187918f62988db11fba26541bc81291f1e1d9c4c1897d0ee6262476985bf1f9a15644c9863d0da61bb4321863f0c722644320898d1e5219646ce895912aa22b44718f3d0e2208bc18e82948c833e2c004900c8c7b3f744be877313121d9c7c78db1132a14c41bc81291f9a264c31e8a1d187a26344c88fc51b3918f62988fdd12fa1dcc7698db1132a3e3c4c485bf14ce0de40948fcd13261d9c2ac85d504ee09cc31e8641201a26347e28d9d13223c7c6fa87ef0f423f227e2c7730e8225644568fc506fd40362988ed3131216fc5338b29001602bc0538b8b0ec930f632f8c3ca00f12ec32750058cbe1bb43244fdd9fba40148038e84a01715a44c450079326400c2a285311f1e1d047e2837f1366254c805865f0cba401c4c8500b84f21d9c805898d1b3a26443768c3d987a37d2805c5251fc640263ce879f1fb5401e6ce898ca00b3e3c7ee812906f2400c7e68e84a00715bc4c44ebd81be3af2800c6f30bf6193a7ffcf79131529e62038a78990f106c6434ffd8d6a135a7fdc9890ede263a7fcc2791cea34c27fbc41b0fe53fd634186990c423fce12989769fe31ac44bb4fd782521cec3a0876713121dcc4be827908963ae41da83b312fe1d743b18d3106e23f5c7f18123131a01cc0e087ed0ff2264c79487af12b222b44f989e112ee031419e896d08060b127f7c58d10f93fb63ce894a9fd71fd43e24fe98b9615727f3c79f1fcb2cac3124ddf9bbe25627f1c65d0bea2ca469887649fc308e41938f7e9fbf064c0cb81b30112082a7eecdb113293f6e5958d8a9fb31ffc576844d13de31527c0c5250eca3e046c54fd78ffa1bb45464fd5880e25b27e9c5f90ec91b0e25386c30c513f467cf800a9f9f1bb46fa4adb86da2b6a7e6c7f703193f2e799837c831b1e542df852515c6299c7c687c50bbe029c0c680f69f9306fc22f4fc7814e03da7d4c767131e12f43b789891da63ea27e2c9871da6369a7e1c7a106da1d927e0c40f19a13efe3fa8cde9f7b2fbc3f687eb0b963eee37880749f7312f42ac4d9d8e7622ba653cd9d194d3ede5b787c49f6b17d412986249f6702cc2c54fb1864e37b27d7c6ed0c8d3eb60a68a4294b7103c52d4fab8cd2133a7d4c5bf0ab13e9e3af8fa58d0618827d1c67f04592eee39d8bba9f43254c50549c5938a0df27cfc0f10952150a7cece9b00153e6e7188b429f3308d443e4f978d3a23727cac251052e008400e85429d0b15d44c34db18aea1db44be8769131e09e46d881290ed626245b88e05131a1cf43a089871da6369c74289831f2a25644a988ad12263a044bb833d1d66194432f8f290c16125429d4e859f1e261c3b58ed31312369c3b6897d0ed2263c13c8db1132604a45b88e05131a175439d8741078a0dfc45189b31f2e22dc464895312fe32ac6048b0f1c42108c2718e8511b93e5e3b6897d06da264c3b4898f04f21dac4c48767114626cc5138953161e1a0c29d8f8d1c5226342588f29153e13ac32f897717ae0d040058733023a1b4c2ae83bd0b4e106c3e94f958ed626243b6897d0ed2263c13c8b7113262c3c702898d1e522a7c32f834b1f273acc4bb4f83935a36a2714c5f5094e38a43b24db18aea36c2702c65d1f1536c63b6897d0ed2263c13c876b13121f2c09483790e7a1d9c4c38ed31f1e14ec7c68b7100160dbc2fe87650f2e1e643cd84d7094e26347c188051b62260c7768651078a08bc7024f9187f63c9a7c7c57713153e3629d802b0a7934f629d853d155234f27c5c5f51c622d247554f898126026414d4be197c20df27c3c52b1c113e164a98b0e9f072b8c717802b09e22aa45c080f7031a1f227c0c53d005634c27bfc741195b32b423d4f7d884611da7bdc36d07713de62b989869eef0fe43e34f5d881a3d727bac887193d3dce06889e096b31dfc1b68b589ee3078c195847a9a6702ec06488229107040c699423f8006220c11f4f6f86ce276a7b6c6d71a4d3dae19386991a4d3da609a82929cf3193c32885e71cf218327b3c57f1bb53d962c68dda9ec71a5c2d187b69ec3106c61b4f5f8d321eba78ccf1907093d760728cd69eb714a40054f5982220ee27abc3fb0f913d5620e8cd89ea70fd41c84f5183c62122783c2511e0d3d3e128802305e13c76127839699130d7478e44c1898232227a6c77f141d3d2e04f83a29e930c945214c5f877e0d542148c5e9e8f198412b89ec9e8b234418f832510812e8e0ea8ba29e870fd41c74f41963e27745874f3f848e090c3654a6f8cb214045374c95864e3252479c355077e3a8411c88f2992b1a5464a49d184ca274264acea10ca6325279ec355077e0df2790c3bf1e413cee7438ea900e93ce623a89dd153d3cde52c89be9e6b03941cb43a5874a1d041ce4f33915226cc4e089531679329665283849e6309ec1da4f2f92be1f3a796c9530e96244c30642e387ee0b8c5ec83f705620b8c796815507ba2a040ca4bdf8e961cf41cf4af3939a289c6a78bdf0fa12b9e065896885c7001c57383f700c60b8c5794bd784e62f5a796cc4117b1) (ReplayFast.packedGroup 6 0x260c0dc89931d7625f41df87010ee61d041ce87bf13190e764c181b913263aec4be83bf1dde08bc259877313121dc44c7812112d23f2439d87410ece17d42c987b112b2233c4568f71202e35841bf88410e7e0e745ad473f802e17d41178701077e25dc4ce899b04621e8420d8eeb102a1fac2e2865d01821bcc3128b2b130d0e764c181b913263aec4be83bf0e7604844b487731312164c3d88959119e405c6b08f71108221fc7778741115a0dfc00b894d139a180c2598fc90ece0b1c79285c50a563bac2ae80fd048208441ce41b99f921e542598ebb12fa1dcc4c48771131e1d9c0dc89910dda1fa42e28e2b154506e62598ebb12fa1dcc4c48fc903724064270c7950a4a34f20dcc98309663aec4be877313121dc44c783bf1f921d043b385f50e7e261c2708977064e35ec4b6865d17ce06e47168aa283731e542e2852b0b161fb4704855d0372117a270c9831f921e542598ebb12fa0efc1638a5b09c225b239fcebb12fa1dc44c785f513063f243ca84b30ee626241df812112d21d9c572896d03ba140432e8ab712ee0c9c7bf847b045e232c31088e30d0638b438a85c51a2112ce259898d1d7625f43b98983077e3f243e587410e7e262c78f87f70ff6264c3dfcf290e7b36744ac8953115a244c1bf80b70e7a196430584950936261c769853e8e7f1cfc2b88ebb12fa264c3b98983077e04844b4873b0e82261c76989ef0f6225644568da88e7f15c43df44e18e7e1d040ee8d7b01a21654195832306fe22ac4d9887113c623240c3853708ee138400a883a8f7f3f243fa89911d7625f43b98989096626344c183bf024225a43a089871da62b944b681dd1fc225dc29d87bf1a7e25fc20e8f8308ed34fe3ca8f768f7f1b1469f44b3930612cc4c98fc9024225a475d897d0ee2263c3b989890cba17d41df87cb06f21cec3a087670f7e262c78f85bf1dea3fd43d78959119e22b479e837f045e02dc310862509e2321c4c384af0ac2001c4b690291e4a135c4bb879d0de63fdc4cd50298b7e14ac8148cec990f2b8c4c447bf930612cc4c98fc9024225a475d897d0ee2263c3b98989077e1cec3a087670baa164c40787b10dda25344ac8a1d139a22b41328f3d045e2dcc35a86a709ae1e7c2e2852b0fe6321c4a844b3a0563f243fa899113063aec4be8771131e17d432e8ab712ee0c9c3fb898b0ee626241df83790e82261c6bd896d205e231c4d68f3d045e18843128d6d1c5a1efc81684b319da00141bb502f8bea197455b89770fea26443ca83bf133a266c1fd841b1aa640b458d8bdb001540b671685c51f0d40ae7e487f51322260c75d897d0ee2263c2fa865d156e25dc19387f713161dcc4c483bf024225a43a0852515ca25b40ee847b1f073e0c4634ab784a62ada814ce0906ed409e09f8145204b045c57b5017884a0c8c23a4eef8e761d041be8eef136623244a98d610f5e3d943d84eef8e761d041be8f7f136607440f188c912a611d43d787b10d0e109434b8eee8f870fe43e14fe98dca000e001892c9c731cec71c4ebb9f9204843b3896913063aec08c8fc5024225a475d90170ece046413a8fe90082050c0ff901f1315408e0f8813b2043038c06b800aa03f12f472a4fe982323f5c03a87631fd1406e39d8741079a0f2c0a5814d0292206415350178232406a808c2791f893aee09089690e761d043b38ffb04f23aec808898b202e264c80f81150222405402081ff15d640744bb89910d321ebc4ac88ad1b760e0a80bd011131604844b48ffb0fee407c08a8767202a010480e899104f20444575897703fe3aec1bc8741028a02dc1c188a9138212ec6b59001131a405c63f8986a03f3fec80dc2790ece3f12808c767024225a47fd8ebb04f2406c08a8111202a01045758977203a404272dc4951cb61eba75dc279203e0ee41d987611a622fbc5a48e9b1d76263280fc22f04f20454088901500822bac71b89770cba08e44c6501d9632268280dcffb04f21d9c1dc83b30ec234c41b88bef200e00fc74d86ed12ee40468088990a03315c44c350178f2a1f1469e87630a4e0ed426b89bb1552373a808cffb0ece12ec2808d6b131a196434a9010a02b09e47eb80750ec2404e37c900695d73a6c19f8aeb001540467fd873d0ece183448989350e1e1c64369831d064e401c14989770bfa403e128800aa01b1cbc04c87308b2715142c99009930e3b4c4f74fdd84f6192a7ecc07517de30927ebcbef17fd2aee1388aba930b15c42b589849a4b34943d74fc99f9226543b6897c9f9304843b3899512d21da43b5898f131209e408c8fc587720ecc7d4cdb11a613a0e01f827907660ee47fc8db7150204ea5a4c65d169136c601f8c2902822a04014829294a722dc58449ef8b360636560853c82430de46d88121078a3a744ca8983089606347fd8f8f0ffe2bb43ae8e7b1d5a27bc5294c219a6230ec005418d9b6204844ca83c513060de474e844b02521d9c13c83b50eba15dc4c587ff15da063231ec279076a0dc470241218c7a3e3c6d88767132a1ffc0908ffb131e16fc3b8897d08961fb43f7875d0f3a39ec75686fb13de0d2462c412182423a120c6c7ff0ece26243b9897d04f2112c61083b3076a170c74141218c7a3e3c6d889950ffe04a41bc87410ece3f5c0c685bf1f5230847e2896d018a0dfc090865f0dda26bc56387ee8243)) (q (ReplayFast.packedGroup 6 0x25ba814c477118a231c51389ad15320df27f0c0e71fc1373e3cd83fb1b9e18643e350258222293a80ac29f045933ce1b281191fee33cc65a50098da61f4a7fdc20f05513fde3bf8119028204fc0478a7e9fc3103c7eecb8b0f8d3f2643d88ba9f6f31447be4f9d848631041494f8384ea0a4a7bfcb1905393cc623b847500fe0c7c43b4f2f902a22141354f1981d20e4a77fc03f001504f6020813c958b2b141d945ef8bde1b7443a8f2e9deb35c458947c38f361f0a777cbcd00e93b763e387c50d66203275dc17107993a0e79d81111f3938fe2078fb699bb22dc4fd83cd07a217ac20f8cdd055138e604f884e9c230ed43b090069beb07240ec882a9b0f0fe46684d179e320df2688c7c50f8e1aec4064cf38efa38fa13dc77d1ef609ec0054cb581b203a40054c559e0a23643e64c5194b22c4a624ce2b0f8d2f9e6798d1697cb09e41b285fd048a3bb25adca71072234241c74b178f2e361a563c5fd1fb9296e07080f5001521fe65a89948e8308d440a46a782b202d2259c03f052512163b08279169234c21cdc02b0c4909f602e8198827b07c409e41b984f23a0c69883b8824312b458b409182421d9c0dc8969090a02447fd898f0ed21dc44ca897d089604641db83b30eba1fb46aa85cb04032cdc03a4091890a04844b481b90ece09f44c984b3132a02440fe81f3040207ac1ce8ac712da262c37c8e1109c21fbc3d0879f09ae25fc1cd899111ae197c789439b8b4e166c0e38bbd12ae242428085d681231d042598995090a04844b481b9012226443768eff07361134563847d0082409c32f8143053a291c0898d08873721fc24840918e8212cc4ca81b916b6406425989950e8209f44c98091131a1a441cd40918e8212cc4ca848503721d9c048844f0d4e296c4c846a791ae1a9a52dc1b909662654048844f17e606e425989950e82296c4c3857116b731544c54a5b890a06e4249812112d212cc4ca87410122111413e837914b6050c0a2811301d6039c005841718aa17d447c84850372124c38084b3132a0244563851101360b9458d4a5b837212cc4ca8091158e0484020896890ff235c2e587ee81231d9c24284b3132a1d040dc8491024225a4048811717e5024624885f5028619745f98be70b9602443ad8a668e8312cc4ca8485024225a40dc876713121dcc4be844b09220eee13c83ba8d4f1bb432d873f0e623c4c353473b9e26135a270c79d17c909f63b381b9024225a424287410f2a38441ce8a5b04fa25f43b984e1131221fc39d44e1931213844c3427d837204844b48741090a1e54708839d04f9296e6248741090a06e43ca8e11024225a452d897d0ee626248128b5a9893296c4be8773131204844b48b5b0226045c0dc81450cba2fcc5238d0905392d6e52d8767024225a43a0848512fa1dcc4c481b90f2a38440a1809100822b1a048c4910fda02442e5807494b706e43a08485024225a4225849114b61cf213ec44b09221d9c13e8a5b822a2fca3a0c99509671d9c0dc812112d21db44be876b1312046452d81fd17ea09f2242c1b9090a263c3b489950ece04844b4877112fa3fec2258119076e34c41d98c2903fa07ac5624485896606e43ff84850e7715c44c54485837212cc3fc89930ffa261c2428f2916b60e6e3b381b9024225a4688897d0a4a263439d87410f5e25344ac88b7115a2b8c05b80eb01b60dfc740800b073625dc1398bd7160e0cf47598c4912fe04d456383cb1466157414f86390b96314403a4b5b824225a40dc876713121dcc4be8b5b03fa07ac80a4b5b93121dcc4be8987024225a40dc876716b52e9e5d387ae96b7112c13e811117921ece0758593807e0512242c987037212cc3fc89930ffa26443ff898b024225a439d876716b614942c987b3038e07f40f5848500ea1be43d88957121234fc28085d70b4e299c3f981330f3a3676595853e9a7f1e7c2e287f28f6704844b481b909661fe44c987ff1316164c2fa87fd13221cec3b3865d17ce3fd459490270a02036c00582730c8e3e6c369831d0f653446225811904f92d6e5ad8988979334c4798800a96b712cc0dc877312fa112c2fa812112d21d9c13e81150cba2f245f98ff884bf12b412f862694b709f40a18a5180822fd239ec279076512ce3b381b9024225a44ca876d12fa1dac4c4811904fa2fd42428b5684fb0edc1d98d3104fa30a41cec1fd14a106e62598ebb12fa1dcc4c48771131e3f243b381b913161cf41ce89908e7b16fc3768df50e7e1e7426b85090bb50e761ce898d0ece3f2409089691d7625f43b8898f0ee6262425981b9131621fc4c98983077e1d04348873c873b3f2409089691d7625f43b8898f0ee6262425981b913160e743b38fc9024225a475d897d0ee2263c3b98989096606e44c585bf0fd21fbc3ad87a10aba26e408b8075062a287243fc5bf0c820e7637c89ff18a506e67e48ebb12fa1dc44c7839d13221bb44c181b9132612cc3b983bf024225a43a0887f131a296c5ad8959115a27cc4d5897696b71cec3d88e39201126ae32f89aa94b71d9c7e48ebb12fa1dcc4c484b30ee2263c376873f13060efc39d87410d061ebc4ac88ad13e627be76e897690ff1d9c7e48ebb12fa1dcc4c484b30ee2263c376873f130604844b4873b0b261ec44ac88ad1e7a08bc5b987bf8d6a1a9e35384d68e7f1e7c2e287e8873b) (q (ReplayFast.packedGroup 6 0x25ae86290ab12d2263c4b58a89932e25f24b5c96b15122644330853118d936d640090ae98db095c81c876106d2286c312803f06130c246da4a8992d63ffc3e58531097a31b44c9897d131a26448649063216e20041fa840b12fe25dc1ae8567131238ec3e885a70ab63a8c83081171dc6002c4d18b19072604cc09a85e30526143c5444e3b893617a44b2895f117e244458482cd96d60b343074c6d8f0625f44c68991219a25dc12783411c9e25b4501894d139a289c3e885a70ace26242ad8ea320c203f408b8d4b1c760e4c4bf800b026a40c4725496b8dae195c4b5825718da264c85c897d15aa418c4bf896d08161e3c648835d12ee25944b18327119e22fc471871108f242d458483cd0d121a6c0e482a11f5931b632b878318da322c34c895f129e280c4b68dd19c9e25da4b5c65712d6264c4c69063081625dc19386951ba20fd4824496b8f0625aa866ca9f0d3e25d64a9891316d525ae645895f129e25d45018e6912d543164b490c50efa09e47e281192151432e3be865f203a2b1c77f50c9931e194432a8657131a264440086b3218e27245ed84af09a614246c050c79002198435989c90c3d431625e89691ffe430e85490c18efe04645b48fc5151e14b4005827513fe30a285fc41303313d0e1b28f42a17b096c124800aa17717f4771800a9e873d0c7764d2389361a446918f22a173095c7a150b583b242d285bc8010f1e25fc1fa820ca16b0c9423c4ff7a1520d943bf81191fee2a3c65a50b388162ad465a8390a073095c1c98991196a17e481c4f3588123cd2858c7af12a6244c5b5898c92eb194c3488c6c92d725ac4ba824f1c9d42be35989c9146142b62c787b0a15710a44be842312fe106c855896889670ecc088897f161a403c25950ab96b242a62b38988a14f044400543e781520f9a72ec6d71cb942964c78977131a2a7c34f89151da1428e2c9800a9c7b25fc1b683b507661d4c3be8111022a12cc84f803f0082002c71e8074a13f0a4c14c8b190ca2263c4bb909f132112ce1d98115022225fc5868c410966002a850c5830a3a054a84fc69918d942765ff804103fe051284dc3f112ed42663c188b9129e2c2416587ae9993077c4204af9939a289c6448cc90f9d0f4e336858107a509361268af89e870d9c7a15097804e12ba84ac0dd12d942464bb909112d93ffe3e5846b0a623ffa6ebc2f705f2375a849c6b70e71424617180dca11f3a1c58c82929d270d941c98255048a268c610811d0a5a2dc405a83151d2542364bb8d8f86ca363a624c79b1f0e3122845c6971b71422636987329e9337bc7a45087928a148c4fd50858b42410a841c51d13f53986730870ea10317dc310507f8d8a1f1a83ec51913f541ee3be827914393ffe5728fff12d141e63c685a90fa13d166b08f449c9f03947274f459e8a370a76dc9f30d3e3b6a6cec75b0f4a1e8c6ce4f3195163cf2572cae51329285634f8da28a9b0efc3c18429139a289c31688ed0a9a2f3a2f7c3bf0f060d542b084290bde18b445188c5129a3cf44df8a15161e302400b80c10b1e167443e8ba504221d3c45a8c5e8c5b0d5421489cd144e27ec3168c5e8a6b228c4a689bf0a6a302250ac42908ee3cc40ce819f142a353a83bc3bf08ea11dc80b807f20eb07246ff4d938dae274c5138d92a0e7090c1398296a0df1e3c6618a1112ca0cac19188cf115a22fc23b837f1a0a41ba572cae5131541c61b580d90725274612a803f053a0a6418e89d0a0df034443b4e579cae27ca836c65d0c492b965728982a0d7208c4264b8f9cfa14f24ccc0ed140a2662572d01915ca2e3c7644ae595ca25ea80fc75b0f321e5c6d3c93f09ad2b96764901f077e10a480c8ae512da336446389ad0a4a0efc6d389be9bff21044158dff1a2d41a607e8e4a9abb357423c506787ee25da79ac96d12f6093c79a4c658cb21a542808c64a0970efc8254af38dae1f4a4fec35513fa2bca1c0c0d30701419650d8392a0c729c465a8cee95ab10340728ad513460e5a81fc3fb207d29be11c8695064e29bc63f501fa03e25f271dc03f1dc60a741498e3b1d454186296811312a13be61988ef8a0bf19243bd84baa0bb12ec3244d699ad21f42827c3df209e0f92579c42915e5416e2fe8373144141664e68a27074235a45e7505783ba166c821503b8dae40ea616c8b112be23b432687cf01fa09943698c2ca0ab36e46c487cea0a7146428e810aa0a30d544e689fb18be09a46c4504f837605a2663c0e9198d413608b855a93af0dd44eb44678f360fec06b837502b2354c1f282af08ce064a47bc8f70fa53b861ba81591dc2135a72fc0e506ce397a561c2491585412e0688f379e6e11da824c78f12fd411e126826100153a8e3ab8ea2a08b03444df4f5183a23d42821c9df1811410601384b09ea70d9c7a946a786ea1a9a233c1b508cd40fe0ae81928103020443b46a78a5a1a9a81ec06114353bd63c48ef4933303b41c98ee3133140ee4e98a270c661d0c65e503984ae19841c980e9140140de1388b510bf23bb41ea822ca06b0364819c111028140c61328f9ca03f407c4c5413d81ce050409f813d007e34c453f501fa03e40c47644aa78cba38c4553503184f21df408c8b710e7a2a3c6d8800a992b1b5c64a502f848e0a4a816c0eb00153bd61ab8ef4938b1d1c3a189c4a057149c6a0496f87f2) (ReplayFast.packedGroup 6 0x24441a4dc1878a37026c9c76920751dae3b48d928a9b1dac2a64be58efa2f92610c77f18412f263be8bc89fc71df47f14fbd8ef23ef20dcc65d03713a6612c8e989d5f194c7574a9581222a52867c3f717a941b6400820c87771df41dd463f8eee18fa441c77311053a9e0488ea69d1b17d4836476f8ede3a32561c3f11585393e1fb8e4e9fd71e547f54fc38ef23f0a7dac65d1f69353e1df8d4ea08307f460a48f98bf223e2476c09111d91936048864c9a7f1ddc69f473f8eee1cfa56dc77915b513863ba84e0a0031dd48004ac78efa2b1a7bdc40114e13c761fe8f1c979b13cc82048e785c6239c8108bcc956f17d455b48f5911242ac4b488bd11e925be1fa896e91eb1e6c867906312f6034483789771d06263c47a8cd113193a0e586836d04f21df47418f7aa19f0fd41fc897b12ee0344837c99b064e23144638a27135a0e141bf82390e8e28a44c68c8b20dd432e3be898ea0f703041ad837ea087047c03a4eef9c5a1f1a5acc32b15bb076423d488987a6264a2a7c7d31b261d1c3c683a10a9e16d21e9c9910aea22f444483d30f063ffc2ea8add12fa0d542b08ee1161e30247948eef16b2263a777c8bd1ffe17542f7853312b52b764b488bd11122cfc4bb83d31ffe175483d8b0f1e52094c777897f1c0e263c13c877d0cba12147438b431c6e2b72777c783140625b458683f72086408422884531ddd41ee3c1894d12b23b845138c9d19161f3c4c6906f931e1b4c83d505d8cba17d4310488987a61f2c235880b111233c62ba896896b319742fa8ff49113108c4bf842912fa0db420d88bd1ffe2d647008989131e178c4bb8b0d19e2410c32b8888a0870db43c18a0312da07d41fb8c191dee417426b48898dae1e0c4a6895913a6289c4568889197933c61b680b701a225b41fb90af0ea22f345ff488986fe1d2c2a486308bc71b5c3c183271cd21a644a6895912aa289c46788e3197a11ec38a85a7038e13e42f143d3917a410c8378e1f167e25ec4bb896d049e1024865897f191e25f41ae8889039a077c67889cd116e0f4c6448217161133c6462894d19e10f4e1ae8783139a22dc5138b05079a2c245e787cf199a03fc1e950cb917a41bc59f897b2086431670f9074a15f0b8c1ef8d53055e002c0f48cfaa0df410c214842308361e0c45e897b12fe25f41b3906f12da0fcc700898f18ae2de44c6507592da0fcc4bb90911e3941be0ea8a0312b2233c23d83271a9625da821c8bd1ffe1754830904320dd2cfe1938b3f1cd141be4b48ee11e6a39a44bb4f3592da3cd44bd50438f0622f42d08a03208625344ac81d90392273451388cf19161f3c23a86db064e263c4bd896912ee20ac42988871fee25f4837897f160a32241ae905304da086449e506f849e0fc45eb8cb5072d4186214897b12d23fdc4be505d80c640840cc5049833240c6030800a968f1dfc5a3495b88521e0c645895b137d402e45189be9f571a7c7d581cd1b453eb6468888504d933260e68cc899030d5464048f581a2327447a896519161d1c3a2878b0f1a0dfc4d988c908ea11dc19583230392290c250859f0a6d327646788ad08ea11dc195832320e9315e36b86910f062c3c6f48e5d129a0cac19189d3144e315c3e7821108523272511c88704d523be6458a2311dd00ee01d809a9f57040c21487831e722a7c6eb8325129a20ac4e68887172a0e941af826c8343068443b4ce9839a33a27bfc3cb1eeb085c1364ee18f0625344ac8a27119e1f3c5e7847508ee1b6c0d0832b10ed374e4df85330f6133c63c18cf108522c7c80b84770f621a1c19581cd1ba5393e77087a309ad38ee3c183cb1f562c3a70fc1d52109381e1ab842320dd32767ba826a8037013411d8035003632726dbc01d0525348e5b8900a98db354c4d14b498efe2d446104a899b6e3aaa4b5c6591a4522f62ba80be88c3095c6da42cd893617a445c8911059a0f2a161c2790efa3f1408c8111022a12ec865417d84f2197c3be8db71a620ee47438135203902fe85590c512d625a45448fff0a6202fc12b865d0bea2804074803f18da2d2205fc0bf1326418c1fa87cb08d611842058fff02fa264432f8801117a09144d1838d164e09dc377833906361cc435482c2964f27fc0a2813f0082043c03a48bd8cbe42a43bd88bd0726286c593803f1efd22f632f906308160fd406c8cb5071242ec139822d052a37e45bd417d92fa02fc4c9906307ea25fc1ae878f081625dc56a896d131a1964193869519621b4c45e8479038e05f44d1838d028a04fc1478283022641720bec49b20c605f41c98145007e286a45ec78f1962231446588b7144e238c1e687d10e3205340d3850509fa36e20bec0b701b232d41c490bb04e608b414f8b09117622f445b88f11226226c462860b05aa11e43a4817d0a6d31b613b89ff028902fe4be8fff017e264432f8c6d12da07d4072813f2152409c08982771a8f0ce44d1829498db197c3c18567140626244a6877b144e2f3c3e785a70da6300c4d18e95196a002c01f8e07053902fe3c187a9131a0de42358fff0f961c04348880b18da1b6c70f80bf12da07d40728e4f072e25dc1f9832712fe36bc56584f91a8d02fe32c86910936280c2d089531a4623c4489860b0e9217b429b80cf017e08fc40c8df51aad387e32c822f1a4536b670f853698db1e0c3e78dad12bd))))) (q (q (q (ReplayFast.packedGroup 6 0x34dc0a58c450e9d1c2e48788a31c362f422d9c8b713a6289c1e5876f1556399a2a4c3570bd202444a68953116e274c51389fb12260f2c3b78aab0a423b5c10b8f2e80731e0c0488bcf0f9e2a142d985af0db61c2c19590551056126441b8f23047a00e42a484c891170d54451894d1e7a36a4587822f1f4d219642b88011c562e2c3e040cf92d20de40678853930e19ae0768b8e859f1da462b42cd89c63452130c0e904c20e4a067c7cb019e1da43b6897b12d221fc4c78cf312f9054e422806d10aa222c829826d043221ea067c97b20c2319c4be80cf1326054c7ff808b132241b41fa897f06ba102c4bb840d12da42dc2ea88bd033e231485a847708ea072418f884900da2414497888b059a259445a88bf0b3d0b363e787d10dc21334336866b0b6a2c2428c8fc8833f0d744e688b7144e322458487cf060619b42cf86e1111a24ba0a9cfff0116264483683f512fe0d742058977081a25b485b88bd08c226342f482cd0caa126c46388b112be11dc23a8b051556067c6fa885320a627ec4878b6b059e183a067c0cf12fe319c4be835d0f0625a44bd808b13223ffc2ea88bd20c214c40a9898f10ca28a432f89d1143640e44c6869f1e722a7c6d18325063e42644a68877118e22dc682486586ba1e0c45e808b210a280c0e481d9129a25644e688b7144e233c6448b090f9e2c7c17b8c7c82a7033c4bf8c6712fa0d744b4897b0116264445e906102a628a443290cd1436263433089d090cb022c2988ad482a71e0c4b488bd210a280c65b81c7129a0da450d89cd196a00fc5fd8b04819f319c4be897b20c20f1c4b48d990c5635443c18fff0baa22f404590850b42280c0e481d9129a25644a98a27119e21cc47887cf0fa22c7c17c884500da21044808865125a1b84266866b0b6a146449e83611a5e054c0678537002a06126ccc36712d2263c65b8d519cbe25b2665d0cf217932de3c18969011622f42989085140607240ec894d12b2289c4678aab163e26a456ad0cd15a931fe34e860a98cf25a47fb897a95ab40e44c6477d8efa09e41de4a99937e25f24b9c77d1cd5152e33e822b0c01119e4b6840d01dd022e2ba808a82eb0474353408b811605d4045876d12fa25a404587690f9621fc679898e82eb02444bd408b8e022224855854b08ce022c46288c7116e289c4d6896912da2b540ba897a8117119c2a5808b1ffe175438090ab111222f44214971944e273423a8477065623d64b78876908725b44cd884312fa25fc0b98f7d08ea405c03f88f49087103c23a847712e625c4195832306ba1e3c43b884318cd119e2a5808b0e0242ac4448fff117a1f2c235897d12d225b40fa83fb02e6119c4bb899b118e26b41aa83fb0f363cf41bf8239016e263481f8eee88cf0fec233496f833a067c410c7470741119e23382e30f1b4084824470986ba1e3c5828ccd0b3e32dc4458821079a029408545b1939a22dc5138df5110e330c2cfc35d0f1e3dfc644454b8b62022c85588bd12fa25fc1ae878f0a96231446389cd116e289c4368c89160a0f2c1e68ccd19861f3c10b80a50cda05341368885110e223c40a88d11bea0aa4026859f019e061a2a5c5b1011625f438090ab111222f44ce847508ee0b1c2a5897b081605ca2d8c5b1118e26b404588bd12fa4114380888912f60fd40b946d5944e27340d381a315320e82265c4cb0d36013c15582d48b6342ac45e896f133611d423b854b83920c8c19580d101163ffc2ea87012156222445e897d12ee0d546a889bf1bea210442488a3115222b44298887120a273451389c120a6317c2d887090fa61f3c3c6854b0b6916c6513854f131e09b455b821104322634665878d0e9d0d7e2d881ab07420e943a3835f0f9e322c36a8fac894312843498dac92df1c048558889117a11d4193896f02e5153e4e686d70a9e322a0b9c96920c625ea045d0ab12d205cc0458c7f118a231c45b8a27135a36640bac8bd20f625fc3c7835713c22c4c3e883cb079a034c10981749b331c04444896d1eba25ea55bc65d156d31fe45e90ab18fe022c0b98fff0baa11d4195832311e9319e633897291eb11dc47a897e98ff05cc4b490ab117a11d41938a2898cf1e3c0d087d094533cd44bb408b92d205cc38090ab11123ffc45e808a91cf2fb403a408b8f3625b47ae81f507f625ec473897720de0c9c4cd80b7118e232c0cc8193207e26b448888e302b2022c4c786d71d422ed4514898d0ca20df4716822f1b31022e3be82791e7601040458aa7052626341178c7e976b1b5c5da871091eb21dc0d0878f06ae1f44421cc4b1a0905d60d38c6682e725a438088bd11ea05cc46389ad12fe3fdc7b9897a82e71c0444488f5117a42ac23a832708ee072403f8fff0baa25fc4bb878f1b1e25ec1ab80d11c0e0dfc4c788a311561df413c88b7144e0f343e78175029a05cc36987070e1636e450e8843094226320d0c47708ea01fc0d04c2d8eda30b27a4c31f1e9137961e08de493fb0efc4fe401b8186006a81bc247206d3bd60488ef49f031dfc7c04835877e20d20dcc77d03713cee1b68f3a914b0f144524fd78ef23f5a857c4ed0f9130b63bd8c2c9bcb220c6f249fd812227f2166c655059918260488608a0770fdc857401b893e006a316c0910c5931261fd8c48a06f0dbc81b4eed86de3bb26d5c7691b5518f63be863c906b) (ReplayFast.packedGroup 6 0x30a400547c388a6114458c89ff00ea01045e9814287630b0c4b4806b019e25ec3e5846b15ca12cc25d8ec5131e262430181a1132605f44bf83b10a92228c5e880b70bdf359c28c45499536168c6e583570f06024445b8a27079a0f2c5e787cf19162aac0bc866d1c7630445e88a5921690ec6067897b06ae25a43c180910f9611ac572894d12b222dc51388cf115a1f3c64586d3132219841e683cb17a205c414f80b708f20c741d8827504e214d64ff8b2721450ec61d9831b0536045457b417d878e05f2161c1a113261e0c067897b01222634161897d132e0d5479e8be1114626cc2c885a3139a289c46489530c9a353c5e787cf08ee388418181ab03b3076452142c392d201ac067897b0f9611ac57284b313120e644c681a113260b0c1d88b0f153e3ca44bb8137068219542d9897f08a6114458689ff00ea2b64020850f0fe2002c0118144876325a403580cf12f6024425984bb13120e644c681a113261e0c4a68953144e235448987cf0da60ec44bf8549131e04dc13c86491322194401c43b192d201ac3e5846b15ca12cc4c9845308a227fc03a8ad90082050c0a283b1075a03ac575800b214a17f480344b39a6a1dfc08c901109790b0e1cc898d0342264c067897b12d21f2c2358ae500d614d45878a9f1e5225dc09b82c30bd2195425e8d35131216cc4bf84b30bde2c3413a890f13fe183c56c849500161ece07585428a6b25a41cc898d0342264c3c180cf12f602440358531129a289c5e787cf0b4e1b4c29a85450bde25fc2a4898f219609e470845498caa15222f7c0cf12d201ac298897b0122264c0d08a27179e169c29a89d3131a0f1c1b68e01131e42943b78265096514d64c48ed31c39068620d842312fe25a4214897d06da033c4bd89930f9611ac572806b034207945038519016e03ac1c2800b13662a0c5868953026a25dc55d8e690cc2264228cd09d07031d5429e41e592d210a44be842312fe106c4c987cb08d62b94035817d83ca05f40f28e3d0766096485341e584e2091c71e41a18836108c4bf842912fa0db44b48e0113261f2c2358ae500d6429458684b302fb09d44ff8ad90f66002a0a9ce29097902fe016800a80d702fc4c9806b130e022c4c887cb08d625a457288010d66272433090c717b612bc26985090e5e07946c0407f8122231c458895f163e11dc326807f05ee23d205fc0cf12f601ac4c3808b132202443e5846b12d22b942ea81a1045e02fc3a4817d0bde263c0a9868316e502fe3c180cf12f601ac4c3808b1322024405f87cb08d625a457285d5070225f421483550cc2146429a85ef10ea263c4af8ce1185914d61aa87830122145c82c88a3129a374a28cc06b130e022c4c880cf12f602443e5846b12d22b942ea81a1070225f4330822f131214642f7898f02a617d47d24381930e022c4c887cb08d625a457281370c5612f419790c113110686067897b130e1f2c235896915ca17540be8783012202fc21483551e7a158445189b3139a289c464864d0fa21f3c18181a082fb261c04589910f9611ac4b48ae512fa04dc3158c6680d7033c4bd87cb08d625a45728987011626440be880100d6263c32f898d070208e44bb86bb155e26ac28785090dce1bbc03a84d713fe16f42ef438192d2033c4bd80910f9611ac572898701162644035813712fa10a40be8801131e197c05f8c4511462734513864d04ca0e042f3874321521dec32386d30dde1f5c4ff85a70bbd0e06067897b12d202443e5846b15ca261c05f808b132205f462288a3139a01ac09b897d1a9e03f4214864d04ca22a44e08a2706aa263424d8801131e197c3088683065e26243bd8df9070227ec3c087c08703145c3a289510b4e16e42e087d709ae2c643698f12865f159c4c3417d930e022c4c8806b131a033c4bd8091017e25a44c9813712fa05f40a98605065d054e1aa84290f06024405f8b0f1e82368c4a6895300fe2734513864d1a9e25bc17b8152865f261c035899312d2033c4bd80910116264409b897d017e1e0c4c7856713121dec4fe853482fb1e0c045809108520d5479e8be1114626cc2c7859d139a289c46489530c9a1f3c58f8e2105ee236209bc98f219605f413c832f1b4a04dc7e2432f931e197c0be8da5027e00fc08c811109762b1c00541e590021bbc4ff85e480d726341c0899318fa25f43e580cf12f625a44c3862b0bd211ac57284bd2192126c2b38f311312033c4bd823912ee08d411e80910f9611ac4b48ae5130e022c4c88429017e17543e188a3118a26fc83d847508ee034440c807f10f22284197806b03c91f0e35d8429019e25ec04887cb08d625a45728801139a289c6a780fd0ab6169c3e8878f0f8625fa1c0c98718fa25f4067897b01221f2c235896915ca17542f785191312147428d851706aa10a43c1898d0bd202fc82c8655093642c486688a31e621a2c1c08f9898fb261c4b4862b0f9611ac5728c67897a430a622c80116260e144bf80b701a225b40fa8f57207e38aa615c6d71ed61e0c211835719861dac6d58965129a22fc587868718120f341e586970afe085c17d8c2a97f7149c595854301d6002c56ac8f909ad28a63ad87a30f4a2cac29d4a23816e215a4e8c99b106f296479e470b9446236a2d9c7830a922c3c34e8e21153e0d5c2f480911b96236c44385b3121e3b5c385823510fa)) (q (ReplayFast.packedGroup 6 0x2442598271131212ec1168ec5056e263c4ff86d70cae12dc3b58931176a1c5c38883d509f213f434484cb150509ae01c896900d609ec2fc81a1045e106c214897d096609c45a88989045a432c25b865704d505f60be897f0846033c4bd899300d600e44b480910f9611ac57285d5076209ec2fc81e512fa265c2a7898f0cba222c7fa8a27161e368c66685b11dc1153e067897b132605f44b4806b00720ec413d85f903ca25f44cb897f0a62256c32b80b7185614f425b8ed283cb033c4bd897f06ae108c0d0822f0f9611ac6988271045a3bb414f8551219505f601c81e513261e0c067897b034208bc4b4806b04f617e41b9817d12fa265c59f897717ae0ac44c7822d191609944b288b50c9905f64b4806b0f9611ac572803904f6281c0f2899309662c3425d89771d8a2cfc43c817c83cb264c23587010f96202c4b48ae500d6106c21481e512fa0db4700898f0bc625dc586827b87620866503800a807306841178969019e25ec048846b00d6263411c823d046a25dc01c8a0704323f844b6827b12fe108c2a7897d132e32744b28cc3199a1ecc4e688b7160a1c243dec59f020e33523d9c8a3118a41da2a7c97f0f1e1f2c2598989097623bc4c790cb04f23f1408a87c3000e00fc74d8d97052601d4186900684f71e6c7bb42198d8a1ac481584d68073033c4bd81a1131a08e44bb86590e0225a43e5846b15ca01ac2ea89931e520b3c587898f129a254c51388d5122608644be84b31d0626244bf8423007108664ac88ad119e0244214899720ee3b820d0c219019e25ec13d897d06aa265c214896900d61f2c2358ae50342281c1d8800b048e36d44c8854f12ee2adc36085ef131e3f844bf8cc312da1e3c4b288cf115a22fc23b8ebb070917be3cd8d868a9f0684067897b0f9611ac4b48ae500d6281c1d8800b048e36d44c8827b12fa0c9c7904219819e25ec13d897d06aa10a44b4806b0f9611ac57281a1140e263410c899110ca41b416180e701d63cf43ad879b0f7a002c451853b12fe104412188b7179a0d04584829f05d50866067897b04f625f44cb8429034202443e5846b12d22b942ea8659043225fc5898fb7114626cc51388c9199a16c4421421983421e6c067897b04f625f44cb842901221f2c235896915ca175479e88a3115226cc4e68a27138223243268b1f202e266c23b8971065625dc0e48df510920fe444389050f8e153c341826d04321832168c5490f3617ba13dc96900d6033c4bd87cb08d62b940d08a070966262425d827b07623b14698800b131e09c412385f9096e36d41168991053e195c13582d112fe0d5c2a8cec319850b460d080cf12f602443e5846b12d22b9413d806b140e0ec400582471b6a2644259898909763b144c784b70cae34c413885f9045a09ac3b58931112e1b5c14f820f0f362c3415b897713fe0d4419382d305a22ed46e787170d361a241ea896d09f22a0c02684cb8bba03f469b85a711ee1542135c6d704e2083c4b4839900d6033c4bd80910f9611ac572841b084610b42158519150625fc0738115026a04cc58682b712da0a4c4bb8075063a026403b85dd193e21042d38887111e09ac31b8d93123a225c4b084cb1b121f3213dc1a100d625a406787cb08d61ecc13d89908f672b94503886520da0b0c07380eb0eb21d443cd800b082209c41218eec84f706843d9898d12d201ac3e5846b15ca12cc25d8989140e09ec4bf878f11de263c86582791f8a04543e18007007e03ac7c68d97028a1d8c32789ff063238023e1c00b179217f423283190c9d09ee4b4806b0f9611ac572836d04f61464229845113fe239a13dc36d131a19640d087b3019e25ec4b4806b01221f2c2358ae5096612ec50380eb001609c458689770d2a0c9c64a898f219617f482d827b0c9e3a1c29381330da6174c65885dd0e8613e473047b3931a25a403580cf12f61f2c2358ae5140e106c211897f0f360db41618e010a3226444c780eb192a002c58689768bdf281c1d8800b10ca41b42a480e708221e5c3cc8ad48a93200466f43b1895a1eca161c80103b334f43e085271c550686067897b00d61f2c235896915ca17540d081d912da04f44be89971e7a26b403f413d95ca039c2a18ad71a8607d45c4813d213a051408883ad007e01040058f3b1dda091c1218bcd217d07660d089930f06033c4bd8091058625f44cb83551e7a2f8445189b30b22168c4e68a271192254c3268d4f179e1f3c23b8b0f060606ac33381d8858701ac16186030342264c3c180cf12f625a43e584b3131212ec762898f07621f0c50385ef114225fc5898549114522862358ae508a611444ff80750082050c0a283ad016e03ac652800b063a40ba2f7c46b15ca281c2f780b701d63294005831d04e2091c7b48a828f8725344ac8a27119e22b455584771a2e37d21d8c2c312d201ac067897b012212cc25d8ec5131e262430181a113261e0c1d887c3161e1ec46e584e3140e21e44bf83570a92228c1c180b7017a03340bc853d174a0f3428b8fc890f325a44c987cb08d62b94035845308a227fc03a8041028605141d680eb15d6002c123909e8f8725a43c180cf12f61f2c2358ae500d625344ac88b7144e233c4568c8b132219843e1897f06ae0f345e88147016e05c423c831d10f239d414a8d31048e4094005487984ea09c41d689ff164e) (ReplayFast.packedGroup 6 0x4ae6ea88c5195625b203fc5d5132626343c1803900fe25f41e184290eda05ec4bd87b306aa26242ba8ed320b2228c4628f3d137e38cc23a823d046a04ac0e681df1bae36fa0bdc03912fa0f0c2ea8993131a0d9c0bd8977049e0fc421589870f7a0e5407a80e11b46002c3418ac306823ca2215c97d085200e41e190c5132505ee1b3876d085200e41e18783153e285459f8f39129a07540e681df063e289c4b6806d108a2f3c3e783f3125a24040bd8fab0dc213342da417b953e254c489869f219a3b444c3822f13ed01fe4c6899300721f2c2a6897b10f21dfc03f853512da10ac4c787cd130e10b40bd8976885b0f1454f82391e72256418f85e3119e0734719442b807214d44b685450bd21954421897705c615d44c38ed3033d01fe4c688790a9a25ec048836d132600e420d870b12ee01fc4c782790efa2f5c07e811d00160944215896d07ee21945a788891f3e261a215c00d00721c2c4bb842b085a0f140ea80c50aea261c2d982350a32231c42d847b026200dc2fb89a913661a447c245b380720f1406788a513220c7432f8f9480ff00e44c9898d0a9a25ec3858977083621e43bf85450baa18ac25e87cd130e3b4c2af80fd023a01fc4b682e31fa2219203fc09118ae1c2c215842d078a075406285b3018a07541e2807f141921e6801803890cb0fdc1b68c191dee135a29ac5350965210e11c806a906f002c06f8e8e8e1710ac21683c5153e08e44ac85e3119e22b423d8dc119d115364c98783007204a42a6870b0a8a20dc4c38ed31baa14f46a5896d01ea03844bb81d50016268c34f8a9f1aae09c454489531322194432f898f1226362c2f48da0906f1dfc754836d0072022c4c8880b131e1da486688bd2189202e4b982790cbe047482189a31c6d1c2e1b6839913261e0c01c81290f96262443f84bb1a9625dc34f8a9f129a254c4e98a2712262f3c3e785af0da61c2c4c790cb04f2326473c86488e1717a432a8aab0ede3b4436e860b04661264385454d883615344c48b490f9a261c76980f50a791f362ba80388f870fcc4fb47bd92ee071c0ea896d2122332c711474594521d123d9c4291bc91e9e35a861e859b1d34166476b8f4a2caa3a6c3c503aa031465042cd86ae108c1e280910f06231446388b7144e26b44a783cd179e27845878a9b034e160405d82cc8e8b1494591894b1fb51ca63b68af88e1310a41e2883716c118be0628a948c5b0f140ea80c51e6d13de28684f68bef0f14216842b1b7d178e54f832512b220ac4568dc08b671464463885b08f604c42d8c0371351146611a823d047214622a7c6bd0e7115362b780388a6b08d411e8239078a07540628477118e14664d6894f06fe2c3c7108dcb06b621f2167c32b0a0a36ba067c6910cb22c3c7968fca80ff19542f4806b059e10ac2168783078a00d401b89a9193e22946e080cf00fe3cca259c3c503aa0314559847685a3289c4e6878f1ad22c12135cbcd0a8506867c68a2a833f14f47c680df001505f61f98b8682f7149429e8d8b1f1a037c00584b11a620b8c3d3407f8d3a01fa067c0911b8225146b8407f8e9a3f2c5f0868b0afa2372035c69f1c2d00e63e5846b019e25a4572806b034200e44c8807f05a221940b880eb100208bc4bd898d058608e43ad87970f3225dc29d84d706822e0429a82ad13fd01fe4c980391322068411789690f9611ac572806b00fe198413d85f90c421a0c587894d139a05ec14a87290e562c640f685e482f7033c4bd826504e2317c4be413d8bee3bf203fc9930f06033c4bd8039034225a404887cb08d62b9403585310baa26340be897f084604f44be899700fe2734513819f160a2f3c2a680fd0b4e2624769895080ff0d5c2118235047a1e0c04888a3118a25344f08477161e1ec4302817b00fe213c0f2c0a310e904f60be897f084626344c98039132225a4067897b0f9611ac0358399096604f409b898912da19542d9417d819e25ec0d0898d047225dc03587cb08d625a4572817d03ca09ac4c7896900d62f5c0b880391322197c067897d132e264c3c1897b15ae14f43aa85250976320a135c0cf12d225ec3e5846b15ca01ac0d0822f131a08e44bb803913220d040f2897d132e05f44c985d50bd209ac28b8519000e0ac429a854e8aa309944e6864c8a9f14ec0354535979a12c427882ea8a33033c4bd87cb08d625a457285d5132605f403581a1131a08e44bb81e512fa265c2f4826b0a2e132e0b8853c84d70d543c180910c5a24f443a88a3118a01fc4df817b08ed079658681710a6a0e04754417d819e25ec0d0898d047225dc4b487cb08d62b94035841b085225f4586836d0a3205c606d902c807325a4067897b00d600e40be83b104f617e4135897f03ca108c3c7835712fa265c2658ab70d82263c7f08cc312da259446788ad117e11dc1e68171137d132e067806b12f600e44b4809104f60ec42fc826b03ca25f44cb897f0846083c38081a112ee267411b8327118a28444e688b7144e1c245828ccd0f7909ae01c896900d6033c4bd87cb08d62b940be827b0bf21c040d0822f0bde0dcc4bb8237064e09ac265897d132e23a413286d1045a0adc37e854f131e197482f8e948a9f2c7c46289cd1a9e232c4718a2701221b5c32b876b19161f4c38b862f0e8a06ac27e850520a1132e2f7897704f60dcc3cd85f9041e))) (q (q (ReplayFast.packedGroup 6 0xe47c78055007200541fd896d03aa0fe44bb879b10f21534292808b12f60f140948ae30a923e3407b80a713220dd44a8832702a6169c23d877f0ef623144be898f144e10a45794055811625ec01c801507f625b41fc89770f3615344c6805513220b0c7c7408b8072022c7c7417b98922032045c01510f2151401c812902f641b44c8808b130e3b4c0d0853b08c232bc59685f916563e042dc88c30a6b28644a8446182f6005483689910116261c43c85451da606842308471956a25da230c8790a8a00540bd906d1322022c76989871baa25b429d8e2f09e21f1c3cd897f084600e42388b6d1196238c4638911118a22dc26c898d0cb212540d0820f064e1a5430987190476141425a857882f70054206896d07ea25fc72288790a8a00e429a817b16da231423089871da62b8c0d08b2d071217e47c0876512fa1d9c16844618a6a0054045846082f700541fa887900721f2c23583c312fa05ec3bf9037130e296c7494535802a10344b68e4510f200e4094846b131a14d45b688c5144e15342928e2f034214ec26c84eb092a13c42d78991100234ec55685db012a169c80487348b5f083c00a840d12da0fd44bf8e4500722db446588e3118e24444628a27116e102c4bb88790f9611ac32c8695064e324438c8613131e141411d8be50af3406c168897c8a9b3a1401c4535802a0fd443c8545007204a43e5846b078625f40bd877f130e3b4c749838d034209c45f28f4315121d6416186628a332cb4668446188c22642271c2392051132621184c8899b13341ab878f084600e41e280150e9a25b4207897704723edc58981cd03be228c45489b3116e289c4e088c907961f3c23a82a505420b2c0368ed118f513362118039078a00543a6896d081e25dc264c23918a2266a25ccebd05e912d61b28a2488e30f0c512836512f90f4e07982cd032605644d14175a0b605d21afc67507c909365138ce112a105d6510807f86ea002a02ac3270472229200ac039132605d44be83c3085221e42a2801512f615d44c38ed306aa1db429e9059016e402a00ac17512fa10a44c987830eda01fc01c83c310f212d44bb83d3130e15147698471118a289c3e78bcf1192235442e88c7129e27344668603161e302433384e30af6133c40988db11a21b6c1af8c8b0e0e422c38187051072234c664898f006e20fc25c877b049a132400a805487a7264c01c8e1f07a625b43308d1913d2102406e876116ed12d643c854502ea25f421480390786264c03f87cd130e3b4c25a897b167e264433083550eda10a482c888a896b05d44be842913261db403f8039078621e42a287cd130e3b4c23888c5144e2f3c2d388c7129e095c0948b3f161e264434186610c422dcc3148a97027a1d6425e8b2b0ac628642c54471807211dc0ea8dd512d911960798e23081233ec50d42cd86ce1f0a0bac07f007211c443c8545096a25ec1e282cd12ee094c2ba89871da613344b6817512fe0d5c0cf853d04e20dbc2fc80b7045a0dfc14f8a53114505d601c807f059a25dc2ba8987099a25b443c82e31d7a05d400584ad0a850b364c984b512f600e41e2807f10f21dfc2a28471167e264433087cd130e3b4c266896d1cde34c4166846512fd0b3601c83c5167e264433080910a8a0b341ab8cd316c238cc23a81df063e4264422895f033e24045e782470b6a04f42bc8fda899b264c25a897b00720f1403f88790efe11c43a6905712fe262c1b68152896b264c03f887908e20d9412b83930f9611ac3bf838f206e03744b68039099a387c25a44cd82f612d652d898688e301fc01c842312fe0db443c877f0f9a261c232c1531f1d10b62c682ac849b00e40ea852500fe264c58786831b16068429e8495049a02dc328813101fa28cc4a884b5097a169c2648d0b0fa61c144c8442b961e30246f784e311b90bd617183f70332433c81842ad8d461a3c47041538a4a362c0a9874482fb0db40be407f807201fc7c7412b90ca033e17180631f3e20da03fc98d132600e42ea807f12fe108c3e68987055a033c4bd82f512fa1db41ae842b172a262476982d1025510ae21187831162273445988b9129e23144b083cd1c422c3c6048cab179e16047cb42f58072264c4c6807f12fe0ab4067897b0f9a261c09487cb08d6119443c40cf88461e0c04882cd06ae10b47be8cd308ea077c17a8691019e0c8c587823d046a37c44ac42f593520be417a8ec30f9d0ab603f87cd130e00e409487cb08d60f0c1e2897d12f6119443f8993131a11ac01c812900fe25fc21187cd130e0f0c4be83c512f61f2c23282ad12ee1a7c54f895312260d94512841501e639f42a08495072608bc308874b04aa12c426c89a3013a256444e894d144e22dc4c4842b03aa07340ef8471179e0b4c2d78e4688cb0d94512877f0a4a3a4c6ea80f501c210545a4800b04e23a1c2328de31f3910ae4c6807f12fe1f344c38039078a25ec1e1897d06ca28944c984230f0604a42358989055a25dc20a869f153e355c079894d12b2254c73e8393144e233c4898541045e09545e787cf08f2125425886111da216bc26c85eb1a050ab64c487cb055a0c741a08a8513210ab61b2824f072603d4070800b134e09c43a98293045a010c156806f08ca325c541417b8116264401c87cb078a22f44bd876910fe0d944c7897304f2197c405811d1a8d) (ReplayFast.packedGroup 6 0x22dc1e6814707960a8415182a50aea3b4c463894f1196261c1f989910d320c9c3db8e7f0b2e163467283a118f2236c52180ff103200dc023808487e7095c0798661027a39bc4e48a1b0eca17e42fa800b131e293c3b889bc859b03cc23583f306ce0b344d181591fbe293a31fc69f07a708e4768418b974208c44d2404b92fa262c4c98977009625fc1ae841d0aea256c5a2899103160e845ca83a50ee22624132863f131d062e3c488b1139a22e44a788c513d5012e2ba897d1316256c4c98977130e012c0e387cb07a625ec048835512ba3c7c444869912de1094674888703162634479823913e6228c45489cd11360e8c7ba82d28317106c2ba89871316062c2ba89870f4204a44e8898f0cba17d473789df048e09cc75549df80162afc50f49d18c5615d44c3898b133b15bc25e8d2d131125764c589770aea256c0e3898707a625ec4c9899d132227444b7418b8eaa25740c549d18f42262c20d8aed200526965d082371b7d25be4b7899a933b071c2ba898713160f4c4bd87a112b626944ce898c934b0d54048869f047227cc7e588a3115219544e689c1131e0e843ba841b134926764c58575130e071c1e9897b06aa267445089058eee400a450c7a1120a1ecc4508af087a70fcc1e949c98eb21d6c3cf8da70c4126963f586ed1da2263a0c5c7550a7a14ec0cf818b05762caa3d9c7eb1c821ecc374834d1ffa2df24cec65f0cc2263c4c6869f047227cc4e18ed08d1f08e473b404b809609f64bf8575130e25f44c5841d06ba256c23b8971118a25ec4e680f3172a04be769853c80971e842ba898712ee25f44c9898b12b609f4193869908f6231c4658899135a253c4ce87b712f625c479e87af137e1a1c2128427046208dc3c3812f017636fc4db84dd0096021213ec5751316256c4c387a10f9609f44bd8971083615bc347499d87e60d9c166822f13460b4c0ac8a7292e311dc4b7c9cf11d9256e07e810313123b4c534427d8f961e841f980f3059a09f44d18af102b2256a22dc23d1bf50ef63bc827508b60ef2162c2c512de1faa162c0611e220b124b7c061058a0c4c173495d8b7638224adc1970112064a0aac2e31aa60f7c1f0800b055e05546178f06926314ac2e2855c920b1fec3f487ed0de21f0c57848f7918a231c4e6894f07421d1c457482d905a11da409c81308ed23d610983ca8aa71de41b282790aa62a8c6c78e0117de16fc5b88e050d96142c2ed45538de617ec58b90010fd2154c80346018ef21f145518d650d5238ac29585c50b161fb41eb87d500120dc43008cec91df1de45f787b291d31c7c2ed48e78ef234ac22a8f8a89cf061c27387b48ac72bbc2df87770c820c6467f8fcf1782239c22f81bf097a31d42b148e797821ddc2df8cff15de135c295858b07ae1f1246cc5090dda197c78987ef1502178246ac3fb0f89234e11c8b66919b1ddc57785bf18a606d4320831908bd22f60da845e89931e2426448a59be6117a450c7e7135d225e22a83b4911f277c3d7488b86ca2692077c0ef12d922264bb83271e3d21e63628aa290b72aa435f8ab8908b1fdc2e64843931641b44c8483f80b20baa41bc5950301153e0e681df1b050d1e28683470a9d204e78d88c6901b254c6de47d389ae13645214335866a1cd23e6cf2512ed1f0e0f489d88f7b39dc4c647b38ff61fb43f585c31f751d9e00a89948e9b0954689403d86ca2d247ec825500791c2e2ea8f1f13221fb43f58e410b861c2a3a2c11d15f51c2e37886e903d201d426b805d170916be2c28a4884fb0d9c1f983e102aa0f7c77b816f131616bc15b82bb09ae07a413e80748e13093c1ca4707903201dc41545e38b3a178a382cbdd0fd51c0e1e1897c8db7262c4c4877718391a3e78f8aed1311199e03a85f782aa25b22d7c3670b6615e42d78c6d12d9178e35187b68b670fcc4b645afa12a0e522bcc7a1132915363c390ac8a3333f4307436386c60a8c584426f84de08b21afc7a306bd138e2799096899b35fc31044c986ae35c44f044b388a2034c230c2370709114640c894504620df2214c39f074209a41338b9e884708e44e842f597ae263a161c40d09690936193908c844b04ac17184511d7a07a417a417b84e2002a045c0c5137d01566f68a6305a500e63af85fd0341005601c8f8f002a153402a822512ee14642a6805510f22b8c05b85250a76022c4bd817b12fe0d5c3c7842300720f145e6874d06fe32844b688a3038e2ba40ca4225802a153402a906d132221e4045897b02f625fc211852500720f14048899b09920c9c462898d14220b445968429131d05ee3e5846b007204a400a8879011601542a6824d02f625dc3cd8d1082f700e4094801510f2022c02a854d049a1e6c3e5846b1dba022c4bd82c7007204a400a887900aa1534126898b03c20f143e5846b131a08e4384897d044a106c27184b30b4e25b40bd8f90844b14941b6877f14421e6c1ef822b0cfa08946cb83bc849b1e6c2928ae30f8e14ec7c684f11c5e38b42dc895d1f0e03da02ac0391f1e01544bf878f084621e42a68525002a00e4045897b078a02440948ae31f1a0b0c4bb840f12da03dc65580a7049a2312161c0150586153443c8b2d0a92264402a897f0846149401c808b12f60f14048832713362844462898f05a210a67f1897c8587022c4bd805512fe0244266898c80ab)) (q (ReplayFast.packedGroup 6 0x1f2c23589911e3e166c01e897b018a3c6c40988c708f60c9418f82ab087a069462e886f10e226cc4ab8b0285572a6c4f289e0807b1de425a8365082a39ec7ec8455069a0ed45a8803d050a296c1c94205932615d44c3852512da07544bb877908d604a415583270d3211ec463894f0f6e166c4c585bf0bb615742ef811f012e0812155c57513223e3c0fcc54502fa0b3425e415f82be011c4bb896d03f23e3c1938575130e1e5409487f70f8a0aac1fa8fcd20050b56123829485571fdc4be879508d625fc4668ba3131107e64b6857713221fd42ba898712fa1e54235898b1086256c3e085631c56262429385bb0b1607e44bf83d711d21fba0fcc77303aa10741ae8a3a83b303f454a415f808e25dc4be896d1326057c4c681d90d3e07542ba8327168a11ec51c88c70b36168c2c88899129e262c7108e7f12b6238447b8895084a109c424804905b20b5411982aa83b315dc4c887cb08d6262c78f81f903b2263c37689af059a12ec3768775162a2f1c3248af10eb2355445242cd8dda1dd42df873f19fe236426b42c3851a41920ecc62b0aea07644c541f98aea262c4c8865f03b312f42b7817d93123b4c701415f92ee011c4b681d5132625f4235817d12f6106406289bf136623240ec8b6302bd076606289bf136623241f982cd19b1057e4c88661018a26fc45189cd06aa02440ea87cb0aea262c78f895b177e3a9c1d083a3006225fc20d82650f421ecc14d829912562c6412c824702be002a0bec97712da264c0ec869902f907664bb81d512fa15d44c3817d064e11ec463894f0f6e166c4c5895b00aa10744bf83670ade26243bb815282fb15dc2ba898704ae2644330813d03b205f44c541d98eb23f9a0bec90503b205f44c741d997c63f3c25d417d8aea261c315899c80ab11dc46288c7139a253c73f88210f5d011e023897702fa07e44c680550d061a5455187f5132101562ba8987058625ec0fc898d05fa262c11c805512fe2c4c4d988c91f6226443ca87f503b10c062938d3c80ab0fec7f5893913220a7c193805485fb08e43ca877902de1f2c3fb87c111aa1a0c4bf8b13115226cc44d89c111c6232417e8991064e394416c82d3131e0a941508301039a077c424892f0dca1964309871309b6127c028430188e6106c3f58e4109c21be426b81e918710bf63fb879511de38ac03885bb0f8507e62ba89871f1e240c3ca87790fee1f044b78e2d0d5a12ec2dd8e411d8a35dc320417d92ee011c4c9817d12f607e44c6869f04720bf43c087a1060225fa17ec04703f226342bb8977132605f44bd82390d3e0bf44bf878906032c2c58942fd93260f1c4bb817d12f608e434f83990f960c0417e88a91366226c46482d308f6153c23a42fd84721a7c70a8dc112b2233c44e847b08ea0b4c17e8ce8860311544c589770ef21f2c44483270fd6264437888e703d234ea0fcc04712ee264c0be897b0aea261c0fc87590eb61e043d0879f0f3a25fc5958541016e3af44f0824713663e8431341f9808e25dc4c9817d12f615d44c381f90602264475a86611cde34c43bc85251fc61d944a584bd0bf2002c75e8e910a861714595441391b61e1c6e3418b928a062a02ec6611cde34c43bc85251fc61d944a584bd0bf2002c02e8e9086031a641938fb11672231c3a38787135a253c1bf80c9104501762e28fbd09ae2cac35a805d09ed07e64bb899302fa25ec3e581f91e3e222434c830112fe1e241ab870a8603264c34c8575130e262c4b7817d12f605bc3e583c7060211d446388cb113226b44a788e30f5e1edc34387470f0e0dfc1be88dd019202ec11884dd09ca206438a82d511220bfc1554301878e1a644bd8091073205bc20981cd03be10f41828301131212ec762898f0cae12dc48c871088271a642ba8a3908f622844638305113226b44a787af0d0e1d1c3c3837f06fa237406480bb0462139440c8cdb05a907e64c58977132605f44bd846b0a9225fc209878906ae07e44c88699064e1c2e3d7894d12b222dc46788ad1a0a11ec4cd89e11626077c20f80c9113d07e63bc87cb0e0223bc330870b03f226bc3f389d892df1de429285bf1fc612f45074549931625dc4c9817d12f602443bc845515da1fac4c486d30a92264434c832709763b144c78657096e1c4469289350e86247431848a1947211ec46388cb129e238c3d786870e2a1e1c26e88dc8a931984450417d8aea261c3bc817d06ca03cc4bf83931cfa1e244d18257131a1a7c4b787590a9217a44c78e0104f21f945b8900692df15d44c387790eca179c2a4c98d045e396c2a04047808e25dc2a48f8e92bb08e479e49038f2a3efa2a4c97d0f2a11ac3fb8f91195223344bf897b1312107448188b1139a26b445c88c506ba10743ca8575130e1fdc3e0895b1d4e3cf406480bb046208e440c898d0a9238b44c885270b76162c193814708e60f241508ce8904737bc3d787b70e8e165c46d818b86fe02ec228404b84222042023c04b03c225dc4be8993008e25ec048835507e60c9418f8c35059a0e8423b8101118e26b40c543f383c237b446389ad129e2e844df8def046208dc05d88191046371c3c382ad136e165c51c42cd884e1094192883113ca062a023c575130e07842ea8129059a25fc20e878908ee231c4a78047153a2632023c41d06ba078423b88c5139a2e544c487770f12) (q (ReplayFast.packedGroup 6 0x8ac52d4035874a1e241ae83cd0796052c10b82fb0d0e00d4638403192fa264c02e846b0062262c4078eb5007a0d042ba898700be25ec20e897f0836017403e80c512da0fdc1718d53001609447838b4f0d561c7469f84d680fb1ddc01e834106aa10744bf8575130e26fc45589b310e223244a9847b106201f403d8bb914d603f44b680cf12620fdc1718e4f09ae002c3558f06806300f44c9805d0f96175478f90030aea25f44ad85d50252261c02f897b083a25fc20d85450eee14942df8d2d0db6157450c8031018a25b41fb83e303d100c61aa8091137e2ee445188a9136600c44e689c111920e8c23d8265063a0a6c1498639045e094c4c78e531319017e12783d680bb15d44c3803d0f9605f43bc805d0f2a363c71f87c512f625b41fc80c512fe017c4c58ca3007a05f43bc805d0aea261c02f898b08363ad43bc87950fda1fac29285c50b9604ac358867b0dee19dc03a8765067e34c4103c251107d04ae43c84d680bf1e543e283f90f9638fc43c87c10d62135c29385bb1c82230c3ea80a90a7901760be87790aea261c01e899308e625ec02e899100be04ac0e381d5039a077c0f0896d13160bf4629897f13121e241ab84b9016e0ef41e681470322016c0318bef1c82190c10343bd897203241ab8789012222ec45b89b3118a253458984750f5e0c8c6ed8dbf0a3e085443d420792fe1e244c887791c821fac3f685c3040e135c0318191169605b41b8877d077a1bea25cc3570f12278415588a3136622dc4648953079a11d47b387ae825700f40be805d00be264c239897b0ef20b1c0aa897f0f4211543f6900308aa15d44c3812b0b7e25b44c584a9818a166c409405f80be071c0f0898b18a6400a02fc05f20050d1e20f842104150b3e1b682af1c860ef210dc3570f120244424884111f620542d285f10a3e15fc77a874f042622fc1e8420b86ae1e2404889e10556209c45189b3065622dc4a9806d0d0e1ebc4498ddb0a3e15fc26483d104360aa202fc993132211cc4bd8779073215d44c3805f12da031410587810f421e7c3ce81f912fd082e20d87cb0fda2bb42d3898b0b363c6c15588c7120e3dc423d85d706461c3421e87b7034a25644398c5c80bf15d44c3852513262644239897b00be1e043d0879f0f3a25fc1ab841f084207e405b80c901761504595898d1e520b3c32c88410e823f2a0fcc9e11366254c7ed88af1319017e2ba89870a4a106c4c8847312f61de423581290fd61fb457685c50b96262c095897f0f12107c210805f016e032405d81f9040f138433d86710dee263c03a805b067e0bac11782530f7907e64bf83570f12264426b806303f201dc03888410df620547f1898d1bbe22ba0fcc075041606445a5816d01660ef202fc9e10556209c4d985970b1a203202ec993025215d401e817d08e625ec02e81d5018a400c0b783410ef211ac0fc898b040e166c155881312fe106c3d0836d0fd61fb47de86e90b8a135c02f850d068e250c04d415586ae1e2423b88c5118e22dc4d6894f07960f344f08b1315361ebc1098669014215fc064887c80bb25b4801803d02fa11cc4bd810d12fe0d5c3c482c70aea07e44c581e100ba11dc46288c7116e26b44a783cb079a27845898a9b0f5e084c33480a101923fba086c45502a901762ba81f9131607844c38525007a0d04380817d08e625ec3bc82c7083605544bf841f021a108402e875d0f3e1e7426b86bd097202dc06480bb0a8212a427583b70e6a0474378800b2086083c38344b986ae209c2d88bb880bb00f40be841b02aa25fc210841f08e625ec1ab857503f2262c0f08701130e0b1c7de8077135237b441388c7019201744d68dbf1bba2632086c03d02fa106c0aa897f083e15d40fc898b03c21514380847312f61de41cc82c701fa06a40868077183e3ef2086c10d135202ec41341558f420db41fb88650d7a0552239c77907e715d44c384b506ca093c204839312da02dc07a80e103aa002c1388a8f16a23a1c07e841b1f3a00c4416813082fb00f40be897d0f2a1f141fc897f083a1f2c71f896d081618b44bd41e983d20bf21ebc41b083a25fc1f88bb7186e296a13ec96d20ea09f217ec2e3097105f6801897d007a05f44bd8f8f0eee15d44ad85bf1dd625c40e385de840b1d643cf879d1e4a2cac313417d8eee264c4be8575130e04a412782fd132205f4794820503aa0f5c4c5859b058a1edc4bf89590f420fc45db88cf14b63d8466c43d78eee15d44ad85bf1dd60152102c2c720ea08144bf831d168105f61eb81d51f1e1ddc2a2857512b605f42df8eeb097a19742fa8ff500a90f5e127896d081227d217ec24f130e14943bb897d068207e44c5820502de0b144bf87a107e20d9c5db876501c2296c11583e5143216bc2ae42c5883a2ef44ee8cd8840b093c163896d20ea1024711875d058a286a01ec03d2005057e59587a6808f09e4802403d808e057c01e8205059b1fdc7c74205808e057c01e8575130e04a41028fcd1f1d0816023815f007a08140948f8f06ca39ec3ca87790b7e1f042a98c9b0c8108163ca87cb0f8a08144dd8aa10c0108163ca8fbd00e21f2c1b2880b0c0100f62ba89870a4a25b40ea897708d6264c01e83270d3211ec46389ad129e08144bd80c51c2508163bc84b50342105422a8b50807b08144c9896d03aa25dc2ba89870732) (ReplayFast.packedGroup 6 0x1bb6376898e8e8318ac4e545fb8bf6263a2fac5f5131d12fe31584be8dff18ac37f46638c56198a25ec62b09791c764d0898e8cb7196c4c747138696304a386c33d091d13be27785148e172454457470787de15242468349150d07662ad841b03b11c163c48f5e8def0c6437f46db8ef21e5422587f90fd91ac63c784dc8d5f116c46d46a787de3c9a1a1c493091a0d0c543434f891a124c1a78a8688c300fc73142d584e20b520fcc091210d062e0fc818b01921182352c7f5154519ee1b58a608cd31e1c2c687ac8c871e3c52246418066207a317c1d3030d18b607a83968c03124c246844917e517c634184950c25178e1e68a090f5d172e59884d68b633c94673442d8f6210b43d745a58d221964305454d9bde178c2a688da8b2316145bf456384b23a7a2a9c65f1ff23802296c52d0226157a2a7c59b07c51526249848b03fa2a1a290c78f079a2c240a4814b138d147e0fe84928a1b393457044f795c2257c4a78e3489cb148428f8d371d1231fa270c76f13aa3b420d4c3a3073e06a408544dd8456005c2198b0519122c243e7809f042231ca26dc79d1ce61faa263c6871b963d8c5218dbd15b912e609980a71a8912a674e81030c5d087e10f900688e7003c4ca44659f9627143a58ba6887b10cc16844378f1e1a92188c3110d0110d63c489fa883f15dc4b343f795160e0a054c0a907c10fce4f289f287e31e8c3b543e79ac61ed21f1c6990f6d0f5e24a8b1c878f0b0411643bd8ef614943b2836903410e963bc8896870b0d7445f88b5073e0f2c132901486b310dc1e681a70fa10d1e195832310ed0cfe38887190db202020e4cdcb08ea11dc0e48dbc863f077423d430980160dac1c942fd86d20e4a167c36513b50b36007896885770aec1ef427d89622eca115c43507960bfc3e742258cbe1dd47d7421b89a21354365420b800a0024087826301b204ea102c3550ac107e66f78dc683d309c47ce41df8cc2424a0eac3650e89073619c8d55052506ae0108308834b1a7c59e417d9c1605020aac2772025054e0798b8e826306cc091412d922a184a095c5290a4e05b2086c2570cc20a72067c1ab11d901f627e850520a9017e212831f08e901763bc87a10e0a2522029c6b50e7100f63579080806b0dd41f3403186e230ea007c05d059a003a008c5c51185003e02e803d058e11ac4c980310ef20fcc4bd800f0022262c40781e102aa25fc08684a912d900460078993007a0174018877907e625ec2ba89870f96175478f8011038e07540e6896d05fa25fc09684b8802301743fd800f132600f4018877907e625ec2ba8987058e0554719897f118e1e841b68455135a253c00880b7018a40ec4b6401186da264c3bc837f0e8e1ebc79481532005003e4c9803d00ba00c43bc83f312f615d44c387cb001e071c0ea81cd03be0784237896d13163c7c17e87fb12fe1e2420f8ce91992218400880b7019202ec40c8053171600d2029c9930f1226240298a9b0f5e3ca434b821b09763b1a029c357012225344ac88b7115a01f458940358b7e25bc2ee898d09f236ba008c9930f12262c4c389e11366254c3d78f2904a6400c102896e801f01743e5803d058e264c018877907e625ec007879f0f3a1e844bf841f08423e3c3c08575130e175478f8011016e2e2a008c1f904162622007cf8f007a017401887cb0baa1fec78f900313261de41f9897b006a0314008897f0baa106c2ba89870f96151429285bf0db6299c36980fd001d00464f084210556209c4d985a30b222032007c3f312f60e642ba8987058e0f1c1b68153132600444ac8dcb0d0e24ec062898d1e5222bc3db87470b462ee41bf88e1115620f4438800f098e1c52007c323065610f40d2817f001e014a008c0c5119e22b4419887308f60e141bf813106460cac1ac835b002210f45e581a5107206040bf85a300a500d64c9877907e625ec2ba8987025225b401a80c90176017c801407d842a084c4fd83d10a3e054202fc96d0baa106c4c989870a8a25bc36d8225131a3ca4369897f11421e241ab841f08420cac6f088ae806b0b1c01a898900be0d1c4bf405f859e07a201ac96f044a26344bf878913c227944574031932601742ba8987007a0b1c3e5897d006a00c43ae87810f4225fc20e815508ee25ec463824f1c46253c102896d131a22bc1628f1e806b15d44c387cb038e07540e681e112da262c78f895b05fa25fc3c4841d06ba00d44bd84b911da032405d88b1135a22e44a78f3d079a0f2c54d82130afe118a01ac24f08c900c64be899300ba15d44c3803d058e11ac018803512f605547198971106a18b44bf88c701fa040c4ad826512da26b44c4880f07ee0b8c75e8f3d06821a9c117829500161c94783403592fa264c2ba898708d6093c23b88c5118e273445b886d129e00d44c5880f068201f475a87770a4a017a03ec575130e0b1c05b8bb712fe1e241ae83cd0796028414f807d12da166c5dd80c30f6e0e7c334821705f631c202fc24f00be25fc3c4835d07960a7c03e896d0b36061c3db80450d060baa03ec4091c4640f4173405f849e0b1c83a805f028e317201ac575130e11dc464885d118e253c46288b7139a093c4be82c70f9617544ad8f1f04fa400c4be82c702521ddc29285bf0aba286402f897f0f120d7401a83cd026205e43d8405f87e20d9c5db876507ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c4c342598a121792085ca4915a6042c20284070f76136459684ab045e2dbc3cc87970f361e043a8875d04b2091c005809d0eb225fc4c3897712f625b44c88357012203441c188a3115222dc4e9849d083610cc4be83b51842162413289890cae1b5c6c8449d879a0f2c1b18149029a0a8415287d3136e012424e86408eb328c43ac866106962e4c30f45899d8e09e45b884ba89e709e441c410b949228c42558b6f0f361e045228259048e094c005897f12ee25ec1ab810b0ca2197433082851322140436b856b13122dc44be8433086e25944b188bf11c60f2c6d982cb0e2d042e524897b01221e6c4bf84ab04a625dc1ab8b2d130e0964123800b013a28c452284d9045e2dbc3c087510eb2187c27984eb0f92262c4c8858912fa3de44b488590706228c5138e650215216605b80d11449042e21989cd116e289c1e683cb199e190c21b8c8b0b020a94369883911c2099442c810b074d292612b84aa948b20143e44a318f3238b2512cb5d12d912ae51280910f3625fc5968b6f0f321e043ac8a311476261c7168ad31322189c310889f09b22dd427584ab0ca21b5c5228ea50f9225b420280d112ee29244be8433149e25943e74a4f86ae22b445f8383079a0f2c1b18237029a052c6374a49930e16262c48cf0948b12f43cd897f0f2a1e643c087510eb61eec402856b131229144be8b490ab211242e74a458a021b5c1ab8433086e25944b188bf11c61c5c6d9831d05e22d944bb4a3b96de28ae00a8982944b2dbc00a875d12f635bc4c149318802323a2c4c8dd0ea21d7449840f782de03da2c3c5870b121d92510c6611a31287e3bb85bf0ab128763fe834b0915286612b8a54942b07bc03a4a1184ae41c2506c5090bb528262ef80970bb527fe3bb85bf19fd27f62ed86b30e3e34f43aa87e893ef16fc3f449f58bb617940db820300ea235c37787368d631db435844298ee210a2168c76d05a1167e219859e89530de425445e38f12178a115c78f04550d663c7835882bf13440af4423877e108a264c09109911b563b686d493e70efc82248d38d2a234a02ec45500b923760fe88dc886f1db421b46438eda190a4f8c3c1190127b63308c0a9317200c4f648098ed226522eac5d5101108262ea82088a27175428945118baa14422e7c5d50b9d17362ea85cc8ba317542e845dd8bba262a2f0c5e11315177e2ef898a8bb7176c4c545e58bca262a0ffc1ff1315080e101898a83db07b44c541ef83de262a2dcc5b91315142e285898a8a1f143c4c545d98bb2262a2e0c5c11315170e2e1898a8b7b16f44c545bb8b76262a2dfc5bf13151426284898a8ff71fec4c541f583ea262a403c80713152006400898a8fef1fdc4c547ff8ffe262a0fdc1fb13152016402898a93db1fd43b349eb84a6227a4eecbf309211d9e3b389828e53005423946af88661ca2267c6af099d239e1f588e690532ea441449d98e4a2492481c39d04ea2d4c53e471d92061c724eac1eb1c19169624d85370e9216924e8c33d07fa122a371c25305d113761ab878901222a6c1558be1129a273445b8a2709b9000e00186e29397044456d49c98f122d042f1888f03360d1a4e3c0411fad27161bf837d017a116a4dec3711eb105fe022817e9377432c75c49af848a09cc32f89ec844b17f4139822493570da41228392886b0d7421a49a583fa2fb24ccc367133126861b28a7d20820e745fa8bb1027526762f48ee51da1263e1b683a485730ae403a49738bf2002a4b8c76b0dda1faa4b7c5f50ec920a641483828723297c0768391072e1d8c1b480bf0a7d259e0f588d684c30d94130495b8dda1fa24a5c65f0c9125163cb85fb0dce1a024a1c279103e14a440549398cbe200c1a586a90dce1cc2290c3630a4124c65fa8bfe923317f4865836f0ec90f5e1eb860a920b2a1c1f0454987de1522481ca510aa523ee5fa84908907120c5f988f7822a0eca477c27700e923a601480f691cf0d0c2a481eb066509be1b982b704dd23761a487f091b3002415882e3209d2356292874f0ec92336543807515be122245cc4f10a852296139864891430fd4793418b8f06062a37bc3e912fd18ae31586f68a9718ac2a5415582aa263a10fc21f131d227e82e898e877b0ef44c745538aa6263a112c225131d06ae31581aa913318ac64d48978c563ee2023c047131d216e42d898e82eb05d44c74895981a263a394c729131d00e601c898e91232c944c748899d2a263a43cd0bb131d21be4b9898e90db38044c74865956e263a42ece8d131d210e839898e907f2a9c4c7483d962e263a1ddc3bb131d20e650e898e890b12144c7463d8c7a263a419cff9131d20b64d5898e904f40744c7473d8e7a263a411cbc9131d2086800898e903f3f8c4c748139f6a263a407cac7131d06e60dc898e901b401c4c7480b9f36263a3eacd6b131d1f0e5af898e8f7b2ae44c747b39bf2263a3d6cb73131d1e9e69c898e8c47188c4c7477d978a263a3bdcb1b131d1dd65a1898e84ef09dc4c7427384e6263a377c6ef131d18ee31d898e8df31be44c746f38de6263a373c6e7131d1bd637a898e8bfb17f44c7427984f2263a31cc639131d1dae3ba898e8e9f1dec4c7465f8cbe263a32ec65d131d1d1631589f08df718ac37d427f8c5609fa327c64f131d1926324898e8c8f191c4c7464b8c96263a322c645131d) (ReplayFast.packedGroup 6 0x3572090c0d9130600544ca877916a2088c1388e3112f63f5c38e8545101a1b4c3ef87e50de61f9c4bb898d0d2a01bc4c1897f045e0c9c00a89950cb2120c4c98121078e07c45378c65130e24ec073889d0efa0b64095804503210f1e0ff83c689071e2469243c78e0217843e0850b1e7d048620887c4812b07a4090871d0ace02520bdcd3101b2260c00a8995139605ec1d2409581b2260c00a89951a621de43d389bd001603644c18015132a39ec4c7871d0a8a3f5c020829909760f1c14980950e021de433185f9187e2dec2698fed0cea120a1e3c5fd10420f1a3d3c0d9130600544ca8d311fae0104138800b051e40ca090c70101b2260c00a8995007e1e9c7eb81550ec620fc4c3812107561cb2090c03f0532048433147a78e3a151425d8e550f4d20fe2b3871c8f4f07fc01f81450e3a001c3d3433183ea25b20f4c33103d21c742a280d9130600544ca8779137a09e425f883f06e23f5c72a81fe907f0cc406c8983002a26540f4837102222d5c7eb433181b2260c00a899506de271c19841e980161c742a280d9130612ec01f8e5503d10cc6004836f04e22bac7eb41e9866207fc0f6801503d22b145f78994866320fc0a181e98222045403a81e9201e0cc20aac27921961c742a28fd717de1d841d98155164120fe03781e90e3a1e9c0a2482383fe1792241c4830c4d1d2e2b2871c8e8f05340a48a428e5b03ac0a043cf8e961d0c1e643c987921d1c1e7471d8e5a39544c4871d168e12f413c471d8e3a262408c83a91f511cb638e898902321cb46988b4704ea09e439e8075038612f460d473d808207fc0a1472d93121c743bf8119185236c40ff83a914fd1c764c481191c1e1cf43b184bd16d11c2e14c82930ef20d3484787230e5a2fbc3ae87ea8cf340d413145398ca617a434887890e16182a279cc6514ee3a82198c3311f05120e29c814488a707fc0a24201869a07fc2878200860f00fc73842d586de09c41238c3f05aa0c1c58c8341022a0ecc229813d058111f628786628403009449b413386ae2e3206cc0d90232080206cc13301b23b245254133840204cc00f8041026a2fd4698898917fe1d541dd40d98402120c5fa80d908f9120e24180d981b212f472a4483828a080408a8bf308fa0eb414d8483100e121628785e4890704cc01482010222036400582470cc511f60998145005204545f98111045e03642418a61100a1ffc4c88993132a002c6f482471319080653e839d028604cc141804117ea0eca099c4f30402050c23e84f30266010414388fa840311f413a8133040111f609984f30c0212145f9847d11ed080608a83ad040113ce535890289071c742484133890609c413a84f302660e7433c89890f4f159c147471d9c1a2fca33cc11916ae28b2279c39d134a2c8409f448389060a4c0208bf5076604d40998bff0eaa2d1c4c483bb8ace14f44c3421f900e2642099c133043e0a4c48183ab02850a3e0b88986843f04cc4ea8bf282670dc41b78efe81b309e41dd80d9052600fc0208d310f4d03661dd80d900820a3c41987a681b304cc06c89a2826704cc0fe8071107e08bc1dd871d137609e4865882310da2d1c22584f30bfa087c37e86710cf22aa40a28aab816e23964bd897f13263ca44724aa990da3ac43e344f384f2208c86583b9022213ca4c2c32f1311208e1b8836f09e704cc0fe8d09028904ce3d38bf50ec60dc41b7873d017e04cc4118029028904ce08c8a4b026614fc4c244858526240c02088fa83733b1c41f84f30372121443684bb00820c648214aa78a863b540498144954717ec33888d5101915360ff81ed00e912ce4a784b30a9922f63bb87330fd2282445e85de95430b1c2084a9d8fd21fb445ecbef15e20c6445e45f18be21f02547c5150bb52a2e26885090bc2070c2e94a89900e3c22542c33b0cbe29ee13b829494e70d9c1f48b7894d70cdc1ce4a698bea197459488a50015299e139800a815302ac0544a638bea1882530c8071496124251dc8051475293e1a58a4f100e122a527c807149d222e1fe888a8827119434589ad1222253c1be8dfd1b1a104a526c807149926ee13c89ba94b3026c39c84f500d1250e28484ae912b197410181ef00ea1bbc13b8649112a12ea40fd0cb04f2207c279865d128612147438529061a2c646208e3106a1068600481a09477293c51d4a2d8efe2fd45fe8eac8c5b28b453889a30c5a002a52ac8071a35209e1b282791d0e209a4d0c65f04f21eca130c257000e00fc230826105320ce413f40d981b204444d044b3a0f612ca41fc1b9022220fa529c6e919fe170c19a472f8c3e13ac39742ad855a3bc2320c5bb0c8110a603b8428945f2bfc5178c9094a331946ac8478949f2fd410186009493052c0a689b69477122c24681ef17e528c625d8644884310846af4a258dda20b24f3c2f105d2022455e46c789a2135436349c383de080c03a495b8216337a494c50f0bc123864e1863e90b31e244f347338eee16fc3f644fd8e721f7c39940519e7a22a44d989c112a62cec30840138f121a5411c88e51b5e29ec00984fd0a0a01423ddc59b17c10d6e048845b0c0a0d6c4fd80a306fd13ce86584f28f0324a43704759827a3f9205cc14b01720602320c76b12b513663bb8fec8957021c14943bd88020e5a01cc039077905f65718a0702f9042e0858a3a893b)) (q (ReplayFast.packedGroup 6 0xe602b8969130600542ba809b132a261c4bd877906ca02c4743803916322642058c2710502011e52d8d128073015c4b489830aea261c04d897b096a0d9400a899502a61de474383a5188210543ca8039059e326452d85251fa500e64c18015132a015c4b4809b12f60d942ba89870ef20ee400987011cf6198c1a889a301620682009c05712d209e486580470e02004c4c180150aea026c4ca898712f6054c1b2886f10da12d474383a508362fbc01c831d18822a0404c8977082a1e5440f898d0d2a19646ad87f70f82178455186cb0b7e13c4088403992d2260c2ba8987096a00544ca836510da2fbc13c83a502a6432c01c8415049e3a6c1498d13011e024c0708c990aee002c29285bf12321f742f0403992d2260c2ba898706ca21b420d8015132a1c046c7824d0f2a25dc40f898d0d2a19646ad87f70f8200e40e04013808e1c0402b812102f6004c3648155017e070429281e910be1b2a0f4c701017e432c13c883d01eb34c407a802d805a2faa0e0d0cb04f2070433886731019070636584f101ea0ee4088ce6d147d03d66988baf005236da05fd0cb04f22fcc19b84491d0e0ecc3b081c1023e203436d8c628027015c02381211376432c13c8155017e004c1b2886d1a26111c07a80e11932002c29285fd045a246433f82c0802704844bb817b131a1a544dd870104f225a44bd823903d221b41d987631a620444009899504022aac2a04201989a196438084951daa2eb4309829312260c745f9893517d207040d987ff0bc1004e4c9897f12f6263411c83570d2a004a088c98d12f608e40f4886d0eba1f042bb8804817f0554865820110da2d443b183711a6202fc01485408027379c51388b70f9625fc4bd898d0122196434a899302223ccc740822b06b20ca40628012840308bc02b817b131a05540238659024225dc34a89bb12fe432c13c89690836112c4ca878f03d212d44d1840116e2264c43f8b0f00d625342f38a2717f220320f4c9bb12fe112c4ca8bf500ee106c4c686590d2a25ec0488357022208040f488a2840325ec1ab83830aee03147ea8a3a83d31e3c45b8a2707960f3411583590f9e1f4414f82a5028e1b4c2d3858111861f4c3cb85fb0d0104464c6897b12fe0d5c04889950e02264c0888b0f11ca17b44a680c9017622dc513881904560d64415417b84f218f432e858917ea38c471b415580ae04de7428968824304845fa886d1a620cf413c8251052600745d6876312d215d411141218e020cf4865827912d201c474d8d3107720ed4225811516e2002c57582430bfa30c40478087012608b437e864f0aaa155c09082db061604dc63487b90283161c2c541378baa1772090c2f1090215dc2f04115a00625a2088c98d0e02264c794860d012b24544d84047a19609e402b89910cbe011c1a08eb310662dc41dc8989193202c41dd40479322197c8658279012a0d944378e8716320a544d180a716e204444c18015132a12ec0234111931209e432f90cb06ca3a1c58c829504ae2634436841b104e25dc4d08bf50896023c7c4899519ae100424089930e72143454586ce812b264432f827900ae25a44bd809b13060d2c14a8e75022215dc04a4111a196269c25d8ec704c5026e00a83c508e5025632f90cb04f20d2c4038a4f16e220cc73a855308fe002c1dc8a2d101e3e242ab85e080af02544c8813703d2025402b81210e39015e4c88057013603644c18015132a3c7c088814101b2260c00a89950ef21d74698803f0e1608045f783b30fd604547dd4111931a25dc06c8983002a265408881419fae04ae28788228223099438e876f123624441b28d31075625ec01f872d047232344c3409b8cc2050413a812b0a9a026c3b083711a620eac718803f073604ea04dc14104ea153433082d501b2260c00a89951fae0444020834d0a1e0eb423084fd0136408c35a80688283198416a80d9130600544ca8779137a38c4005803f0e1504ae33082d512fe03644c18015132a04ac7eb811100820d341d6810d053a25ec117902312da050c0a08097016e0a3c27e85950d061acc77d899282571d841b88d31075638c401f862500560502088c66101b2260c00a89950ef23f5c1db8041069a0444718829c80af264406c8983002a265438e836d13960e940bd8fd704e209e401f834d0242265422a87a113221de478f850f03fe1fb402e809b00ae16ba090c545097e395204ac1e912ee03644c18015132a1c7404a822f02420db44e583a51c62099413c898d0d2a1382090c095045e07a44bb80d913060c9c00a89950e3a0e644bf81210ec60d941b8836f1a6225ec718800d131a1a5409581551d4204cc48b889d05a60a8415184e11e5e02f4060896d033e261a095c3711a6200a41b780bf02561d8c3a582238a7e261a095cd31005200fc229412183d225dc06c8983012a00544ca87790e3a3f5c0208121001204441db9023083604ac4c6825708221cf44b68009064e00544ca81dd08f2231c4a785650a9e261c14789930a521e54558412b801200143018678824303644c18015132a3f5c02081e912ee02544d18e3112f62634090800b0052051406c8983002a26547eb8327038e07fc095886d08362942095c4f303fd04864bb8e31131a1a5406c898312f600544ca8fd7008225fc11783270ef22d4420d81211ca204cc48b80b7119e) (ReplayFast.packedGroup 6 0x25dc4c6809d03aa2a7c2f4869f083625344a98a27043a244c6678bcf0f9e18442d486df0dba20ac52184a31031046e0188365002210fc1f481d516b502fe018800904e209d4008803900ae25a422580bf03aa268c2258047130e15cc08d40bf802200e4004827508963b2408d405d808e3de2018c00904ea004401c801300ae25a405f844b006201744c4856d02371ffc08e405d88961de402e8bf10aee16fa02ec5770ffd00c64bd8cf1130e1ff42258a1d04ea31646fb811b08ba01d404b808f024226342f4896912da031408f8779012209c413286551d922d2401881530b8a16bc0aa8a8d0da61ba431984d7124222b4098897700ba08e45e8897e82630fac09841558f2a1e743d087e309ae301c20b415384ea31643fe845d00ea37dc2258a1d0ef21b6c3f68cff0f3e1e8426b841702632d3435e8206824319840ef8739053a1acc30b8fc3082d02fe02b8039002200244b480bf04ea15dc40389c3092212145fa411f900e04764e184908223262c10640bf80ae004c01c8011001233c4138827504ca04444c980bf00ae25a400884050aee28ea08dc7630eaa14a42928131076d02fe132827504e233c408889931322261c4bd896912ee02fc07ac57712d102fe13a8a3b100a03d44e1840707de0ebc1d48bf512da25fc0628133017e263408587c11c5a149c3b286150c2e0a72088c991132a25a43d48111087e046c1f589770f061a643d7894d0cae12f42b789891da61dfc6138d928237122424585d5138504464bd809112d225fc1ab811f12da04444a684bd023504464ca89910f061ebc3828e350d0e3d8c6e5868312ee234447e8995132204444c687830dae261c32b811d1242247445f896106b232f42b785b4823b12f431986370bce12dc12f898900161dfc08e8a32823f26544c8897b022226343c180911bee12f408d894d0f5e1c14341897704a6249208dc9910cae265436b89d31b2618dc2d384b713123b4c3bf8558822339246f540f5900a044450a849081bb094c255806d880a3afa004c00902a900a611c83f68013002400880390026015c4b4806d1326037401480f5076625a41da8a2d0eaa262408f81b30235047e248856d100900a64b480dd00de0ecc08f83b50ec634c462680290a79047e3aa877f0237325c29e41118406201424840dd932625ec2bb843f12fe2fd451d8203100a101c202896d12ee031405f8293053612144c88133131a042c30d87c0817f024c2f2406d801225ec00880390026015c05f89770222106c5fa844b087e25fc1ab806d040603742f28f890126295c23e40dd889626543c1843f12fe106c3d48481100e264406e896512be22fc4a783cb0f5e0a7c34186e31e5101b64bb87a900da166c4b68403194e07dc02d85d50332037c75e8eb304862762036c9771d3601dc4bf8357132a1e0c0488a9b129a22dc51383590796324c11587cf0cda26240368b7111263fec0054111817e25dc08883b50ec634c41288293003a008429f41118efe045207ccf8d1f8e14f2070ce970e0902fe05f898d022a1dfc5b885251d7238c44bf8295052619844c886991362253451380dd16920074256854081bb106c2258c91132902fe4bd8531012225a42f4869f017e26243bf8eb912fe0d5c3c480dd121e245c48988b713f622b44a98f0d0f6a031406480bb0afa07e442688631a660a8c67b40dd87a625ea05fc56f12d102c63ff8807132a37a44c840098012268c12280b1130e296c50240b18012268c5b8898900ae15a44b440ad9326100451d400986ca00e402b829300120e4c023898712d2037400e8d2301f100260088ce306ca00e40098057001202b43a9877f045a308c460838f01620b04039812314f902c63bf8989000e002401c8011052613540588a8308922fd423f84810ba6024c2b585e081631dfc01c829300ae048c0378042815b001c004829312620a54671836512d23ae46a48c610086111c049888b14da12041ff80b1187e0b041c980ad0a4a03e2058c54506ca198c2ba89871da602b4315873510be1b3a056c5ff1f461d92008c0390026015c4b48983002a15d404d8995130e25ec3bc836502a612d473d80ad131e3a1c1da807501620a5468980e11932296c0b385250022105405f84d90bf223e467684d6817f0a4c04382950cc602fc3b28ced1862135c3f287dd180d02fe2a585ff05d61af4392871b0e7e135a008c5250f2a00443b285f90cc638ac35240b19306015c4b4809b12f615d44c384b513460e3450240ad80ae25a44c1809b12f60d942ba8987002a26541388a5b0e9a0e4c005811b049e015c4b489830aea261c04d897b096a00544ca81530026095c4d1838d0a5202c420a8adb1f8602b42a58948816314a40a983650ef21e547a987650e82135433b816b0cf60eb408e84db108a1fca01cc01300ae25a401c8bf3089202fc4bd80b10766047c80140b18696264432b833d12ee0d2419b8bf3063a25a41328281051202c43b087570eba1d8c1b68d31075625fc08889930d323db44ca8121131a18845948899130e2a342b987fe82431e243478990822312f44b48121132a04442af8988824326443fc8a79151a25b444c80c50c4204cc4c64111896e02444c886570ad61b5c40281ef0c6e246c4888ea1131a189476a85e48163112405840bf80722fcc224805712d20d94058cc252005))) (q (q (ReplayFast.packedGroup 6 0x5120b6c16d12d907ee0fd896c835f20143e0411d900e06bc08e40d586d23f4a000c24100020352074c0e90b2519fe14f82e88b070c642a641ab800e06aa1f5c0eb0a790b8e171902117aa160a125c24b07d518c63738a4c8aa31bbc13b883880a7142402943f3884e10941aa89a907e620c21b0c35512f90d3e29d8f8d096213442848a0d1ae617920d7ca8704060d3a0b5ce8b1de605aa084c109035d0ab67a882ac8683154445141078726039420a4003896e0d542f480910f9608e44ae8f311146127c4e689d306820e84318826704d2041c001429b86c20a6a33dc0a3109519e62ff82b30d0104f6330813c87670d9c84d838e868b0d144bb4307876625da163c30712ed0af616382bc81bb03744bb4005858e0012036c06d12ed05b60b68976866b0cd44bb4677a0fe25da180c30112ed097e12f89768ce728944bb466f93ce25da31ec8e712ed18d666389768c6728844bb462b91b225da311cc4112ed186e4e889768c2f27ac4bb4615902625da300c62312ed17be421897685eb0bd44bb45cb905a25da2dac70d12ed0d0e1a1897684170b1c1054421884225da0efc1df12ed16c638489768b5f3be44bb45ad98d225da01ec03d12ed16a64f689768b132fec4bb45878bde25da2c1c78d12ed15f685e89768ad321944bb4565a16625da2aac6c312ed154e3e1897685c70b8c4bb454b9e3a25da2a4cf4f12ed1436623897689fb3cac4bb44f5986e25da279c8f912ed138616388ea89b737644bb44d995a225da199c33312ed132e6358976897f25044bb44b597b225da255c2c717b9128e552897689072c1c4bb448194ba25da23ec2c714e9016e02d897680b301644bb42dd85ba25da034c2c700d10ad615a897685670acc4bb4473858e1b32172c2e512ed0b6e16d897685bf0b7c4bb445d858e1b2a030c06112ed0ac61588976881f103c4bb4067858e019a15fc2c7057d0bbe177897685d70bac4bb42ed85da25da031c06312ed114e362897685d30ba44bb42f185e225da20ac2c70829105e163841688931aac4bb44478d7a25da21fc6bb12ed10f6360897685c30b844bb43f987f225da128c25112ed090e1218976849309244bb425b84b625da127c24f12ed100e2018976881310244bb43fd87fa25da20cc2c7083110ee3bb89f688732b0c4bb4429883610a4543442f86321bea216c76110f110862ff8c30883f03141e08a9488232a1c24440c18182205a205c07303d6409a157c2af12ed0c1629284ca84c7098c2a44303846a08f463841ad86060c1432640cf835a033a173c2e712ed101e3c58cf4814f050c0538144880b292c52a897687d716c44bb43e7881625da1e9cf7108423b9c191882a879316e42ef4279865209e21e3c791149100a61ab8028878b1ad4397425d84ba25da1ddc6b712ed0ee621789cd116e193417d83c885f31c6417c870e876f16fc45e4345868a0fac24743b3883610cc24583eb12fd0ebe3c1869f0f690eb61aa87ba875726cc4a988a3116e27341aa878308662a6c4d88b050b2e2f9a1d4c6991a3d0e963d986e70e9e12ec324424b849625da1cdc8a716250e364f48976855b37bc2168787055a370a1b7c7371e260db62898f8900e2024c1b0ca4704fd0d4623b847b084e3d221a6c35d08662c221a0c771139a274c31b86350da610ec5ef433d8d222fa2196c34512ed0c3e1f589768617166c6be43018d56294a103d017040e231216ac59b03ba28e2169c81508710af65ee82bd061e191a167c40512ed038621980e08583149421e405d8eb60172142c68d0d4223420f1c5a91b0907460e881e31081086e3c783cd06c629220b6c10b1f8103ee2a685e48047008c07d4005800a261a073c379015b3a744b44005800a101c4c14005850a02b47ee88b9000a32bc07388571655039e65785ca800b039c401821b0d96150c07387b9179a12c40cc8197000a079c6fb816d1ace3c02073c7c9203e2b3a056c0ad01ce03d215dc00912f90a16056828501ce107a142c0ad050a14f2144c2390c250a16292898085031e3c35740ad815a260a13cc5050e3102b640281fb015a3c9c3ad87970f32135c3e490af127e13d42f080df0b220652138c7a306e60aea131ca6b0e0d094e1ae84330f1e0f346598642849b14a42928126837b16140de85cc84471d2427241cb83b6072c196421d8ff627fa103c9d3139a267c134842517bd06be21383a08203040436a85ad035d080645688cf193a2d6480b84271bfd07e60208a8683d3221c41541d58bf20dcc3b241c1896200840a241a188362a220bdc6b1162505ae3c2878711b505561b08f4a81631c44058870e82a70d8484141319432227a090c10b0f89047e085896e823b201c246848b03de235a08dc65f0e6d02c6041832c815b20143e2404d8f42013202ec7fb0e6501363fd8970808f1e641804039809a01241ae8520806300c41e6857f0b060f9a018c8bb116e21ec4a6857d0f69004e36e82a51d8219ba004c013007200440048275006202fc4ca805d1386011c117824f05060a1412b8255131a02b40588de9092218044c88bf507fe143c52c4047801200c4138805712d2011c742405d80ae017475a896880bb00c4008805700ba264c20084b51ef225a202ec0bf132a046c4bf878f00620d940088a2d00ee004c404800904e2099402b896900ba08bc12782571346) (ReplayFast.packedGroup 6 0x7362df899482631e24462894d08ee11d43d889b11eca0d1a065c34b100e121a039c75d1755001606280cb000a25b202ec97b12fa3a744df405786ba00e43178520805f0ff476582e68033015c4be837900ba2644098899300e6082420483fd213625b44c1897f083a0d741278019131a00bc11289871a0e017409889930412426c4bf805712fa0d743c483fd130610744a688b707960a7c4a988f1139a10244b680731322093c1bc8019131a00bc11289870b4212545088a2b132a1dc40e68f1913b60b4405b826504260e9a0e6c05d0262264c104909b12fe015c4be835d07fa260c20e840912da01cc4c8824f06f200644c6802f044a261c51589950ec60732112c0ed095a4192017c02f01da08944c3402f86f201744c88131132601cc104840912da0ff44c1909b12fe015c4be841d06ba00644c6824f07261d8450d8627007e0b94017422586f201744c88131132601cc104840912da0ff44c1909b12fe015c4be841d06ba00644c68a2b132a0e2465a85f9049633b4854421381fa14dc28b854713121ddc25e855e80331e2434885391cee22bc2f18019129a052c45b88f5047d082652f8635143615f41c7413187ce159431a8a1a80e701cc65a854b1306093c0398cb500ae25f46e89071072e0e4c1d9896d00160d4c4bf841d0f12003402e899106f204c434888af0cb2178c4a68953029a052c45b8913079608242f682130c19082632c823f0c2632e47444131931a197409882df08c101ce02b897d06d211c412485fd132637444b6807312fe0d743c4838f07260ff40768983130e096c501894d116e0f2c14f86cc80e709241d9405d841203b44c3805d130615c4202405d80e611c44c982491ba225b410480ed130e168405b836904ba263402b846b002a265461e8225097a0bf42b88567131216fc50f855b0ebe045c02e8e2708bd0bf61b4909b05621e8421c84b507ca1a0c022814716d60614439891684b700544ca841b083a25fc84d87a109e90826039824905f901ce65a80730a96260a039c073196a093c1c941cd897a15c43204073802a26542358cb50e02015c3ab875d1436096c6e88c3d007e0a4c14e865f04fe01c403981cd1e3e08240a2425d84ba18cc65a83930ec219841c64199833225b2180c6ef062a1922168ca1b208e0b42171cc89146e4112168cc3f00150b361108ebd01560e2c47442b594161eb208ec3e902390aa62408ecb169a0b9a13ece2d0f8105ee1aa817b13c108762dc85350b1504664f08119114507d637385ca823310cc1684051855e270c2da400f816e2b8a001c3550f52180c1bc8a2b1306000c4ca899713223ca400781f512fe046411c8ba108460c9c76d83a900a222a42138425195a1e1c3c284df1136290c03c82d883eb0d5420e89b1139232744ac411993060de44cb8a2b132a000c4c882cd0f52180c794835503ea256408c896d0392242c4d989c483eb0de44cb820112da046683381f505c502fe1e583cd05520534412400386f2260c4cb800280230d3c5894003876e28ac4ca8119000608742df8a0d09ad000e5158995000602fc4be40038022046400184d70a121b3c5158995076e03e44c9804d088e09f403986f1066909f62a683b704b1013611c88e11741004608c800309ae260c5158995076e1bb4008804d1146273432682650976252a026c95d088e19ca008ca2b132a260c20d841d009a25fa001ca2b132a1ba413e80030cbe17ec5184003876e28ac4ca827d182e106c67f85c313061b3c4c4801112fa1e7437486650e0219540018301089219e4287807506221d7c2b38987051e14f213ec0f9132628ac4c18989002225f44ca879d0dd21d4c3b5827d046a099c79e88df0edd09f632a85e906aa1994048827d114622a44e0863f1dae139422489fb0d021e2415a897e84fb0d54332809106fa257411e84490d020a7c15a897f0f1210741e588bb1226139443d4119945626542dd879f09a2180c1db8119130e1b3c2ef8a0910ae2a74075827c8d9f28ac4ca82cd13050ede380880714563c7a08cc531076e046424e80d112da07d436741199146159c4c48cf10a5616e44a881191531190650f90a8876f15d44b4864112fe1b7c3d28a2b132a0edc8544641812203e44c9878906ae1b8c51589950f3e19041db85e920fa2622371c57512d21b7e52586cf8bbe16e485446418f3e190207cc6cf01f204da36dc6ef0e611b5613b8648887716f450940f9900203e421d86cf14960f244c246cf900203e44ad80468d9b09cc11641b3836612e457181248d972224452874f097503e607c843b88761d9a31cc54d204d0c463758310890f292c24940f981f21aa43cb81ae869f228c45b834c81f3200471584d701f2292c12c40f992d23a1452288011d4a10044ad8bc30a1210ec0d7875b04b20d3c07c848714661ce439a84bd0c711b260048e9c8d8b17ac346860c8d870f2c1e682a10e8d1a96152821a88771a943ca88011c5616ec4fe85db130e1c7c2b388010f2a10ec4c444b3935a12ca360c33709111af64bd898714de263200fc761003e300235dc0910eda25e235bc62304a20b9a079c0f312d91ad632089948d633c143c046af8082029c76c44c79d960b3c249419f92da3d6c0cf41c99192254c80b8f63098e109c0e44403880625b2355c24715211a3e18b82968b273584415424181d6)) (q (ReplayFast.packedGroup 6 0x13942e545fb93262dbc18883e70f89160e2bc83f90f8910661888b6f039a1bbc2ef85830b750ed65b7831107690fce23684390bf50ed620787c486e315e431743378df61bf419b8198864b0c5403a42758632116403a41ef9192254c18f8cd9064a20c2091c57908ae1062039c44b0aca03641f981ef138609d453e83b500e60dc433981cd0245049e2be81268c6714d42a6438d83121ada155c3d1159a118a069cac10c65012e20e809b0f120d5c1df838d1392012c34b80d313c23a9c15588a30b1e22dc5f347398bbe07b40b3462f86e618ba16ec15d0c82065454382dd07b91cce0fb89048e5f292c1e4451f91ae147a36dc34b0db506f62bc85890b2610940de472d80c60662333c66712091c960fb80748e3f0d24226471998b6063a37dc57908b21bea37ec57908ae1bf237dc23f0bee0f8219bc05b00e9009617682e9004a0192148c56514960104226849106962fcc19b8291051a15f42c488990df62a5c21c85ba8e2315f4826470d81ca0e5a165c4fb05951c0e4db8a490f260f32324c1cd0b750d9632483650e061ca21edc1c703310b9e4c882518cb226320cbc06101e2094461e82e707b6065a385c4e50b251c262fa846d14c611cc2a584390e0f191437784ba8dff139426985928dfb0abc1ef426b83f609ac0cc46f987da1222319c633179a0662379c159032504ae0658a61082e04ac54346c388661b0a378c41700d22a1c28788dc8ddf073421285be8ddb07342128a0e8dd726fc15d46e98632174c14d86e38082113236dc1fb07fe124a226c44f089a01d236ac993131a25ec1d789150c7d0ab615689688d9f04fc087811300ea12ec36a46b58412166435a84d68d8b1cdc14e850f008519ce1f9844b0b751666223843909ad058626b816118650cee19d86da844f17f4113451990060832165c6a10b32013c24c8846850b19cc49c880312b6011c71584d70d4a1f042758b82806710cc3c788a3115622a445b89c1069a0f341b186c50542052c0a4814d1d12184c35082cb0a320a140198b908d9310cc45b8a2704560d341b18437054a205449345f18be22cc2359c355070505ce4bd840102e51aa60f984928d4b197c5aa4673930e19be2b880f8850b210452182851a011996401895a8c93026c4bd4455884a073450b43418ca2115c22c807508aa15e420d897d0c92403471586b3087e263432a846d0b7e14e445084bb12f6265c4a5834112b91926272865512b62632320c05b032918ee33c863b084118d65608ae2885f0d1c21746339582150a317c23f05620ecc0ae83e48c57215c2e745fb8bf6152c2df864f039a12ea217c5bf085e16ea20cc4ef0b2505be0b784188c4705bc550441582de105220bc16f082d01a60b7806880cb05bc032416982de05a20b3c16f02cd063e0c7896c832b06544b64191832225b20cbc19712d9064e0c9896c881310244b6440f881e25b20f3c1e712d9016e02d896c80c301844b640e381c625b2078c0f112d907de0fb896c83e307c44b641f383e625b21fdc3fb12d90fb61f6896c881b10344b643ff87fe25b206bc0d712d9037e06f896c81cb03944b6406380c625b20aec15d12d9055e0ab896c831306244b6415b82b625b20acc15912d917563e585d488d31f2c23445cf8f96173a2e8c7cb0ba1174e3e586fe8b931f2c37e45c58f96174a2e1c7f3132916fe3f489948b771fb44ca45938fd626522c4c7ef132915f62e189948acb1ffc4ca454b8de626522a3c5c91329115e22b899488b311644ca444f889e2652226c44d132914e62e289948a6b1be44ca4445888a2652225c44b132914863f0899489df1bc44ca44e78dd22652272c6ed1329137e3f3899488ab11544ca44d38ffa2652254c7db132912063ec899488eb1fd44ca44718ff22652236c76b1329111e3cf899488731e744ca44258eee26521f9c7791329073e23683f28203073c08040318f0e00c2009c79100250b063b682c084030efc10040c181a20302181c239060510161cc84a881bb3b2c06e43d98a5216221e0c3c10115096e1ae825a84fb042c13e41098ee6042219ec65906790986330826087a71e944eb402f849e00ba1d9c3730c550e86540866e86870c3c1a141df987a077a1cfc3790d910e6e3548944871f0bec7ba42ad8e06260a046c08d09dd08c63aa8d40833b03e44c8413186aa026c04882311336231446389cd135a12cc1d08e39137d012e1aa809b012210743c4804b118a04c423b8d05033a22ec45983a080971e2420e83550122273445b804b0742029457a40799e7a26cc464901712a622a444d835501360c9c4cd82d9195a109c03c82ad10ed0e3679e89b312a6228c45b89cd06aa024420e878907362bd44d883a10afe1a5c5f3404b84b62d14025438b844a27ca10ac9cf13350846108821515250bfe17f8c7280030d5c04d88cf115a0f4c1bf837d10a2220400b80008713405c2c9434f8b46139a1a3c5bb13290cd604d896886231fdc4ca42fd819a02f44db42f7853a0e4c0108a1a85cb0d74219895311760ff41ff83af069a25b42d186a485bf20143cc8b2e85a30e740b89026859b08e45d089e5075d08861108531051e0b320afc4d302bd09761ec86b684b710741cf405980de188c02c825105e1092e1cf82f703a109263a282ea847f419c4b6422593660722109cc3d0cbe0b1a104c7fb1329) (q (ReplayFast.packedGroup 6 0xf9422b867d057d038e0018993203200ec4c182bb131a000c03d80e51cfa039429e409f84ca0e9a03dc97b132e25741aa89b31db623244a985970b1a38847a2403b807601ec4c8843f08ea35d203dc2bb1306000c01d898d013e038c1f383f912fe0d7420e81dd12f602441df904b19b220d44c388c5118e232c4e688b7135a238c4f08f3d016e033405e823508b620544428ae31312042403d80fb064606b41dc82fb0e2a0f2c27f83c681f709b46ff86531621038e4c1803b01c60cd44bd824f04ea0d9425140e39306000c04f803b16de263400c897b077e038c329820701f6261c10089170f8e263432985e90d060f5c2d640fb86aa0efc0ee859501a2412c4f98d7b083a109c45588a9065621c44f189c1106e1284420883b10c21294850853681c7260c001809f00762dbc2b889870f8e000c00c897b06aa0efc2d680e305ea25fc7aa88c7135a288c1bf40e382e2215a04fc983013e026c2ba8365020e261a04fc03b013e103c5b787c70b5a25a4293818c813f261c04ec5710005020e07180d7001501ee34286930c0a331469b879310e900ee4c1803b00ab03ec15d403b9326260c001898d00aa264413a82bb12f6265c1aa80910ae2261c01d809d0d161a74303837d114622ac4d989ad139a242446489531b9a23446e1810508ee106c20e883112fe020c2bc8dcd0576195423684e50b86169c185807a813b09d44bd809105760d544cb8991013a165c2cd858d02aa0df44d989ad12a6388403d409d84ea25ec15d8355132e1edc04f8d1c807715c44c3816b0d3a1a2c13a897b01220aec1aa8997132200ec2cd858d0f56236c04e807b129a2564456835b1e79027634e868b01220d544d68413137e18140f284ce80f7234446388b11b86041423b8831083a01dc4bf86b7047e065c55f403b82d61a74345827512f60aec4cb8969132230f404e894d12b2255c4e688cf115a21cc4848f3d137e08bc11e82350076077418f8cd905fa073c281807b08bd027634e868b0576373404e81d11e36104c11a82fc83a3373440e8901118e241c6b08dc319b220c4281856b0b6e0c2a04eca9b12fe373434e868b0d060aec5608371047e074411784cf05e20274030800a83a31ec43a18dcd11a202441aa8f310826125446388b11b86041423b883100ee2ebc35b416b84ea25ec15d899708ca027c0aac27512f608d411e822f0576265c4b489910b3605544a68959139a22b401d89be82ab166c56089b102d625fc22d8371047e02740058197066d027e13a897b046a08f411782bb132e1edc4a6895912ae273446788ad10e624246b089bf0076077416a8cd9017a073c22d850300f623fc2b5830b030616042db403b84ea25ec04882bb132e25a44c88c3d109e02740aa809f04ca23b420e897f06e208fc0058061007e065c178829703e21adc393803a820b11bc1254055931a19644c1827512f6160c4c68003130609d44bd80550d22166c3db895904020aea02ac96913062634001805508f1028e11f8ac11ace0cda02ac98d04ea25ec001869108ca08d411e853100aa028c4bf405580060dc415d8501131a1a442328235045e02443808dc5063a0c8c1958055129a25644e688cf115a0e244df888708b6055404e826504da002c331803f052d015619583230d2219a46e4816b1c4220c44688dbd08b60744082805488f309d44bd84790b070efc15d44798d2209d44bd89871b3e25544718b1112b222b4467846520f6116c1c482ba88bf2b340c1445d88da1c2a229c47513210cde0f88336814702441ab8789136225344ac88b7119e22b46828f7106fe213c05180a119b907c60f886b6887307342ef442d8c8232ec0cc4419884a1922039c85f1a81000e039800320051026223852710ae38940b3858a800701cc0948003001215941cc8e8480e7000c039856512d2292c2ef41e987960f34150838f029207a2101c2030d5d0fce0fd83ed091d0f0e1fe862c80e701cc0e6900280e715f400185650786000c2be8073039a0fcc22640738aca112c03989dc87e7080c3578968878727745258968876b11b421c854b0b25040e07e810308aa26221ccc1cd08aa06cc2ef4275803225a2083c27512f5000e15d8983000625a407dc3c30e51000e083866b0006041c4c180f913220e644c6897b0472257447988a91382041c001846d0832260c1cc8b6f06221f0434180f9131a12ec1738d3d0c261d7c24a854302e209cc1f9864f08ba14d427680fa87332dbc18887c10f520ed42fd85831fe2114c4bd833509ae0d1c33988c280070aec0018983073225a4156872884eb102407985b08007041c4c68009000619ac4bd4107820e261c2ba89692152109420c4107930e33c44c38697215210940e68c030a8a1c744c1898d1326000c4bd89a3020e151438e81cd084a10b44c88f1f0df61bbc2dd827509de1394388845e885b10940e6842d09361a7c60183270cb211e439c86d30b8510b6601875f112e10b223cc41b064e268c3a085a107c625644a988cf11e2244c23c85a5038e02dc39f474193460cc4072873f81d218e450d8e2700151ce669287431a99041e3ae8579020e418a08dc4e502351a5e34b898c8e2312f438846fb83fe24a234bc13700121a5a35bc23f0df61bf403a4697803225ec001c993000625f213ac1cd084a15e437782750b7519ce50387388b97) (ReplayFast.packedGroup 6 0x12fc0b486c700490116016803b1d96000c0a7859b131a1a443db895712122554471895312261ea4235898704a203ec28082f90e1e01142368049045e072c2eb85a70ad63b4c4c4855d0a7a05c409a8273052501263488efb017a1a4477d8cb90c1a0334024404584a2053c4c686910f6e00b401d8ecb12a6244c4a689d30e0202442f48e530cc6182c117829504ca1302018c991057600244c384d3065a025431e897f0062071c0fe839d03d611fc2778589008a194432f84bd01e61a0c39a851309a213ac2e684250a4a157c25c854281e717a43c480910b361ed44a6895912a610d443989131dae1834117823501e60dec0c0814b029a206c2b5884a81e7166c3c487b5129a274c4e6835509a6024442c80b7017a05dc40d826510aa1dbc0d4404581e61cda018c4d30c7a25fc1aa8095065a02442cd84910836113403b80410236194432f85e900621a0c345869d029221ac451890f1dae36ec1c1822f046a0a4c5248745030a011417541498bd21e2445b89d3086a0f341e5814b029a05241538a430a4609a43b740318f1202443da8031129a254c45b8913079a0f2c305860d0296052424c845b054d060e248841b089a010414980970285046e082829d05c2172a044c03b005a000c04e84030236134c4b489871d9607cc56084890e5a1444226805b0fe100be1278ecb07fa186c2498445089a0e84044808f005e19d41544177812a3b2c1498041089a12441ce84ef06360b6c39a851309d6150a0a7c177132504be2018ecb0d5104962b989688237100c765814481c711c44c9403b800603d401d809d10a5011e0f38724807725ec0bb811b131a08e4023846d005a000c4c982bb0d3e0d5401d897f0af2111437f89910a9e25644a98955115a244c4718383019a02f417380e30a0232e430683210e1e01262f68fe880770d542cd869f04721e2477d87b5019a02f44a6895912aa22dc439889d00760a8c152881905961c0c5248d0f03b601240c1411b82ee26344bd8239005a000c4c9869f023604bc45489b31382254c4d881250349046e4c9898d0576011c016800303e602744c38ac102360b9c4c88501029e25fc22283ed09122fcc2fb8192829f0d5411c869f1e660e0c0948789136236bc690894d12a60c8419488b712260a2465c860d093e1b942f6892f109e21240a78431079d046e023802d0006134c32f84e50696046c78989a50a2504964bf81250cb226420bbc02d16de11c4001809d130e15ac7698d3c82d725a43168f7882ab15dc00141458916124c0fb844c824b0d2c26984450af20fb4092848f0eae24ac0fb83df037a199c15b84aa826725ec15d8993001202b4026412f92f60aec00480ad174104962698579088a0fb4091848f0b7606dc3924047808e03d4001410992f60aec056849d1739041e1ff870c808f000c02380b58ae2261c0768106812b02d424589670919011e4bd8003131a011c750891312a602542a78993005a11c44bd8047012a2634131897f026602dc0688003020f261c2b5812e812b26347508913126a254c34a802d000607cc04a8993067a26c418e897f088a1be207dc33d1325025603d802c808f26344bd8239005a000c4c886550696134c04a8571130e011c4c9869f0c7e166c489882912a602dc3da878912fe11144fc8b3700ea0e040914071808201c44c38ed31312109416882290bfe269414982210ec9011e0018571130e00b426980471c5635d204ac07b0d52264c1f6869f0c7e02544bf40b5889e147c226409781fa027a03dc1f308e23f54246871f0d5100b60168982809f013c27d84e880770b5c0bb83d0805b01ec04b803b000600b405a40e38e020b9c4c98501173502d607a8571130e0e444cc8414805b00b402ac05512d100b603d80970076000c0ee898d005a0c9c04e898701da3d4c15d897f083a2942016c07b1322114c04e898701da39f401683391632038c05a803f058502d68318b6f007602d41c987570b762cd40a240b593460e1c105810f036202d2071c991163206fc07d8287051a038a07dc1bf036a04ea016c0ed00062dbc4c884530012418c1fa80fb1aea1ae47158b310962001c12a8ee3035600b43ab871b04fe0c542c9410596020a6a07dc46d0cbe139422e85bf1372070c58c811b01e73c4c28940e388a626445b783930eae286c01f829902760a4c54087230b2501ee4bd809b12d2025c01d8003131a038c4c9807b0575038e4bd823903ba0aec1df8f3d136623245b1897b047215c44c382bb1e7a22a44e08b6f1322114c088862301c611b432f84e508ba22241a083d508b205c41cd8b190be21cea071c45304720aec79e88a913822dbc76886830f81025e0718467130625ec04d8969131a00ec4bd80e316de000c0798475012e2b043e088571c55025e4c182bb077e257445189cd1152270423a823916de261c15d8c8d08da197c272845d111216fc20d8083038623b458c80fd02363c4c2898097182903ce4c6803b12f608e44c180e313221a5419380f315820aec21183bf12ba107445489b312fe226c46483fb05b211ec02283da81e7260c01d89910d7a000a071c03b000626344c189930576002434f807b01c633c44b482ad130e0d940f080f3020a25fc2bc85b3072a2fdc12a89a31eb6056448f80fb07c2109422c8124820b10743c4888e81f715e40ac876507c2))))) (q (q (q (ReplayFast.packedGroup 6 0xce009899300221c041738003002a260c4c6869505760024050897b006608e41aa808912d202b41be88a91382184c24a80b99b16400a044c015130620141aa87011496098c2f285df12fe169c0448383016e2a9a044c8a3144e190a019c0110a02000c00989930e020b9c4c6869512f608e4757857712d20224019897f0f3602e430685e7016205c41b988d51d9102e615d8355122e22b405c838280672634008800305760d5411c80130e020b9c0198bd1017302dc058c56b190d02260098993000600544c18fd5001225a40f986351582064c0cc8c5b179a410409d8541007e1d6c78b80668027263400889870026000c3c180b912f615c400a89830d2a0aec04485a10aea159c587896b016225a44c4894d12a608bc525806b116e23c448983690bfa09cc2d2822d016e0a7c1cb834d0ded0226009898d0022261c0018783002a260c678857103f602e44bd8107048a022205cc23912d5004e4c98987000600544c1901901720de42ba80128173000c00a8983100a002415d8987002226344bd823911a60d544878917116e22b40848a4b04c625fc3c7843307060f3405b80d1028e3f540c940b180061db43c18011131a22bc4a68a270bd239dc72e8c8b02a608cc11d832905a50286200862c813b0c4c2e440958da21722026c3ff01dd006e18b85c8802705cc4c940119322004402780a1130e004c00d402d8b46126409687b4803726bc52d8b8e802702744c6804d0bd2025432a801b00061da400880a1130e013c3c1869f005a0aec316811d12fe0d7421982e50026244c43d8ed10c1608cc24a82231b162622050c57501290276016804f0022201c36d4095809e25a40088853005a004406583ff009a292c001898d0d3e16841d7895312262dac4d78089a15201ae65a813f01d2044c005404f9456000a026c02d007706744c9402d93222634001803b009a2a7c4ac8873129a289c45b802d12d215b42cd81d7002a260c00882bb0eda01ac4c3862d07d225fc21980b920f200e41b181870186013c40d85e90cf610d2035c02d0249013e3b6897f06ba1b22026c011000600544c183ff005a05aa01dc0030022264c00a89830063100428c402d932200b44c98003002a260c0088031135e32d42b88b8f130d00c64c6869f10a6366c4c6402d8252000c00a898300220de40b94029816e09aa008c003005226344bd82bb00120d5400880ad1cad0046018897b002200a400182bb06aa00544c1899106961ea401d8003131a1e0c016869f0472024471a894d12b2254c4aa88ad12263a0406680bd0596013403584c50c2101365138003131a17ac2f68cfd1246206435881e2806326340088029000626443d48015130604cc1a587a9006200ee403812a8063000c3d4859b0da900b634f80d114ca279474040299326000c00a8983005a00a41f7897f130e000c15d8433002a260c4c8897b06ae1e3c4c682850bd203e400882390122195401986b3016e033401886a10d1a086c45d891310f6183c28b8a3c8063000c3c7898d0bd2004c768890f122622dc1e6821b02f21264027402d932619bc4c840298a322642008c97b000600544c18991057600241a5802d132600c41db81fb0052261c01d8011011100ee0568ac104b207042a14011800610cc1aa898d04720df4166804d0022310c451857f0542273445b859f160a221405281a319f100a60018015130600c40fd8991076e25ec01689930f06263434f82bb06aa0d2c004803b015a124c1f6897f012a00a40018015130607ec1db834b0922197c1db85671312177c09f90270aae0c02014c98d093625ec11c8091000617a436a8655133a14cc0144095876e07ec056897b016e020c74088a9138218fc2b3865f04e626241d283c904b2135a01dc003002a260c0fd83b706962634166858f0b3a00ec044c97f07e601662428a868077263411c835506fa228c4e6800308662c140088c43054a02940d18868806325ec016899300061e0c15d8355002a260c4c8834b001226340488e57153e02b44a6895912a607cc45b8a27115a244c7408571130e18fc32f803112fe0fb47858a870082090423e403188660d341ac843704560f3483c82a50dc202840a88867125900b60018015130626444018fd5041900962c2819280070554001803b04e9000e4bd8025029e00ec0168003131a00c42cd80590d221edc4ac88ad07820aea02cc009073e03140eb859b132225f402e84d3114622ac4d9887112a615b40c08989028e1094044897f0af2111418784f5068a048c1f085bb036e0dd429c8075001627bc02c4089818a075c2cd818101221e2405c8859029a0d3c341868b0b9620742f484350ae6212a024c18907b90116078800a806300ec0168403004a053c001898d006225fc22283711d9a079c0fb80750d6e0abc1ba83dd071a002a018c03113221a44201846b0f120d5c4d8894d12b225544ab89cd116e22b4471890900923b340e381e703ee0ccc03a800905760bcc1ab809100ba3a7467280bb01920df411782351b7e141c02286510ca629ea024c4030836112c22685e300b607dc0a3818f016e0172022c0b105fe0aaa018c40309a60cb40a24025811225ec4b4809d005a053c01d8003131a00c4380814f0f5200ec0168ecb008a25fc2bc8445061e13d4766828f03fa0e740f589870dfa0abc3b1837507ba) (ReplayFast.packedGroup 6 0xa109ca69000508363ac80028417004440842079422000a100c461000507f632e800283eb20e400141f1913e000a0f2c5f50005078e3de800283c31dec00141df90b6000a0edc7d50005075e3ba800283a3217400141cf9b3a000a0e5c3f10005043608680028383077c00141bd8ac6000a01ec03d000506de2d48002836b133400141ad84f6000a0d5c3b1000506a685c8002834b0f6400141a39452000a0ceca01000506665958002832f202c001418f9e8e000a0c3c50d00050616279800283032bf4001417f9c5a000a0bdce99000505e66b6800282ef136c00141739ade000a0b5ccaf000505564ad800282a300442f9414f96f2000a0a6cb290005052e35680028293189400141458c32000a0a0c247000504d635f80028267129c001412d8c3a000a095c4ad0005049630f800282471884001411d8c4e000a08dc6290005044e2fc800282230eec00141098cc2000a076c2570005034e4bd807380e601f600180ed0bea19745948a111356002a039c0030bea197459482571d5609cc52d8308809f000c32e8ff31d960a743718490805b292c56084030326281c0278591154e1772014c447068e149c0a04015800611b42fa865b02be224435a40138aa6000a008c6030007002400a901912fa004c0018a2b005200540088ecb005a0b3c088810912d2198c2b58ed30a7a05c406d82431f261d14039402d822625ec1aa898d002617a400186bb01a600a400a89930f06166c71a893d129a25644a98517116e289c4568913078225a432a8ed700fa25fc219822b069a10dc32183cd0dba052c181802d124501f60018a2b00220c3c29e817104860ac4039401392fa000c089897b0d7601f400a8993021225a47648011000628ac16780150a4a14f40b88013027204d476689511c5e070c26885ce80fb0d544c6800301a600a400a80110f521e0c71a894d12b2273445b8a27115a0f044b4811b12fe10cc115834d1cca10dc32183cd0cda3b4c4c485a7029601f44a880cd01fa0bfc10b83a68237000c5158011002a18f417a85d50022084c10c4113800628ac00883c281a7034c084c5770029041e02d82f081f7100c543844301f5012620181e703ee0ccc5438075055e012417640ff879a312c73240d392d2005480c8ac1190e15ac00a40518c5e020c03040298a62406400ac029130e33c400180151306004452580d3002200644bd898d00061e0c15d800906aa03fc06885a1020e25fc08481131322126c2b3898900a217a432a860907ee146c28e8235047a046c345887c823725d453240518022000c00a898314960474765849100a2046a08ec3c913dd046e3a7865f0d4a0cec2848469037e070c63b4113800610cc1aa8091131a1a446f585e3129a256445b8a27115a0d34115840700f90426001897f086625ec06883550f52263400a89830022201c6838f2911ca25342f18235047a22dc513814b069a0bfc21b4107802200644bd80ff0b420344001801513061e0c525898d0686087c457895311e2244c2d240ff802200644bd82bb06aa000c3c187a9012200544c18a4b131a100c0978ecd0196087c20d8f29011225fc2f189b1159625342c081a7116e289c1a6822b080e25ac2b38235181d022652584031d9a3b2c004808b08822a1c041863900b61c64820402b8056002a030c1990326018c030815902ba135c044800a81f7016c320825d085903ce28a85e481a7034c4c940ef8a2a1782016c69d005903a64e682c1172a2622044c7a3076501ce008853b00e62f34177407d97a2052c181404f971618bc044403b9d960c3c0504029809e00ec380802905ce0044001898d1496036403e866b0d76034c79482bb132625ec1aa87831bd625344a988b7144e244c074897f08660d3466685e3080e052c0a6830311ca00b430680cd19f903a600180111496034c4c9878301b20c3c766841b08822a1c645820305ea0b42069c805098d00a60018015002200a44c1899301870b3c40284ca805300444c18009078602b401440a181160224022c0df0089022e31784b50f4a1e8c03184d6805325ec008803b000626346f5894d12b222b4045830f057625a44df83c10051022e4bd89cd144e22dc001801112fe05ec15d40898332064c0308159001501f6008840300f900ee001803b145501f619880d28077264401d8807002230f4525849104b201f400185df038640ac2e2407d900e292c12c8e2e80a311240fa403b9322004401d82bb00120f0c4b480512006197c0458e2e80a325ec1aa89691d3a000c3b68807002230f43c1898d0a6217a432a84bd0ade2624044807d0782031445188ab1152273445b89fb10e2270476b80a112fe10a45448051038e0f7427e814702fd02862198b05191202841e64089931a19542f4835500061e0c0088403061e0224062897f114622a42648433139a22dc4e0841f0c9a0f3476b80a181fe099c0a6906a80fb1494403807c8117201c28489f48113022c201407d83f609ac12c82311b2900ce03a82af07b9004e13984828023004400180330f062634009870105ce00544c1869505761db4044862d009a0fa4587897f129a254c219835d116e289c48985e307960d8c20383590456052c0a6807d1d1236bc1648f22811300cc15d801100062634009870105ce1a544bd823906aa3ccc5878e8112a602dc4898e190c25)) (q (ReplayFast.packedGroup 6 0x274116407d931213542688171001605842e888c3028e05944bf878f086603fa009c00109aa28ac009807c811f0c4412e80e3068e023c0f684090661021e05980af032204ec0438066821f03ac12c41098a961a040f281fd03c20af2081c5250a72023c31a8a070206230a078c1fd09aa002c1098273028203c2081c55d022e059a03dc0e304b901a6000847108da0a14069810b002a07940fe814d00f612ec0ef864b00d21914288831711ba152c226807509ae151c2dd407d83fa005403e8285021607943a788d501be0ddc0a0810281bf005406d874f01bd040e444827301e31724186829481bf300c205862a8027005429283eb0025034e11e8000807b262c0aa401383ca1d3c0ba400181aa0002003c27703e900060008007132625f40698379002625fc01e89910e0a25344e680df1306265c5a240df83ca034c0fe814d002a02441aa800708da01fc0d08535028208841ce82d102e23d6c25d81db04ca0a0c09d80fd015e043c1d3876500ea106c2408b3680ff07f400a81e50c8a191c44484bb04ee0b42009c001000e004a01ec46d002a0794272865f02be191432385990976149446a8227057a0ddc06d8c030a7e14e410684d7025a1a02009c03d0af211b40f281fd029a004c0d0814113bd00f62bc846d09ca197c009c1e50c8a0534444807f09750006003803d12fa264c0698379000e004c4c880f112fe037c4c18997058a14c40f281fd04da00044ac89b081e3001c081408f8a4e0f4c11183eb001500f600a846d03ca07f40a68247002603c4119803d011e149c22383470812162c03781b10a2a1772081c46d01e307940fe814d048e0bd401e83d30015038e1a385de80ff01fc46a40df88da00540f281fd029a091c765803d053a0a542938447008209dc1398765089a01d41ce800b016602bc2a381c481ab06e400a4007802a06e4003401580120052055c12b01e2150a00ac0df08da00544c980d50136038c1bc81e503fa0534073811f1aea05fc6bc8fd5015603dc42b40ab8156215a073c1e503fa05342938f5b02fe078206ac0151326037c236897b021607940fe814d01da07c40e8814b0332149c68680d481bf001c0858a2b12d203d40d7817f2006149c10e40158f52005407a80d3000e08bc04880e712fa026c4b48ba106aa159408188a3073227341d1826508da12ec0ed40298212264200ac0f5000e00a423681e503fa0534755814904e604cc7ad800b002a12ec22a8599015e1d9200ac1fd08da079400a81a10c8900a607a800708da07940fe814d1d5600f413984470a4e00a41a38fb30015026e4b4809b1305023e0f28ac1031a215c3b1875b1eb6069401e82310c75001e5158993000e0794047897d1322037c52581fd029a09b4587894d144e04bc0ac86d3086e25fc0d08141044205c47ad890d10ae269412f80750dea135a0d0c1fd03ca07c40a48671026611ca0acc1e503fa0534365800b02e22694367412f848e07940fe8ecb007a0a5442b827302e1037e047897d000e037c11080db0161037e0f281fd0baa07c40a4813301be11cc33886cb02e202c206fc1fd025e3b2c183829509ee09dc13982d1131100f60a4803d0331023e003808f017305040d64097916a025a047c34b03ca197c0a68295053a2a141398041073a002c03a80db1809001e0038992804b149c1f6815d004a28d2003c00701a6039c047822f12fa25a41aa81591322037c1d681a1025a02e20d0c65f100e0cec4e181e5024a293435286e70a1e066403a85bd0bbd05663c183a881d3056c0c840df845e25f45d089b312a6197c38088a3144e0d5404881e50a622f845878def0d061a8c09280df03f610ac074857b12fe2f3c1f681a081bf04ac4d989531146289c3c1809103ca37341d58c5512fe16ac0e58989157e2352047c00701a625f44b4808f078226cc4a98e3501be39a44c840df900e079432f820d042e15bc1e48988811f034c073800712fa0d544b481e5011e264434c8b0f129a07f40a681f1029204cc23986710d96002c074897f02b20dd41f6835e811f039c4be81e50cbe0524095820d0a4e0d2c06f8273052e010c047808704a606561f6815d0329037e0f2865f029204ac10685270016037c129c97f0cbe1e0c0f28261129a22dc51382810ea2094a06fc3ed09c1001e4c9824701a625f44b48007078226cc4a98b0f0d0608e2003c013000e037a111c7a503a903a621980e8800f001c0fe8ecb007a088a06fc1e503fa053406f800a844707f436585ef1bc6172206fc0df044607f401e81991d9607940a6840302b6064c0f381f7008601d413b829681ab0354005427b80ea15f42e140038522000a136cff5000509ae4b980028097199400140118022012a0b6c16d0005098e384800284c30ad4001415f82be000a12fcb330005097613e8002803f007c00142599e2a000a000c011000106e60dc800284af1c4c001413d827a000a12aca73000509464ed8002849f1544001405380a6000a06ac0d50005092e3558002848f3fcc00142458f7e000a120c43d000508f62b480028477180400142398c2e000a11ac25f000508ce2aa800284631f34001422b9ede000a114c5870005088e30a80028243048400140dd81ba000a110ce31000507560ea800280db01b4001411f823e000a085c10b0005086e1e28002843309840014217912a) (q (ReplayFast.packedGroup 6 0x13e000876920f22b246e640458176032421987830756062c228894d12b2218c45b810119d500e605b80450042044c0a089b31f42048a012c0ab0a862afc099802509ae04f47818221008e1bca012c1cf02ba1ccc012403780020d2c2018111036e091c178812b05d2016c3a28043052d00be00082bb04aa03844bf4023862e174a010c9690012017200ace3512b222b454c400d801a1e9405440139cb20002006c15d07da06540118192800f0fb400a40018012000403f8987001a001c1888013003622842ba8969004205fc03940218622045c08580e708da0d1c2dd85bf137214d428a854d0bc1004e03f8007001a0c4408b800103ca0084009807f001a04b4003401392f601fc003800d021e026a003c07f001a039c4c8897d0002261c4c98013130615d44b48007005e09d401b841520c500de4c9807f001a039c00989830002261c00389910aea25f4017896906ce00040f281fd01da3b8c0ce40078002261c2ba8969001a11b403f81e5006e03940fe80ed00e6418c003863902920bdc25d84f1020500de03f8001130e004c4c1857512d20cc44c9800d01ce2644236897d12f6265c008897f0af200cc34c8327096601e44638933046e04c402f847b0836109c43b800700ee02bc7674033847e0142017c97b132e0e2a009c07f001a00bc006807f025e004c525856508da013c01c80330b7612342bc84168067113c2228a4b0aca013c5f98417090d004e019812f00fe292c006856503fa00e42f08013006d00e60fe8a4b0aca11b40f281cd0afa12ec4ee84df0c8900de006807f0aca11b42df85bb006e1782019c07f025e292c006856501ce0d1c2f0808d00fe292c0068565068e1784223846d0b761134049809903fa291c019808301d1004e2cc84ed002500de2a5844d0a16135a009c00103ca06d42758124801b01fc00081e5145600344028117002600860bf81fd0369004e03f8a2b001a006c00089870026201436f401b900a042c16f817f1369004e4b4807f001a28ac40280f913220424061897d0002261c4bd80ad06aa27c445188a9116e1a9c4bf84330f1e0b8c01c81e903a600dc2828329010900360098a2b00fe07940fe80ed00e6052401084f100fa0ff423986710cea047c0068969149601ac65a84bb1dbe1912006c97d002628ac12a897f086607f40f280ed00fa0ff40268001130e264c2d0878300e61a0c3da894d116e256443980c700ae00340ce401392f6264c515897d0002261c0fe80690036004c4bf80cb010e341c4f280b2810f10cc1aa87830eda037c34c87051596178c4a689590b02069c4e688b7144e22b41a68363080e03041c1823708c602940a98e4b02a222341c740138e0225ec3c18a2b010e004c34c87af12b222b404a80b383fa25f41aa8001130e079406885670706262411780b3081605ec0ce40b383fa2fcc14e81d7008223ba04ac07f1456292c0fe83ed01a602cc06b8083044209cc04a86ca8167292c1f680d30c7202ca009c30f0462004a043c97d12f600044c38969010e1a643d789e513e1021e11882388037264c034870103fa1e0c0008a2b03ca134426a801b12fe032c04380df1455032e4be843312f600044c381e512d202b44f88883114603544c4401b89aa134438081fd0002264c0f2801b010f11cc0da401b8f4a07f44bd897d0002261c03f82471d960c3c009801b040a02b414e8a4b0402034c0208abf119901a6515806903fa01fc10f89910696014c26b82450c6101a64be8a2b019625fc219897b00fe26441a581fd0002261c03487550ea21d3c4c484bb110625a45308301087611a2034ca2b0196135403f899101fe07f410f834b00a6085c127812f01e22984100806908d2035c0438160825f000409b40cb8002261c03f899101fe07f467880f107da032a096c31108da042c1a385df0c6616fa08fc0ed03ca0da43664117821604d43e0410f862211b4085800103ca07f40ef8117089a043c0da814b09ae0d1c0de800b0a5e3ecc08f4117862211b408585bb076a0d1c26b410f828205e2084c80502163f543e2402f80e607f40f280ed029213c4073856504c600ba010c0ed03ca07f40a4800106960674010810c82071c8432240e78cbe039a07fc1fd00020794403817681e3201c1a580530196298410086f081cf039c0f284e50412086c2cc40e788da079427282090e0d037e0fe800103ca3b2c12382c7033903563a7828081a7110436040b387da064c2fb8c5b17e6410420840af8da609ea04ec3ed0035023e1fd8f2680ff000480c407d829e33bc538836b02f6002a003c46d0a6a001a039c0ed03e1004e00082471d96004c11d4069869600ca01ec7a50a5632140f581170b8e058c0e2403383fa080453381968037057416e801583ee079c54380328027138c178400181aa000400a81e500e6004c00d846d011d006e00a800100e6004c0d5803d140e28ac402825d0e5e12ec07840138026006c000817f08da034c08581e503fa039c0f881e3023e08840cc83750211006e009846d0002149c08f8015021e2afc4bf81e5020612ec4bd803d132202444be80d300d2076c4c18265132e107410a825a8027004c0008a2b02fe07c411080df1d91004e4be8013097613545158001007a01f43ab81db003601fa03ec1e503fa053425d84d5000225ec01e8355002a01f41398141114a) (ReplayFast.packedGroup 6 0x258c45f894f11c60d346838f63130e0f0c34c82a504f21b0a002c0050006264440380ed005204f40c7834b021a003c362801d003e0942007c0230001001600080f5000e166c00680050032000a006c0010006081c076899100520864135866b033900161f186990009001e0268002800b25544718db2800700240068005000e000c4c390a9001a001c002800e800700045258565097a1bb40018143014e049c2ef400f8aca292c21c400d92d23a140008005000e25a425e86ed200500160048007000a292c4bd800f001a00544c98701100a045c5258051040603ca00ac0010cae0092006c00d12fa030c4c9878306aa024401689870b4230244a68a27002a004c4bf402d8002091c76580c313261e0c36b801512fe10cc21b896512be22d445f894f069a1a1c5878f63053e1a0c0d581ad05d6083c0c280bf00ca09a4834873c802b00041238ecb14960c3c766841b150e322c020873d12ca025c149400f800e001400689910092003a006c00112fa292c08489930f06003436b8657002a39a40708699129a25fc6938a2707da0c746604015800204244c9800d0f0625f452584031d96091c7668089083625fc645896512be22fc4a7834d008e2c3a006c001001a292c10f8991001e00a41a58a610402014c08284af0082019c00a80830282177c14a81c306490056000834b14c2041402080391496005411081910376056c03a82450632293200ac11b052a091418a819102ae11a2007c0151321003600081091326292c31a8ac110ae00343808657004a00b2006ca4b043e26442ef85c5038627e2002c009000225a44bd8007097a11ac4be80ad001a264c07c80c302122014002812113220fbc4bf800108661e3c36b80910dd6101454a88a3131203f451387d70b4e156a006c00112f625f40568969000e12f4006803503f6003c2b78991131200ec09b81b30ab500ee2dc85d9048a095a01ac00d015a25f44b4897b000e00d40078043093a00ec02b897f007a027411840438002195c4b49003004a3b2c201804a806b00343d4897b12fa25a402283c1114627342b78989026e00044c8834b000e00a402980ad12fa12f4021803512fe105c5828a8901fa28cc2ad81c30b7211a41228ee909ad00d60038059000e0d2c029852515c617940d185df1f1a03dc287821d0b8200d415c84d6808726441a58029048e04440db81c1149a143c0214045801a25a40038137132200a40229002801b02b44be896912f6001c10f800d03f6003e2b7804e801b25a48018007043e02b44be896912f61514027800f093a00ec4bf805701f6003202bce6912b222b402e403b989e004a006c403048e3b2c0458061001a08c42a482f10016018c26c400f843e1514027800f0a4a00ec08c897e809f00043c183c1114626cc4e68a2712a632f4067804e8077000410f8657004a00ea00ac001065a0444403801480870004095813d00861a3c2e94051900a1cbc12e404f9b961a1c7b18a40804b000436b87830d32009458784f9129a17745138cbe8097000425e852504be3e340cf818709ae16e45078f4d0ea20872024c0f9005203c200aca4b0052091c06c8731002a1242023c6830cfd01162928f8d0bbe067c2dc81130282083200ac13d0dd1001e2b58015000e15c44c3800108e2042c25e8989084a283c29c817f0f81005600080f5008a140432b897b0122001c25e8993002a166c023854f0d3225344ab8b9705762734484831d06aa15c42b589871da626241f584250a5a283c110800b0b4e175c0e381830a4212a424481d5082d011e0008015097a091c76585710ad6261c769898907d610942968a0f001614e40c2823109ae0acc2cc82eb00e2019200ac5710ad600544c34045800e264407a80d90002134c014834b008a0dbc277839c808b00042698029069612441b784e70dd100f602484030b6a3b2c1238107150d00e600081f307da034c24481f90535001e2b88006806f044c1218122800f002400380f512f6000401c86d7130e25f432b856b0a0200dc1aa89890c6a00f44bf84330f1e004c517896512c61a6c34488bf11c61b0c1948716807b2b8c06d817104420fbc08587c702d600f46c583490082051452340398096264201bc001021609040b682cf0cee3b2c123806d03020ba4032874501b9001e4c38001006e001c38086d70baa264c4be87831c6a140432b894d004a289c76583071915001e0008037000e2644014834b0072264c4be8e35129a289c022841712fe04441238233086e0db484440458ad6262405c8991069600a409e829d008200f61828d8b022609bc0cc803d00e900e60008007005226441a58201006e25ec3b484bd132625f43c18e3506aa25344e688b7144e15ac4c48ed3007225fc219834d0c860f3414f85a7028e15642ad8ea3128e1d4c07e82210016027c116403993220d2c01483050346044c0a08373148e09bc02088cc806f001c010c56b002b18d44c4400792f602b4010801500021b5c056899312fa1e0c2808657004a100c00340258d323482003c00106aa195c28087830dae001c4bf84dd0866004c690804f0b2e259445a88bf17ce23b2003cecb0142091c0238007031216ba010c0ad12f6008400ac99312d2031400a402180522644056897b06c200dc4c9897d0f0600e4010897f07da0092010c9690866013c1d580450041)))) (q (q (ReplayFast.packedGroup 5 0x1161c5800e808712cc007401980320052000c01504320002020c207002900fe4f9800e807b07b400a401b80360cfc000403b8036020201cd0630029002e005819c806f15840074035905e003a018c497001d00be36c8000805b15c4007402b8ace003a013c537001d009625e80008047195c00040218b42003a00ec0d1001d005e00581b712860702009c0150002091c01f802704920a5a007c9870017003c010800a801f000c515800f0039002e0018015130625ec4c9800b016e2b04012800b000600544c8800f14563c7c07580db04d605c40148221041a048c1a380e30bb6153409c872b0495002e0048015140e000c00a89831326005c4be8013132e2d144bf88570442002c0d68001000600543b1875f1456003c25e86ed04de1534011802b027e316c12681bf1d6d00ae42b81990a85008e00a875f10ae048c08e81990da20a2c0be400b802a000c515818d04be0fac0b784d700163c3c138845902d1004e0018015000225ec1aa8983132e264c00b80911456003c0098529031a072425e89b3123a008c376865706fa08444c4401380060054000800f10ae08c40098983132e264c00b897b012228ac005826b041e090c0c28037097a166426b86510dda19e44c486d3096e008c0c680a30ec625fc2108789083a0e1413289210c6d008e001897b06aa260c4cb89930392008c4d980cd017a082c1be4017802a264401480b9002d00863358014803b0c4408b8015001e03e4188825d00f60d1c0ff8a8e802f215c09e820d033234a2007c0150cd6000400189830042003c00b8327003a264c08582bb132e0c7c32b88cb11c62fa434187c70c4615ac0018015145614c44c48ed3060a10940ea40218042005200bc003003a264c4c1816d12f60aec4cb822912fe00041aa81dd083a3d5441a88c704ce26b41be89bf002e02f4105400f800600744c98a2b001e264200ec0150cd60054001801d12f6260c05880b71582009615d8023932e08944df401f8d320c9c5cb401d802a02c405b8ac101d6036c1358003130626444bd82bb005208844cb89bf024626cc0f78110803704a400ac055000d004e0958d290469003e23a8154800f000c4c140059456000e0048005000e003c52585650872262419780030cd6001a007c007016a000a003c96901ea001c08a400d8002135421740078002001425e86ed1d0900164be80050006001c00d8992800f0004001825512fe03b4003801312c6238c6d98683001a3dec0b983bd0ec20dac015811c801b00144c94007800a000c4c98031132100160018005001a00bc00c40058002001c3c18003000a09544bf897d06ba004c32b896512be) (ReplayFast.packedGroup 3 0x44009804700921f04071817e8027001c002800f005a0c44085897d132e25ec047801d004a00ac4c481cd03b21062008c005001e00b4188810b04821f02007c00712fa265c4bd8993005a004c022800f12fe004419386990086231c499899b08f6109c011801a802300142bc80490021004e0028991005a3c7c4be80290026001c0028f1f132625ec1aa89970086231c00b801d007e008401b803513661e1c018895300560d444c481c70871005e00b802b1311005e00280491e3e10e2009c017022206dc61e8012802b00841f1401180660052007c011001d000e00184148097039400a404986620052023c0030c45)) (q (ReplayFast.packedGroup 2 0x8ac4c980b7004200544a988f1004a008c015801f1312073421285590a2e130c013400b801e0044003802d00960004193897d007208ac128840d12fe0d4c4c9841d0f12008c34c8d571a4a178c5cc802f033600ea000c00f132201040768029000209ac00540118032003e0048005001e042c01683110242) (q (ReplayFast.packedGroup 1 0x45c009817f001a0d1c3aa858b02ce01bc01e80ee80270044007802d000a00e4005800700060c4408587c0800f003c0038011005a001400580010352) (ReplayFast.packedGroup 0 0x9001e0044002802d0016000438080410072001c001810b0622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h100 h110 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3304,(R u1 Z15 1),(R u1 Z15 1)⟩,Z803,Z1539,(R Z2537 u97 97)⟩,⟨⟨(R u7 Z343 7),Z3491,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z997 84),Z1636,Z2748⟩,⟨⟨Z499,Z3754,Z499,Z499⟩,(R u7 Z1146 7),(R u36 Z2028 36),Z2859⟩,⟨⟨(R Z675 u30 30),Z4071,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1312 u58 58),(R u37 Z2291 37),Z3105⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z845 65),Z1556,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z392 1),Z3547,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1025,Z1729,Z2772⟩,⟨⟨(R Z540 u67 67),Z3792,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1186,(R u57 Z2080 57),Z2889⟩,⟨(R u7 Z714 7),Z1364,Z2348,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3384,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z887 u20 20),Z1581,Z2636⟩,⟨⟨Z450,Z3610,Z450,Z450⟩,(R Z1073 u69 69),(R u44 (R u36 Z1820 36) 44),Z2797⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3837,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u84 Z1221 84),(R (R Z2168 u110 110) u122 122),(R u57 Z2922 57)⟩,⟨(R u71 Z749 71),Z1397,Z2415,(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨⟨Z290,Z3443,Z290,Z290⟩,Z910,Z1601,(R u84 Z2686 84)⟩,⟨⟨Z476,Z3670,Z476,Z476⟩,Z1120,(R u37 Z1912 37),(R Z2829 u39 39)⟩,⟨⟨Z638,Z3883,Z638,Z638⟩,(R u57 Z1251 57),(R Z2221 u108 108),(R u121 Z2943 121)⟩,⟨Z777,Z1496,(R Z2485 u110 110),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3311 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z808,Z1543,Z2560⟩,⟨⟨(R u71 Z362 71),Z3503,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1003 84),(R Z1653 u92 92),Z2757⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,(R u71 Z1161 71),Z2051,Z2866⟩,⟨⟨Z680,(R (R Z4144 u60 60) u124 124),Z680,Z680⟩,Z1320,(R u101 Z2322 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),Z1560,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z418 65),Z3568,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1046 u5 5),Z1756,Z2781⟩,⟨⟨Z546,Z3821,Z546,Z546⟩,Z1198,(R u121 Z2100 121),Z2900⟩,⟨(R u7 Z722 7),Z1378,Z2385,Z3158⟩⟩,⟨⟨⟨Z261,Z3390,Z261,Z261⟩,Z895,Z1585,Z2643⟩,⟨⟨Z454,Z3616,Z454,Z454⟩,Z1077,(R u36 Z1841 36),Z2801⟩,⟨⟨Z602,Z3866,Z602,Z602⟩,(R u84 Z1225 84),(R u44 Z2175 44),(R u57 Z2926 57)⟩,⟨Z761,(R Z1468 u30 30),Z2424,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3449,(R Z298 u69 69),(R Z298 u69 69)⟩,Z935,Z1605,(R u37 Z2710 37)⟩,⟨⟨Z480,Z3701,Z480,Z480⟩,Z1124,Z1931,Z2834⟩,⟨⟨(R Z647 u69 69),(R (R Z3957 u60 60) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1270 121),(R u44 Z2227 44),(R u57 Z3010 57)⟩,⟨Z788,Z1527,(R u57 Z2490 57),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3317,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z814 1),Z1547,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z366 71),Z3521,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1015 84),(R Z1657 u92 92),Z2764⟩,⟨⟨Z522,Z3776,Z522,Z522⟩,(R u71 Z1169 71),(R (R Z2058 u100 100) u103 103),(R Z2881 u64 64)⟩,⟨⟨(R Z700 u110 110),(R (R Z4162 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R Z1337 u92 92) u122 122),Z2339,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z141,Z3338,Z141,Z141⟩,Z869,Z1565,Z2615⟩,⟨⟨(R u65 Z428 65),Z3574,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1054,(R (R Z1761 u97 97) u100 100),Z2788⟩,⟨⟨Z567,Z3826,Z567,Z567⟩,(R u84 Z1209 84),Z2117,Z2907⟩,⟨(R u71 Z733 71),Z1386,Z2398,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3415,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z902 84),Z1590,Z2647⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,(R Z1097 u30 30),(R u101 Z1891 101),Z2805⟩,⟨⟨(R Z621 u5 5),Z3875,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1232,Z2196,(R u121 Z2935 121)⟩,⟨Z768,(R Z1472 u30 30),(R Z2433 u103 103),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3456,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z945 84),Z1623,(R u101 Z2729 101)⟩,⟨⟨Z484,Z3710,Z484,Z484⟩,Z1128,(R u101 Z1937 101),Z2841⟩,⟨⟨Z653,Z4000,Z653,Z653⟩,(R u121 Z1277 121),(R u44 (R u36 Z2234 36) 44),(R u57 Z3014 57)⟩,⟨Z795,Z1531,(R u57 Z2503 57),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3322,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z827 1),Z1552,Z2579⟩,⟨⟨(R u71 Z370 71),Z3528,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u84 Z1020 84) u92 92),(R u36 Z1724 36),Z2768⟩,⟨⟨Z529,Z3784,Z529,Z529⟩,(R u71 Z1175 71),(R u57 Z2067 57),(R Z2885 u64 64)⟩,⟨(R Z704 u110 110),Z1341,Z2344,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3372,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z882,Z1571,Z2626⟩,⟨⟨Z441,Z3591,Z441,Z441⟩,Z1064,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2793⟩,⟨⟨Z583,Z3830,Z583,Z583⟩,(R u84 Z1215 84),Z2152,Z2911⟩,⟨(R u71 Z742 71),(R Z1391 u92 92),Z2409,Z3186⟩⟩,⟨⟨⟨Z285,Z3430,Z285,Z285⟩,(R u84 Z906 84),Z1595,(R u36 Z2659 36)⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,(R Z1102 u30 30),Z1905,Z2813⟩,⟨⟨Z631,Z3879,Z631,Z631⟩,(R u57 Z1244 57),(R Z2217 u108 108),(R u121 Z2939 121)⟩,⟨Z772,Z1487,Z2470,Z3239⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3471,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z952 84),(R (R Z1630 u30 30) u64 64),(R u101 Z2740 101)⟩,⟨⟨Z488,Z3746,Z488,Z488⟩,(R u7 Z1139 7),Z2011,Z2850⟩,⟨⟨Z659,Z4017,Z659,Z659⟩,Z1288,Z2276,(R u121 Z3038 121)⟩,⟨Z799,Z1535,(R u121 Z2523 121),Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3305,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z804,Z1540,Z2541⟩,⟨⟨(R u7 Z344 7),Z3495,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z999 84),Z1641,Z2753⟩,⟨⟨Z503,Z3756,Z503,Z503⟩,(R u7 Z1148 7),(R u36 Z2029 36),Z2860⟩,⟨⟨(R Z676 u30 30),(R (R Z4076 u60 60) u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1313 u30 30) u58 58),(R u37 Z2294 37),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z847 65),Z1557,Z2590⟩,⟨⟨(R u1 Z396 1),Z3563,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1028,Z1731,Z2773⟩,⟨⟨(R Z541 u67 67),Z3809,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1191,(R Z2086 u33 33),Z2892⟩,⟨(R u7 Z716 7),Z1365,Z2349,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3385,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u84 Z891 84),Z1582,Z2639⟩,⟨⟨Z451,Z3613,Z451,Z451⟩,(R Z1074 u69 69),(R u44 (R u36 Z1829 36) 44),Z2798⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z3841,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1222,(R (R (R Z2169 u108 108) u110 110) u122 122),(R u57 Z2923 57)⟩,⟨(R u71 Z751 71),Z1400,Z2418,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z293,Z3445,Z293,Z293⟩,Z915,Z1602,(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z477,Z3674,Z477,Z477⟩,Z1121,(R u37 Z1913 37),(R Z2830 u39 39)⟩,⟨⟨Z641,Z3884,Z641,Z641⟩,(R u57 Z1253 57),Z2222,(R u121 Z2944 121)⟩,⟨Z778,Z1497,(R Z2486 u108 108),Z3251⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z3312 u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z809,Z1544,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3505,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1006 84),(R Z1654 u92 92),Z2758⟩,⟨⟨(R Z515 u3 3),Z3763,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1163 71),Z2052,Z2869⟩,⟨⟨Z684,(R (R Z4150 u60 60) u124 124),Z684,Z684⟩,Z1322,(R Z2325 u110 110),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3334,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z856 65),Z1562,Z2594⟩,⟨⟨(R u65 Z421 65),Z3569,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1049 u5 5),Z1757,Z2783⟩,⟨⟨Z547,Z3823,Z547,Z547⟩,Z1202,(R u121 Z2102 121),Z2901⟩,⟨(R u7 Z723 7),Z1381,Z2388,Z3166⟩⟩,⟨⟨⟨Z263,Z3395,Z263,Z263⟩,Z897,Z1586,Z2644⟩,⟨⟨Z456,Z3617,Z456,Z456⟩,Z1080,(R u37 Z1876 37),Z2802⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,(R u84 Z1226 84),(R u44 Z2177 44),(R u57 Z2927 57)⟩,⟨Z762,(R Z1469 u30 30),Z2427,Z3211⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3451,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z938 u3 3) u20 20),Z1606,(R u37 Z2712 37)⟩,⟨⟨Z481,Z3703,Z481,Z481⟩,Z1125,(R u101 Z1932 101),Z2836⟩,⟨⟨(R Z649 u69 69),Z3974,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1271 121),(R u44 (R u36 Z2228 36) 44),(R u57 Z3011 57)⟩,⟨Z790,Z1528,(R u57 Z2493 57),Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3318,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z817 1),Z1548,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z367 71),Z3524,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u84 Z1017 84) u92 92),(R Z1658 u92 92),Z2765⟩,⟨⟨Z523,Z3778,Z523,Z523⟩,(R u71 Z1171 71),(R (R Z2059 u100 100) u103 103),Z2882⟩,⟨⟨(R Z701 u110 110),(R (R Z4165 u60 60) u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,(R (R Z1338 u92 92) u122 122),Z2341,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3339,(R u36 Z154 36),(R u36 Z154 36)⟩,Z871,Z1566,Z2616⟩,⟨⟨(R u65 Z430 65),Z3575,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1056,(R (R Z1762 u97 97) u100 100),Z2790⟩,⟨⟨Z573,Z3827,Z573,Z573⟩,Z1210,Z2124,Z2908⟩,⟨(R u71 Z736 71),(R Z1388 u92 92),Z2401,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3425,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z903 84),Z1591,Z2648⟩,⟨⟨Z460,Z3645,Z460,Z460⟩,(R Z1098 u30 30),(R u101 Z1892 101),Z2806⟩,⟨⟨(R Z625 u5 5),Z3876,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1235,Z2207,(R u121 Z2936 121)⟩,⟨Z769,Z1473,(R Z2434 u103 103),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3458,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z947 84),(R Z1627 u30 30),(R u101 Z2732 101)⟩,⟨⟨Z485,Z3713,Z485,Z485⟩,Z1129,(R u101 Z1938 101),Z2843⟩,⟨⟨Z654,Z4001,Z654,Z654⟩,(R u121 Z1279 121),(R u44 Z2236 44),(R u57 Z3015 57)⟩,⟨Z796,Z1532,(R Z2511 u33 33),Z3263⟩⟩⟩,⟨⟨⟨⟨Z61,Z3323,Z61,Z61⟩,(R u1 Z830 1),Z1553,Z2580⟩,⟨⟨Z386,Z3531,Z386,Z386⟩,(R (R u84 Z1021 84) u92 92),(R u36 Z1726 36),Z2769⟩,⟨⟨Z531,Z3786,Z531,Z531⟩,Z1177,(R u57 Z2070 57),Z2886⟩,⟨(R u7 Z707 7),Z1348,Z2345,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z178,Z3373,Z178,Z178⟩,Z883,Z1572,Z2627⟩,⟨⟨Z443,Z3593,Z443,Z443⟩,Z1067,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2794⟩,⟨⟨(R Z593 u92 92),Z3832,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1217,(R (R (R Z2164 u108 108) u110 110) u122 122),(R u57 Z2919 57)⟩,⟨(R u71 Z745 71),(R Z1392 u92 92),Z2411,Z3188⟩⟩,⟨⟨⟨Z287,Z3433,Z287,Z287⟩,Z907,Z1597,Z2674⟩,⟨⟨Z470,Z3665,Z470,Z470⟩,Z1111,(R u37 Z1906 37),Z2815⟩,⟨⟨Z632,Z3880,Z632,Z632⟩,(R u57 Z1245 57),(R Z2218 u108 108),(R u121 Z2940 121)⟩,⟨Z773,Z1490,(R (R Z2482 u108 108) u110 110),Z3240⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3477,(R u7 Z337 7),(R u7 Z337 7)⟩,Z958,(R (R Z1632 u30 30) u64 64),(R u101 Z2742 101)⟩,⟨⟨Z490,Z3749,Z490,Z490⟩,(R u7 Z1141 7),(R u36 Z2022 36),(R Z2855 u103 103)⟩,⟨⟨Z665,(R (R Z4031 u60 60) u124 124),Z665,Z665⟩,Z1302,(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨Z800,Z1536,(R u121 Z2525 121),Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3306,(R u65 Z21 65),(R u65 Z21 65)⟩,Z805,Z1541,Z2548⟩,⟨⟨Z360,Z3500,Z360,Z360⟩,(R u84 Z1000 84),Z1642,Z2754⟩,⟨⟨Z505,Z3757,Z505,Z505⟩,(R u7 Z1149 7),(R u36 Z2030 36),Z2862⟩,⟨⟨(R Z677 u30 30),Z4132,(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R Z1314 u30 30) u58 58),(R u101 Z2317 101),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),Z1558,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3564,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1032,Z1732,Z2776⟩,⟨⟨(R Z544 u67 67),Z3816,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1196,(R u121 Z2093 121),Z2896⟩,⟨(R u7 Z719 7),Z1366,Z2351,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z247,Z3386,Z247,Z247⟩,(R u84 Z892 84),Z1583,Z2641⟩,⟨⟨Z452,Z3614,Z452,Z452⟩,(R Z1075 u69 69),(R u44 (R u36 Z1832 36) 44),Z2799⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z3854,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1223,Z2170,(R u57 Z2924 57)⟩,⟨Z754,Z1406,Z2420,(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3446,(R Z295 u69 69),(R Z295 u69 69)⟩,Z917,Z1603,Z2700⟩,⟨⟨Z478,Z3675,Z478,Z478⟩,Z1122,(R u37 Z1914 37),(R Z2832 u39 39)⟩,⟨⟨Z644,Z3886,Z644,Z644⟩,(R u121 Z1265 121),(R u44 Z2224 44),(R (R u121 Z2945 121) u122 122)⟩,⟨Z780,Z1498,(R (R Z2487 u108 108) u110 110),Z3252⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3315 u124 124),Z35,Z35⟩,Z810,Z1545,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z364 71),Z3506,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1008 84),(R Z1655 u92 92),Z2760⟩,⟨⟨(R Z519 u3 3),Z3774,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1165 71),Z2053,Z2875⟩,⟨⟨Z690,(R (R Z4155 u60 60) u124 124),Z690,Z690⟩,Z1331,Z2332,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,Z1563,Z2607⟩,⟨⟨(R u65 Z424 65),Z3570,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1050,Z1758,Z2784⟩,⟨⟨(R u44 Z559 44),Z3824,(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1203 u20 20),(R u121 Z2106 121),Z2903⟩,⟨(R u7 Z725 7),Z1384,Z2392,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z264,Z3397,Z264,Z264⟩,Z899,Z1588,Z2645⟩,⟨⟨Z457,Z3618,Z457,Z457⟩,Z1083,(R u37 Z1885 37),Z2803⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R u84 Z1227 84),Z2183,(R u57 Z2928 57)⟩,⟨Z764,(R Z1470 u30 30),(R Z2430 u103 103),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3452,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z940 u3 3) u20 20),Z1611,(R u37 Z2716 37)⟩,⟨⟨Z482,Z3706,Z482,Z482⟩,Z1126,(R u101 Z1934 101),Z2837⟩,⟨⟨(R Z651 u69 69),(R (R Z3977 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1274 121),(R u44 Z2230 44),(R u57 Z3012 57)⟩,⟨Z791,Z1529,(R u57 Z2497 57),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3319,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z821 1),Z1550,Z2568⟩,⟨⟨(R u71 Z368 71),Z3525,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u84 Z1018 84) u92 92),Z1712,Z2766⟩,⟨⟨Z525,Z3780,Z525,Z525⟩,(R u71 Z1172 71),(R (R Z2060 u100 100) u103 103),(R Z2883 u64 64)⟩,⟨⟨(R Z702 u110 110),(R (R Z4166 u60 60) u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,(R Z1339 u122 122),Z2342,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3341,(R u36 Z156 36),(R u36 Z156 36)⟩,Z873,Z1568,Z2618⟩,⟨⟨Z436,Z3579,Z436,Z436⟩,Z1058,Z1765,Z2791⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,Z1212,(R u44 Z2130 44),Z2909⟩,⟨(R u71 Z739 71),(R Z1389 u92 92),(R Z2404 u39 39),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3427,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u84 Z904 84),Z1592,(R u36 Z2650 36)⟩,⟨⟨Z462,Z3654,Z462,Z462⟩,(R Z1100 u30 30),(R u101 Z1901 101),Z2808⟩,⟨⟨Z628,Z3877,Z628,Z628⟩,(R u57 Z1239 57),Z2211,(R u121 Z2937 121)⟩,⟨Z770,Z1475,Z2435,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3467,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z948 84),(R (R Z1628 u30 30) u64 64),(R u101 Z2736 101)⟩,⟨⟨Z486,Z3715,Z486,Z486⟩,(R u7 Z1132 7),(R u101 Z1941 101),Z2845⟩,⟨⟨Z656,Z4011,Z656,Z656⟩,(R u121 Z1280 121),(R u44 (R u36 Z2238 36) 44),(R u121 Z3036 121)⟩,⟨Z797,Z1533,(R u121 Z2516 121),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,Z1554,Z2586⟩,⟨⟨Z387,Z3534,Z387,Z387⟩,(R (R u84 Z1022 84) u92 92),(R u36 Z1727 36),Z2770⟩,⟨⟨Z535,Z3787,Z535,Z535⟩,Z1182,(R u57 Z2074 57),Z2887⟩,⟨(R u7 Z710 7),Z1362,Z2346,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3380,(R u84 Z179 84),(R u84 Z179 84)⟩,Z884,Z1579,Z2630⟩,⟨⟨Z446,Z3594,Z446,Z446⟩,(R Z1070 u69 69),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2795⟩,⟨⟨(R Z594 u108 108),Z3833,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u84 Z1219 84),(R (R (R Z2166 u108 108) u110 110) u122 122),(R u57 Z2920 57)⟩,⟨(R u71 Z746 71),Z1393,Z2412,Z3193⟩⟩,⟨⟨⟨Z288,Z3434,Z288,Z288⟩,Z908,Z1598,(R u84 Z2677 84)⟩,⟨⟨Z472,Z3666,Z472,Z472⟩,Z1112,(R u37 Z1907 37),Z2817⟩,⟨⟨Z635,Z3881,Z635,Z635⟩,(R u57 Z1248 57),(R Z2219 u108 108),(R u121 Z2941 121)⟩,⟨Z774,Z1494,(R (R Z2483 u108 108) u110 110),Z3241⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3488,(R u7 Z340 7),(R u7 Z340 7)⟩,Z961,Z1634,(R u101 Z2745 101)⟩,⟨⟨Z493,Z3752,Z493,Z493⟩,(R u7 Z1143 7),(R u36 Z2023 36),(R Z2856 u103 103)⟩,⟨⟨Z667,(R (R Z4047 u60 60) u124 124),Z667,Z667⟩,(R (R Z1310 u30 30) u58 58),(R u37 Z2281 37),(R u121 Z3040 121)⟩,⟨Z801,Z1537,(R u121 Z2529 121),Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3310,(R u65 Z22 65),(R u65 Z22 65)⟩,Z807,Z1542,Z2554⟩,⟨⟨(R u71 Z361 71),Z3501,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1002 84),Z1646,Z2755⟩,⟨⟨Z509,Z3759,Z509,Z509⟩,(R u71 Z1158 71),Z2031,Z2863⟩,⟨⟨(R Z678 u30 30),(R (R Z4137 u60 60) u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1319,(R u101 Z2320 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z851 65),Z1559,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z415 65),Z3566,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1038,Z1755,Z2780⟩,⟨⟨(R Z545 u67 67),Z3820,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1197,(R u121 Z2096 121),Z2897⟩,⟨(R u7 Z720 7),Z1367,Z2382,Z3155⟩⟩,⟨⟨⟨Z259,Z3388,Z259,Z259⟩,(R u84 Z894 84),Z1584,Z2642⟩,⟨⟨Z453,Z3615,Z453,Z453⟩,Z1076,(R u44 (R u36 Z1836 36) 44),Z2800⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,Z1224,(R u44 Z2174 44),(R u57 Z2925 57)⟩,⟨Z758,Z1447,Z2421,(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3447,(R Z296 u69 69),(R Z296 u69 69)⟩,Z932,Z1604,(R u37 Z2703 37)⟩,⟨⟨Z479,Z3677,Z479,Z479⟩,Z1123,(R u37 Z1915 37),Z2833⟩,⟨⟨(R Z646 u69 69),Z3945,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1268 121),(R u44 (R u36 Z2225 36) 44),Z2999⟩,⟨Z787,Z1499,Z2488,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3316 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1546,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z365 71),Z3519,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1012 84),Z1656,Z2762⟩,⟨⟨Z520,Z3775,Z520,Z520⟩,(R u71 Z1167 71),Z2057,(R Z2880 u64 64)⟩,⟨⟨Z699,(R (R Z4159 u60 60) u124 124),Z699,Z699⟩,(R (R Z1336 u92 92) u122 122),Z2335,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z87,Z3337,Z87,Z87⟩,Z864,Z1564,Z2610⟩,⟨⟨(R u65 Z427 65),Z3572,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1051,(R (R Z1760 u97 97) u100 100),Z2786⟩,⟨⟨(R u44 Z561 44),Z3825,(R u44 Z561 44),(R u44 Z561 44)⟩,(R Z1205 u20 20),(R u121 Z2109 121),Z2906⟩,⟨Z728,Z1385,Z2394,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z267,Z3412,Z267,Z267⟩,(R u84 Z901 84),Z1589,Z2646⟩,⟨⟨Z458,Z3619,Z458,Z458⟩,Z1089,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2804⟩,⟨⟨Z611,Z3874,Z611,Z611⟩,Z1228,Z2188,(R (R u57 Z2929 57) u58 58)⟩,⟨Z765,(R Z1471 u30 30),(R Z2432 u103 103),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3454,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z944 84),Z1614,Z2722⟩,⟨⟨Z483,Z3707,Z483,Z483⟩,Z1127,(R u101 Z1935 101),Z2839⟩,⟨⟨Z652,Z3999,Z652,Z652⟩,(R u121 Z1276 121),(R u44 (R u36 Z2232 36) 44),(R u57 Z3013 57)⟩,⟨Z794,Z1530,(R u57 Z2499 57),Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3321,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),Z1551,Z2574⟩,⟨⟨(R u71 Z369 71),Z3527,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1019 84),(R u36 Z1723 36),Z2767⟩,⟨⟨Z526,Z3783,Z526,Z526⟩,(R u71 Z1174 71),Z2064,(R Z2884 u64 64)⟩,⟨(R Z703 u110 110),(R (R Z1340 u92 92) u122 122),Z2343,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3353,(R u36 Z159 36),(R u36 Z159 36)⟩,Z881,Z1569,Z2619⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,Z1060,(R u36 Z1773 36),Z2792⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,(R u84 Z1213 84),(R Z2142 u58 58),Z2910⟩,⟨(R u71 Z740 71),(R Z1390 u92 92),(R Z2408 u39 39),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z284,Z3428,Z284,Z284⟩,(R u84 Z905 84),Z1594,(R u36 Z2653 36)⟩,⟨⟨Z467,Z3661,Z467,Z467⟩,(R Z1101 u30 30),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2811⟩,⟨⟨Z629,Z3878,Z629,Z629⟩,(R u57 Z1242 57),Z2214,(R u121 Z2938 121)⟩,⟨Z771,Z1476,(R Z2459 u64 64),Z3237⟩⟩,⟨⟨⟨Z334,Z3469,Z334,Z334⟩,(R u84 Z950 84),(R (R Z1629 u30 30) u64 64),(R u101 Z2738 101)⟩,⟨⟨Z487,Z3719,Z487,Z487⟩,(R u7 Z1135 7),(R Z1957 u110 110),Z2847⟩,⟨⟨Z657,(R (R Z4014 u60 60) u124 124),Z657,Z657⟩,Z1282,(R u44 (R u36 Z2241 36) 44),(R u121 Z3037 121)⟩,⟨Z798,Z1534,(R u121 Z2519 121),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),Z1555,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z389 1),Z3545,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1023,(R u36 Z1728 36),Z2771⟩,⟨⟨Z538,Z3789,Z538,Z538⟩,Z1184,(R u57 Z2076 57),Z2888⟩,⟨(R u7 Z713 7),Z1363,Z2347,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3382,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z885 u20 20),Z1580,Z2632⟩,⟨⟨Z447,Z3596,Z447,Z447⟩,(R Z1072 u69 69),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2796⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z3835,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u84 Z1220 84),(R (R Z2167 u108 108) u122 122),(R u57 Z2921 57)⟩,⟨(R u71 Z748 71),Z1395,Z2414,Z3199⟩⟩,⟨⟨⟨Z289,Z3439,Z289,Z289⟩,Z909,Z1600,(R u84 Z2680 84)⟩,⟨⟨Z473,Z3668,Z473,Z473⟩,Z1117,(R u37 Z1910 37),Z2824⟩,⟨⟨Z637,Z3882,Z637,Z637⟩,(R u57 Z1250 57),(R Z2220 u108 108),(R u121 Z2942 121)⟩,⟨Z775,Z1495,(R (R Z2484 u108 108) u110 110),Z3246⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3489,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z969 u67 67),Z1635,(R u101 Z2746 101)⟩,⟨⟨Z496,Z3753,Z496,Z496⟩,(R u7 Z1145 7),Z2025,(R Z2858 u103 103)⟩,⟨⟨(R Z673 u30 30),(R (R Z4062 u60 60) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1311 u30 30) u58 58),(R u37 Z2285 37),(R u121 Z3041 121)⟩,⟨Z802,Z1538,(R u121 Z2532 121),Z3300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
