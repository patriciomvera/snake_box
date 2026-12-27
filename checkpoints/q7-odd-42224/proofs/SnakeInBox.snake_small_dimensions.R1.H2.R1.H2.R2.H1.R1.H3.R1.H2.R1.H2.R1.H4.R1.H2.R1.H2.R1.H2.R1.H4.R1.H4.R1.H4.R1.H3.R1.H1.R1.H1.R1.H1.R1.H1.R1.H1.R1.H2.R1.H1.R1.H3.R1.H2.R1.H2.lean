import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2468493 : Store4 := (node (node (node (node (node (lf 155655) (lf 12819243183) (lf 53332690001951) (lf 3260747)) (node (lf 10805715085) (lf 35738356211759) (lf 9076870068535266394310) (lf 13087473688)) (node (lf 120407194820755) (lf 360328107062231048) (lf 140203907735783) (lf 13422362691)) (node (lf 319523) (lf 5839151123) (lf 16980590780) (lf 319523))) (node (node (lf 107761535877253) (lf 132503030849709) (lf 1843297) (lf 3309923)) (node (lf 12013756563) (lf 140200551833775) (lf 15638257865) (lf 109961632350236)) (node (lf 2080595991) (lf 876635) (lf 1085498367650955440) (lf 17046683715)) (node (lf 10847144907794593103878) (lf 52232641372183) (lf 3162371) (lf 10847144907794593103878))) (node (node (lf 13490004101) (lf 12282388627) (lf 6913040483) (lf 11543830572)) (node (lf 87421443301523) (lf 565315) (lf 68726792478821) (lf 117659287601196)) (node (lf 1318945) (lf 7315497029) (lf 1126035161941164210) (lf 15302516836)) (node (lf 15570698376) (lf 123709622509769) (lf 3211535) (lf 15570698376))) (node (node (lf 9961593105864873607174) (lf 4161093658) (lf 486445941139456068) (lf 15033491552)) (node (lf 17593863946248) (lf 125907571875973) (lf 139104396091565) (lf 126456051843126)) (node (lf 106113677910169) (lf 1712209) (lf 1007707) (lf 126458870415456)) (node (lf 846773498580123788) (lf 14698569883) (lf 3227943) (lf 846773498580123788)))) (node (node (node (lf 1106053) (lf 16040452267) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 14026940553) (lf 69823350956063) (lf 9076870068535266164902) (lf 117657945423896)) (node (lf 2214830107) (lf 119310502125765) (lf 140203773485231) (lf 14362001475)) (node (lf 11476983971) (lf 1728659) (lf 69826438225983) (lf 11476983971))) (node (node (lf 319495) (lf 12953460909) (lf 53332622934048) (lf 3244399)) (node (lf 237593) (lf 1581121) (lf 16175145161) (lf 125354795368476)) (node (lf 6375858207) (lf 1794253) (lf 811091) (lf 117661166649416)) (node (lf 12282355879) (lf 51682885550102) (lf 3260675) (lf 12282355879))) (node (node (lf 13490135177) (lf 4161200166) (lf 6913024035) (lf 12886007872)) (node (lf 118208171548823) (lf 1614019) (lf 68726792233005) (lf 16107536428)) (node (lf 35736342732825) (lf 15906480325) (lf 16577781975) (lf 1966287)) (node (lf 10994736874783114616866) (lf 15101272217) (lf 3326223) (lf 10994736874783114616866))) (node (node (lf 1302663) (lf 106115557073053) (lf 127558718603460) (lf 15436144742)) (node (lf 87971199107208) (lf 8412634141899923931268) (lf 130307497500845) (lf 12885450816)) (node (lf 106113677893785) (lf 12396644407632502292496) (lf 17114816747) (lf 126459138850916)) (node (lf 1062952877965025420) (lf 53332555816989) (lf 3178801) (lf 1062952877965025420)))) (node (node (node (lf 1204359) (lf 8781505959783715651750) (lf 140202833862875) (lf 3277139)) (node (lf 7674638256168252833928) (lf 8523341871) (lf 57731273498697) (lf 16107372568)) (node (lf 87971467575436) (lf 8560226109437932765320) (lf 132507192107217) (lf 15301640259)) (node (lf 368675) (lf 14564352197) (lf 69826371108926) (lf 368675))) (node (node (lf 1368199) (lf 132504104607917) (lf 123710025113761) (lf 3252619)) (node (lf 30238650343447) (lf 4362469408) (lf 7315742763) (lf 139648446742556)) (node (lf 14966595743) (lf 1794243) (lf 2023635) (lf 16107765832)) (node (lf 8486322024707295297670) (lf 8191327264458147414166) (lf 3350935) (lf 8486322024707295297670))) (node (node (lf 95117487743109) (lf 100617327796375) (lf 15369789603) (lf 13422362631)) (node (lf 118209782210711) (lf 1613893) (lf 132507057873069) (lf 12214362166)) (node (lf 35736342700049) (lf 663631) (lf 8523849851) (lf 17047347326)) (node (lf 1417261) (lf 1794139) (lf 3227927) (lf 1417261))) (node (node (lf 1187857) (lf 105565801250972) (lf 61029808365607) (lf 16912539772)) (node (lf 972865490711134344) (lf 98531217785703672605851654) (lf 1957999) (lf 13893107776)) (node (lf 123708011454621) (lf 123709085524113) (lf 68727664902236) (lf 16108011622)) (node (lf 4228259887) (lf 68725987057693) (lf 3350935) (lf 4228259887)))) (node (node (node (lf 1597603) (lf 1369129474381430828) (lf 140202699612375) (lf 3342685)) (node (lf 679955) (lf 106115691372703) (lf 128108608659657) (lf 100066027552796)) (node (lf 2214846491) (lf 630851) (lf 1085498367919587536) (lf 1966147)) (node (lf 1368103) (lf 1720516) (lf 1148555360443547838) (lf 1368103))) (node (node (lf 1188963496839159814) (lf 16174686353) (lf 123709957996704) (lf 10201653272)) (node (lf 47832447049751) (lf 106115624304800) (lf 15906726059) (lf 13087637548)) (node (lf 12819095703) (lf 5436448837) (lf 2056371) (lf 14362992726)) (node (lf 15570698406) (lf 9076798001593970114710) (lf 3293449) (lf 15570698406))) (node (node (lf 112711552966797) (lf 1107989974220161174) (lf 8634112179769926238370) (lf 1695879)) (node (lf 2214797335) (lf 13758963909) (lf 139104396091621) (lf 13893025846)) (node (lf 87046200935750735069642768) (lf 1712335) (lf 8523833451) (lf 16107880534)) (node (lf 7315234859) (lf 6376087579) (lf 3178785) (lf 7315234859))) (node (node (lf 3288604689) (lf 4362592311) (lf 468430992672604198) (lf 94568200896536)) (node (lf 10404368998033204142098) (lf 8486430125394151096454) (lf 13503584176538449985582) (lf 126456722931776)) (node (lf 123708011454609) (lf 8855378520966094717072) (lf 8389492828) (lf 17047617662)) (node (lf 4228243495) (lf 1826911) (lf 3227975) (lf 4228243495))))) (node (node (node (node (lf 286739) (lf 16040468655) (lf 69825498701855) (lf 3293515)) (node (lf 14026940557) (lf 35738356211743) (lf 9076870068535266394278) (lf 109961363914776)) (node (lf 119857371906203) (lf 468414498119122952) (lf 132507192058031) (lf 13423370312)) (node (lf 352291) (lf 12470404365078690807826) (lf 139105000063164) (lf 352291))) (node (node (lf 1105927) (lf 12953460911) (lf 53332690051153) (lf 3244397)) (node (lf 945853788618670227) (lf 140200551833759) (lf 132506789388489) (lf 10469629980)) (node (lf 4228112411) (lf 12175328519692063703106) (lf 1085497268139327664) (lf 17047249022)) (node (lf 11745419427) (lf 51682885648454) (lf 3195139) (lf 11745419427))) (node (node (lf 10268844169) (lf 100067571941522) (lf 7181475939) (lf 12214255623)) (node (lf 100615582834835) (lf 581699) (lf 68726792478765) (lf 123156845821996)) (node (lf 35736342749213) (lf 7315628109) (lf 17114783975) (lf 15435874383)) (node (lf 1400875) (lf 123709622509721) (lf 3244303) (lf 1400875))) (node (node (lf 1187975) (lf 8187789354) (lf 130307497681093) (lf 15301640199)) (node (lf 88520954929289) (lf 15369609413) (lf 132507057627309) (lf 16107618358)) (node (lf 123705863954585) (lf 53331750395977) (lf 17114833147) (lf 16107962464)) (node (lf 1062952877965025450) (lf 16846119067) (lf 3309863) (lf 1062952877965025450)))) (node (node (node (lf 1204357) (lf 12819226791) (lf 105785658228184424664121374) (lf 3162451)) (node (lf 11879587985) (lf 4228309039) (lf 9076870067985174806694) (lf 123155503644696)) (node (lf 6241361947) (lf 119310502125705) (lf 8855513644349823500462) (lf 14362894422)) (node (lf 12013854883) (lf 14698602707) (lf 69827176546398) (lf 12013854883))) (node (node (lf 581639) (lf 11879686289) (lf 53332622835744) (lf 3285391)) (node (lf 151734483877906) (lf 35738356162593) (lf 1925227) (lf 126454307012636)) (node (lf 10805829787) (lf 1925325) (lf 8188084306) (lf 123158724870216)) (node (lf 15503581351) (lf 122610110881991) (lf 3285391) (lf 15503581351))) (node (node (lf 7379382255801213173892) (lf 4161200150) (lf 106993846205060452603936802) (lf 548871)) (node (lf 118209782161559) (lf 1630403) (lf 13429720636300764741676) (lf 138550008840236)) (node (lf 53328528777241) (lf 13758931085) (lf 16577781943) (lf 16912449615)) (node (lf 129204227498147) (lf 14564270233) (lf 3178773) (lf 129204227498147))) (node (node (lf 1433735) (lf 139101174472877) (lf 129757741859012) (lf 1966087)) (node (lf 972865490711134344) (lf 1630279) (lf 139104127393965) (lf 13087801408)) (node (lf 123705863938201) (lf 132506252353741) (lf 17114816731) (lf 16107995236)) (node (lf 1433647) (lf 68725718605853) (lf 3244337) (lf 1433647)))) (node (node (node (lf 1335431) (lf 1450033) (lf 123710025195679) (lf 3178845)) (node (lf 1204243) (lf 8523341855) (lf 7047274569) (lf 138548666662936)) (node (lf 103364831715482) (lf 8560262138234951729288) (lf 132507057856721) (lf 15302418532)) (node (lf 827427) (lf 14497235140) (lf 140203773386943) (lf 827427))) (node (node (lf 1630343) (lf 132503030833297) (lf 123709958062288) (lf 3187075)) (node (lf 47830836387863) (lf 106115691421873) (lf 7449960547) (lf 100067101294636)) (node (lf 10671579287) (lf 1925339) (lf 2023603) (lf 138551887888456)) (node (lf 11879637129) (lf 9076798002144061571222) (lf 3178761) (lf 11879637129))) (node (node (lf 95118293082253) (lf 105015642742935) (lf 15772475619) (lf 13422878792)) (node (lf 7895918115861830975622) (lf 55530505183301) (lf 139104127639781) (lf 13087719478)) (node (lf 53328528744465) (lf 647239) (lf 8389615723) (lf 123159664394326)) (node (lf 3288703019) (lf 6376104027) (lf 3195163) (lf 3288703019))) (node (node (lf 2214731785) (lf 138551351550124) (lf 61029808136231) (lf 17046683655)) (node (lf 118757994471560) (lf 98531217821735768159698950) (lf 69826438324327) (lf 117660629778496)) (node (lf 106113677861009) (lf 132505178546321) (lf 8389607532) (lf 138553901154406)) (node (lf 7449485359) (lf 68725718491165) (lf 3178821) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 1369121227842879504) (lf 140202699612319) (lf 3244383)) (node (lf 1812127763) (lf 140200686117047) (lf 15638257893) (lf 105563585773596)) (node (lf 2214846487) (lf 745549) (lf 1085498367919587504) (lf 1966275)) (node (lf 56628540137507) (lf 1769668) (lf 1148555359906676926) (lf 56628540137507))) (node (node (lf 9731907717) (lf 132504104607889) (lf 1013431976446263456) (lf 10469212167)) (node (lf 84022336846697872777953286) (lf 869299194305052832) (lf 15772442795) (lf 109962706092076)) (node (lf 14966579351) (lf 6241787981) (lf 1859795) (lf 15033172047)) (node (lf 127555161342088) (lf 15101272279) (lf 3326217) (lf 127555161342088))) (node (node (lf 918820095555379332) (lf 1107986125593821334) (lf 1876069) (lf 14362001415)) (node (lf 1677910025) (lf 125907840344261) (lf 132507057823949) (lf 117659958689846)) (node (lf 88521357631641) (lf 1695943) (lf 8523833435) (lf 138552827412566)) (node (lf 7315267629) (lf 14967070931) (lf 3178789) (lf 7315267629))) (node (node (lf 5436219409) (lf 4362592303) (lf 495453140528185382) (lf 100065759117336)) (node (lf 87421711769747) (lf 8486466157489704943750) (lf 132507192090855) (lf 16107700288)) (node (lf 7084274890716363292816) (lf 8855446076609906966672) (lf 139105067180221) (lf 139654889193596)) (node (lf 7449468967) (lf 53332690034775) (lf 3342663) (lf 7449468967))))) (node (node (node (node (lf 548899) (lf 11745452199) (lf 69825364451415) (lf 3342667)) (node (lf 10805715081) (lf 69823350956087) (lf 8781695141208057757862) (lf 10201194520)) (node (lf 119857371898002) (lf 468418346611163144) (lf 140203907735727) (lf 1695811)) (node (lf 811043) (lf 1761491) (lf 16980476092) (lf 811043))) (node (node (lf 73735) (lf 16174686383) (lf 53332689952801) (lf 3309933)) (node (lf 204819) (lf 864796144030826654) (lf 16175145189) (lf 117658213859356)) (node (lf 6375596059) (lf 1695949) (lf 1007715) (lf 13422420040)) (node (lf 12282290339) (lf 51682885648406) (lf 3227907) (lf 12282290339))) (node (node (lf 110511187435657) (lf 1499191) (lf 6778806307) (lf 12214919222)) (node (lf 118207768879251) (lf 680003) (lf 68726792429645) (lf 125355869110316)) (node (lf 35736342749209) (lf 14027432133) (lf 17114783959) (lf 15436734566)) (node (lf 3020251171) (lf 119311441666201) (lf 3260687) (lf 3020251171))) (node (node (lf 1302673) (lf 8187789338) (lf 1062977070778040516) (lf 15301927012)) (node (lf 119307280507017) (lf 13758931077) (lf 139104127590605) (lf 138550679928886)) (node (lf 123708011454623) (lf 53331750395921) (lf 16980599019) (lf 138553498501216)) (node (lf 1062946280693907596) (lf 1126021967331868826) (lf 3326247) (lf 1062946280693907596)))) (node (node (node (lf 1335429) (lf 16040452263) (lf 105785658223678075989245982) (lf 3195219)) (node (lf 14027071633) (lf 4228309023) (lf 1908841) (lf 125354526933016)) (node (lf 6241394717) (lf 128107668906121) (lf 9372022478413690945710) (lf 15033172035)) (node (lf 15235113123) (lf 14430134419) (lf 69827176546366) (lf 15235113123))) (node (node (lf 1122439) (lf 16174686381) (lf 53332488618016) (lf 3309935)) (node (lf 1237015) (lf 4362584112) (lf 7449976939) (lf 16107405340)) (node (lf 10805829783) (lf 1794255) (lf 2056439) (lf 125357748158536)) (node (lf 15503646887) (lf 122610110881943) (lf 3293443) (lf 15503646887))) (node (node (lf 1207006484530167821) (lf 3691298838) (lf 15504023779) (lf 1105987)) (node (lf 100615985488019) (lf 1728707) (lf 132507057873125) (lf 139649520484396)) (node (lf 35736342732817) (lf 15906480269) (lf 16577650871) (lf 16913129596)) (node (lf 128654538801323) (lf 123709622395033) (lf 3227925) (lf 128654538801323))) (node (node (lf 1433759) (lf 139101174472861) (lf 129757943210180) (lf 1966215)) (node (lf 118757994471574) (lf 56630687899719) (lf 9298240007368015970476) (lf 109964048269376)) (node (lf 106113677893777) (lf 132505178579089) (lf 2072701) (lf 138553766936676)) (node (lf 3288719403) (lf 68725987057741) (lf 3309873) (lf 3288719403)))) (node (node (node (lf 1335443) (lf 35737416622125) (lf 140202833862871) (lf 3244381)) (node (lf 188435) (lf 69823216672815) (lf 7047258185) (lf 139648178307096)) (node (lf 103364630364300) (lf 8560262142083443769480) (lf 132507057660081) (lf 15435874371)) (node (lf 827437) (lf 1769682) (lf 1148555360443678942) (lf 827437))) (node (node (lf 1122313) (lf 12953460881) (lf 1013431976446263456) (lf 3219847)) (node (lf 47832447000599) (lf 869299194305052832) (lf 7449960491) (lf 105564659515436)) (node (lf 12819095707) (lf 1053962173398220994) (lf 2056419) (lf 139651399532616)) (node (lf 15637815433) (lf 9076770979996205891734) (lf 3211529) (lf 15637815433))) (node (node (lf 112711552868493) (lf 855784546461073558) (lf 15504007331) (lf 1695751)) (node (lf 7896026205551422750854) (lf 1459208065542299714) (lf 130307900350637) (lf 109963377180726)) (node (lf 53330676293657) (lf 778319) (lf 8389615707) (lf 125358687682646)) (node (lf 59926672416811) (lf 6241869907) (lf 3244315) (lf 59926672416811))) (node (node (lf 3288473609) (lf 138551150084252) (lf 495453140528414790) (lf 17046757502)) (node (lf 1269787) (lf 127008023060679) (lf 69826438291503) (lf 123158187999296)) (node (lf 123705863905425) (lf 132506252353681) (lf 8389607516) (lf 139653412798566)) (node (lf 4228243499) (lf 12839366271999406604316) (lf 3227973) (lf 4228243499)))) (node (node (node (lf 13221568645) (lf 11879702701) (lf 9371954918371161129118) (lf 3277151)) (node (lf 10403111059) (lf 140200686117039) (lf 132506789404873) (lf 10469531676)) (node (lf 4228128799) (lf 876621) (lf 8892402629997261095088) (lf 16912449603)) (node (lf 56628540203047) (lf 1761367) (lf 1148553160883421374) (lf 56628540203047))) (node (node (lf 10268778629) (lf 8855301943827497320592) (lf 123709555343520) (lf 10470088732)) (node (lf 84023517438318590189256710) (lf 106115624206496) (lf 9224444023324234498218) (lf 11543371820)) (node (lf 14966841503) (lf 7315529805) (lf 1859763) (lf 15034081376)) (node (lf 15570616456) (lf 14564384969) (lf 3244301) (lf 15570616456))) (node (node (lf 918828891648401540) (lf 1107989974220062870) (lf 7315693667) (lf 14362402902)) (node (lf 18143619768329) (lf 15369576645) (lf 132507057823917) (lf 123157516910646)) (node (lf 106113677910173) (lf 1827023) (lf 1040507) (lf 139652339056726)) (node (lf 130304812884139) (lf 16846151899) (lf 3227941) (lf 130304812884139))) (node (node (lf 2951695242168969035784) (lf 4362592287) (lf 495452590436827174) (lf 105563317338136)) (node (lf 120407194837147) (lf 1646665) (lf 140203907735787) (lf 138551351017536)) (node (lf 8265006124671624773776) (lf 1728595) (lf 16980590828) (lf 8265006124671624773776)) (node (lf 7449600047) (lf 69825498701915) (lf 3195211) (lf 7449600047))))) (node (node (node (node (lf 1161964990027153414) (lf 12819226795) (lf 69825364418591) (lf 3178833)) (node (lf 11879456905) (lf 69823350956079) (lf 9076843046387410583718) (lf 13892780056)) (node (lf 1286173) (lf 468418346611146760) (lf 140203773485287) (lf 1597519)) (node (lf 2886000675) (lf 1794259) (lf 2089087) (lf 2886000675))) (node (node (lf 188423) (lf 132504104607919) (lf 53332622934096) (lf 3211631)) (node (lf 237587) (lf 1144019871287591070) (lf 15638241481) (lf 123155772080156)) (node (lf 4228112407) (lf 1679555) (lf 1007699) (lf 13893173320)) (node (lf 15503515811) (lf 47834259308566) (lf 3252619) (lf 15503515811))) (node (node (lf 13490069641) (lf 34638307581975) (lf 7181492323) (lf 12885426183)) (node (lf 100615985504407) (lf 811075) (lf 68726792429613) (lf 126455380754476)) (node (lf 53330676293663) (lf 15906513101) (lf 17114783927) (lf 1966159)) (node (lf 7181017131) (lf 15101272265) (lf 3293455) (lf 7181017131))) (node (node (lf 1433745) (lf 8187625498) (lf 129757943210210) (lf 15435874311)) (node (lf 119307817394313) (lf 15369543813) (lf 139104127590573) (lf 139650191573046)) (node (lf 88521223381137) (lf 53331750363153) (lf 16980599003) (lf 139653010145376)) (node (lf 1062952877763674252) (lf 68725987057755) (lf 3309867) (lf 1062952877763674252)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 123710025195735) (lf 3227987)) (node (lf 14027202705) (lf 8523341879) (lf 7047274597) (lf 126454038577176)) (node (lf 103914654638235) (lf 8560262142083443769540) (lf 132507192107241) (lf 15033983072)) (node (lf 1017911383730471075) (lf 14698569875) (lf 69827176415294) (lf 1017911383730471075))) (node (node (lf 1237127) (lf 106114751766673) (lf 123710025179297) (lf 3342703)) (node (lf 30238247673875) (lf 4362584096) (lf 7315742819) (lf 138548935098396)) (node (lf 12819112095) (lf 1925327) (lf 2023651) (lf 126457259802696)) (node (lf 127005875298467) (lf 9076798002144061571270) (lf 3326211) (lf 127005875298467))) (node (node (lf 86321394720901) (lf 34088551759894) (lf 15772459235) (lf 1597575)) (node (lf 118209782145171) (lf 1859779) (lf 139104396091627) (lf 105565330604086)) (node (lf 53330676293661) (lf 1695823) (lf 2056315) (lf 17046683727)) (node (lf 128654538793122) (lf 1008925627905540248) (lf 3211543) (lf 128654538793122))) (node (node (lf 927837191354318982) (lf 139100905906333) (lf 1892455) (lf 16912449543)) (node (lf 118757524684936) (lf 98530627489893313900199942) (lf 9298226494919463764140) (lf 12885549120)) (node (lf 123705863938193) (lf 132506252353737) (lf 68727732019293) (lf 139653278580836)) (node (lf 3288719399) (lf 53332555702301) (lf 3326257) (lf 3288719399)))) (node (node (node (lf 1597587) (lf 35737416605713) (lf 140202833862815) (lf 3277149)) (node (lf 221203) (lf 106115691372719) (lf 132506789404901) (lf 94568469331996)) (node (lf 103364831715468) (lf 8560262142083443753096) (lf 132506789224625) (lf 15436636262)) (node (lf 160535408902178) (lf 14497235140) (lf 1148555360443678910) (lf 160535408902178))) (node (node (lf 40133852274697) (lf 16174817457) (lf 123709958062240) (lf 10200743943)) (node (lf 47832446984211) (lf 106115624304816) (lf 16040960235) (lf 11543273516)) (node (lf 14966579355) (lf 1679437) (lf 2056403) (lf 14362001487)) (node (lf 11812520072) (lf 9076798002144061472918) (lf 3227913) (lf 11812520072))) (node (node (lf 95118293049477) (lf 1107989974220161190) (lf 15772442787) (lf 1105999)) (node (lf 1253401) (lf 1459221259950268482) (lf 139104127639725) (lf 12214460470)) (node (lf 53330676293649) (lf 909391) (lf 1024123) (lf 126458199326806)) (node (lf 3020251149) (lf 6241869851) (lf 3326235) (lf 3020251149))) (node (node (lf 5435957257) (lf 1564735) (lf 495453140528414758) (lf 85772107743256)) (node (lf 6107127827) (lf 7896134315035445444742) (lf 13503516619794991923246) (lf 125357211287616)) (node (lf 123708011454617) (lf 8265082710607389065360) (lf 68727664902236) (lf 16913399932)) (node (lf 7449468971) (lf 12839492372788972978204) (lf 3342661) (lf 7449468971)))) (node (node (node (lf 13221601413) (lf 106114751783085) (lf 9371950412022486253726) (lf 3318163)) (node (lf 12013723795) (lf 140200686117023) (lf 16175145191) (lf 13087506460)) (node (lf 6375612447) (lf 876611) (lf 1085498367919390896) (lf 16913031292)) (node (lf 10846928735012479320070) (lf 52232641470487) (lf 9408965512754617893054) (lf 10846928735012479320070))) (node (node (lf 110511187370117) (lf 12282388643) (lf 1859683) (lf 11543085063)) (node (lf 84023517546408279781031942) (lf 106115489988768) (lf 1941613) (lf 13892943916)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 1728691) (lf 15301640271)) (node (lf 127555161342088) (lf 14564384921) (lf 3162383) (lf 127555161342088))) (node (node (lf 253969) (lf 9076653868811560468630) (lf 7315726437) (lf 15033171975)) (node (lf 2214797321) (lf 13490495621) (lf 139104396091597) (lf 125356540198966)) (node (lf 123705863954589) (lf 1958095) (lf 1007723) (lf 125359358771296)) (node (lf 130304812884109) (lf 14967070875) (lf 3211559) (lf 130304812884109))) (node (node (lf 9731940489) (lf 8523358271) (lf 131407143297191) (lf 10201096216)) (node (lf 120407060603027) (lf 468418346611163204) (lf 132507192090799) (lf 139650862661696)) (node (lf 1335331) (lf 6107619411) (lf 139105000063164) (lf 1335331)) (node (lf 11879702699) (lf 69825498701911) (lf 3244363) (lf 11879702699))))))
set_option maxRecDepth 524288 in
private def p2468493 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x962476c5390b3123ae06583b091d309a40b882be91cf062c2a048e5808603a2471c4a50a45218643080ea91c3101c20287c491bf140428d45d98bb2018246ec269057d236e25281b88bb316fc31985d88877137423643b786ba0d6421d43b1876214c41db48d98496235e05680ec8b8b18ac2e24247848e0e9a41bc501106e227a46ac4e30a3d234e24e85010a4123460a082ba919f00d418a48cd818a0eca404c25904ae031c40448cb809203ca464c299052e01ba463c2350fb5231615082a300dd167638d83348123010c048459b832a1a32296c59d0a5a166a461c4a51183133445fc44f08cd22f61af83590a4122ee263876a917300740db48b78946119245ac5510ae922ce226889e916308dc15e48af815a0fe41d948ad889a113c28648ab808e06fa1fdc37f07f60e8a454c5510b1d229e31985a1000d17d631885f4914b06b4451c049037d228605683a68b6f18c42db489f8a861404240489d8a5a226e26f857c91330ed41db838b0839225e0e88270912b0e641cd8385079d224e2ab889187e215d2302c6050645223e25b8520911309e42bd48878a620e4a442c36706091f7e12d825904161f7a441c52d04ad21b622384490f29204605880af0f2d15ee05a824a843f0bb423c41e7845e087c03741498ac61d4439188110a6e15ec2b181490d2a1d4439188110a9e079a2e0c5c100c1079e434834903cd21a629b83988293158c3a88723102214dc0a4857b8ede0b8c1cc41498ac61c8c3a8881102921bfc2bd834c900f110423a457b89d6201a0a4c5630e461d4440881490cea1c8c29c85370a5a0e6417282af04ee09e4373825704b2220c43441498ac6052434a87230ea220440a088870ece15ec358814f0dfe14dc1cc834905c616143b7826b069915ee2b187230ea2204429b839906920b8c2c2876f04de0d360ca86cc8293158c3918751102205041a68767110a0f1c39a88890af61bfc0a486b107761d7429b886d0eea0bb406f8399111b0b4418148898ac61c8c3a88811092a2224171876e8af7158c391875110220d343b3857b10e6222e05486b08af7158c39187511022050444283bb0ace15ec1a382b9087204f420f434d8282052c0aa86b10dfe21cc136834d022d079e054819503cd22262b187230ea2204429a848d092a1de43b784df08c9221629b8884910f14dc1e48885887a0d141c94137826e0412441c199034a1b9c440c279049121fe0a782b090fb12a43bc487b892e119a2ffc5ff064521e60a482ae90ef032c1da41e78d9a079c3584861813a218243ac279055d21ce136858490db158c39187511022153c29a886d03ce1b340ca876f0936119a0f3c26f03cd21c6067825a83cf016408a81e701ea070c133486d8ac61c8c3a8886d102121be0a082b090db137c3bc486b81c606da434c0c30035219e275858490cb069412b46018c2e16ae19185ab0c01218e02c81e8831308140c481ce90c304cc082485f8a6a15f242ec2e108d1216e065825a90b3126c0dc4857804e00a412648558aa22052429c173046a0af2428c08b00dd172e00380ab0b4218cc2e5484f85c60e4a426c3870731212e22682dd093211a2424c2e708d1211e22684d308cd211627d84530901103e207838b075d210e0bb843c90830504157483f844a01ba41ec4cd089e119241dc03f05be0c4a41cc501035a120a41bc5350b2d1fe62b187f8847708ec113806e906b0dcc03748338c6a168a418c2fb09420bda417c5510ae5203e2c28581099e137c40744b3895a12cc230482d826e0f7c20e482b860601dc17f48298aba098a413c505044a1482412c16902d61bd2411c229036d2086147824a903f13cc2c5481d85ba119240dc5fd064520661c28394902f05ac075481587fe163a409c53b072920462b2880f8ace0cd2406c26d0b01202e14e829f00dd20260d4806e900f09ac2c24805889a1192401c4e708cd200626c84668fff08b40e047fd869215f23fdc1ad03791fe628085968fef158c2be47f585ea15241da47f38aa21fc626385728fdf155c2ba47ed8a5e119a3f5c2dd08d1068e0d181ba8fd3069411f825a8fcf1f540e047e58536151c2cb47e380360b2416583128fbb06a43ee82970fc314cc12e420184021f7e097806e8fbb0a5c12a47db844601ba3ecc38707291f5e2a283b28ba7173c31a85d28fab1f54114822d0df51f5635a82370d911f4e1b783148fa30b7423287cf8a760e4a3e6c38901451f2e37b81770ebd1f2611b851a8f7b1ef439647c7879603ba238c4710b191f1603083230b8218d42fe47c385a20e5a1c8c53b072211a23e0c28505591efe1c283b48f7b129439847bb889a126c24147b9870a0eca3dbc385075d1ed625f85728f670e241ca47b1833206e23d7c23702c20af22e4c05303d116c603085b10b911eb61f884288f5706640db47a9831206c23d3c19903751e96131857303aa0ab23d1c29f046e01bc3d0c04303811e7e0aa82ae8f3b09e43cdc14f055d1e662528239038202242914797800e01842d186350b81169e00385a58b4e16923cac0070646169431885fe8f270dd411c85208b5f001c2d885ae8f2302240dd478f8aae15ca3c6c22d0a351e2e030821b0b7e18cc2f4478982de057c0374787893e06b40df4785816a0e9a3c1c0b90506092a3c0c3e907f610a23bfc2dd07251df63b5848f0ee1) (ReplayFast.packedGroup 6 0xab415889810502055c3e249a182ae0ac24cfc5c1014a168a476c12d026223b244cc16d02ba232444c499d85ba11b20f0c05703d2078425c81ce91df066423d40bb812a02ea476c8ed04b122660f382b687630ec41da88990a7e04f447749998ab226624cdc385072526662ad87c4932f00d418249958a5211d24c9c397003a03ba4c8c2df072d263e176847492cb159c2c047db931e2594464815d0fb60ada4c7c16d131b08d415f480f89b215fc407853508c9262e2268486931302b41fc871a930f14fc1ca498582922532400c4a51001260e2ab86e493030a0c4bfc147055d25f60a080f292f7082c1068596907f08e441f4979850a092a4bbc18108ed25d61b5843c920b10dc21e8417120925ce208843691ab0dfc1c0879486db08fc12082c8846708cc1b688d492e30b743e7846892df10543db496d850a163a47ec23111f925ae1ff858a92d3098c13284b101f2175c3024967851e24824b2c8c90571258e146828b0b59256e278858a8b931cec4ad422f845e172208cc27d055e0464132495383e617f2058c0b112a525862948478888b17fc22285a692bf12742a58455035e120a4aec28f0b19189626583230c49256e32f870d0f89180630083f492b3215c32149578d7a18fc35b87c492530afc49482b892ab05442d64953851a092a4a8c74d0032003c00b8640929f0fe42c7494d89b215f24a5c5650ace24224a4c5650ace24464a18910928f242426f86fa928b1384275859c92871364272859d8e921672488c76b0e82137c00c800f1221139e27084e692831b2426c86c4927f1ab426c86a88dd71bac35a4025804e009407044e789ce1daa49ec2cd059e150249dc35106aa10aa49cc5a30bbd24de0a2827d055d24d62738582926720cc05f411d823a047c2c7493186ae0d542c5492f858a0b1c29548b78aba100c45b492d89e2120a495c27f0b1d24a614c823a916f0a4c2c742db85b622da24cc2db09321192493c56509a6160a492c2bf05720a640f349098de22422491c55d04fe2052285c4b70a1518d636c8019001e005c31a49218aba205248fc2030a1524762d685f905e1246e2208478923304d409e83e4922f09ac48ac4e10b09244e35f86c909be235e00788d69223005c30f49098032005c00786328dd716042b3858509d6135c378890900321baa487c55f04c5243607a8112921702b441045e7896a072600385e7039124262c085850aca159c275800e91af005c00c860e88131874204484787f21662418c5430a0e120204ec133013a035240dc53707291ea6386873b0cbe1e5a3d1c3750a451c8e0cc88d704991c7e11482b48e370ec41d9854905f11c5e22785408e270d2c1cc470f86920e62385c4430a5512262bc857307d60fcc2a985fe890b121429784888e0f0b241cc4703803e016a2edc8a70b4e176c2ff84c5032d1bae00b86328d730a743d1469f8936211a00dc66d00351a0633086b88c8319c434f463d8c721a0231ac6450c6918ce32486328c631974318462b8cd218aa310c63d0c41187e332861e8c2319d4308460f8c82183a306c6530c191b4e2b389088cb30d6c41843358cb20cd22f8c6570be10b2e01982ca8c9f00c43d442fb86b60bea17bc35b05ed0be61ad82f885e70d4c17942f186a60bc2177c35305dd0bce16182f285e30b0c17842ef85860bba19ac64f0669006600c8334801f003c19a4017802e0cd200dc71b00351ae6387801a8d3f1c7c00d46818d02006a31ac6d3003518ce375801a8c631c2c00d462b8e2e006a310c69f0035187e389801a8c231c8c00d460f8d72006a306c703003517c6383801a86630cc400d42cb8596006a166c2cd00350c9e193801a85930b2400d42cf859e006a2f7c5f10bdd17962f885e48baf17c42eb45bb8be216ea191c61f0645018630f8060800f187c00345b98c3e16e22d4c62b0b510e0e31883828bc318c42f045dd8c6217722e8c6310ba1173631885cc8bf318c42fc45c38c6a170a305c6351035168e31a85a28c0718cc30145bf8c6616fa225c62108950e0e30783828c07182c1c145c78c220e0a2e1c60d07050c8e301832280c3171c03045bf8b7e01822d6c5c300c1001e2d680068b5316a40034811804e20422fec3570bf921b6163886c901f0b244074909870e0f9241dc3cb107520c61658830920f12943ff419f8052067a05dc0270175068601481a087070b141c1444b858e112a27cc35709f113de1ab84f6881b0d54206440986aa1022205c35508150b5e16082d685ab0b0416a4039804a00e2179c02b05e50bc601582f085df00ac177436986a20da205fc027017d02f601380bc915b0d7c456404b805a012a1bcc35906f10dde1ac837686f70d641bd40d3805e034a06ac02f01a91ea610287a88a170d7c28541b1806206c220ec35d08390ba616482e888b30b3c22c441f86ba107a17dc2cb05f50bde16582f68a1b0d7c28642f985960be2416c35d105924161b8806e9207105421b490185360af247fc54905ea12022e2c5c500c120ce00388330b9d23f613482ba91f7113423345a38b46001a100c08b040123e6228818e91ef14d424148f5819e09622d0c007032e168431985da871f10541b783c108650886119822100dd0306060838f0145169607c80070b4a17522fec32309ee17f431a862691e700f407848f1808603ca477c54d01a2)) (q (ReplayFast.packedGroup 6 0x2492407c325101d20fe192883e90170c94494400f864a003a00bc325002d079e19281e680330c9400c4809864a2322100c32504011f7e19288c48f2f0c944054789864a2022110c32504411d4619287de84770c9411d46b9864a1ae2037c32500dd1d3619287888e93064c2ed4745893611344248a228e830f742a0473d877a1dfa2e9c09b01f2174c05f473989ce1b2c26e87768e4f0b741cd470588520cec21546f184fe0aba36cc55d12b91afe0b4871e8d0f02942d7460385da0e8a1afc1810f2d0d761f9857886b302b41d4434f8186096a192c34f064a1d241ac835f0a310d3e378834f0e9a0d64192835f0e92147c109835d0c0628fa1aec359064a0d7c3a4851f04261b641ae82ac8cab22dc13f855d04ca0ab4157809713e9180e2a389f886b7085c4d0434f8e920d3c35f8195149d0d3e37887ef0e7a294c3a8882f14aa1b6421081d1069e0f4c13f88a8869f15441a187490e0a19541ad834f0c061a1c4f387390e4e180431280a70c27064c3ca460386861c141a780a9014a0fd43008613095e1c9c301852a8e7b155c3a4873d0fde129424f8741149a1d121aec35d06be09dc1428a4694ab1c1432a834f14a61d442a882850f82163c2c6882f116a0abc25681f306860f4c08e80790f891c9e24684af095a13043a084a3092e1c9c4c7874494a70c943a4835906ba0d7c28f852d1483084c5204a5182ae16c2527c4a50e811bc6192874906b20d7c37882370a3d29361f384410e0a19541a78195088a15cc29581930132176a196c27f0f350c963a48325065a250c51e84e2949302541264a45842e1f1251fc751117b09fc15644ef84f20ab2197c28504910c9635f8749148a0cbc19284ef0e9a28fc37884a5097e292445e4a4b8c16085410b85c09493084c1ae835f055a20bc13b8a478a5a1d42522c32d065e290e0ca891093f3158c4fc4a4184ee0ab251fc4a5046e22f251ec5570f6922be457858e9067229c2d940bb906602ea51bc4eb09ae0062040c113022a020402e4a35851e092250dc6d9143605b43228a3710161b9c0b886dd02d2057411d89c5020e28d437289170b0a136435981950dbd28ee1a2839a947314e44fd4a3794361b64322815d04760ada51ac55d0cf61b5c32186d1116a02941f388b7105e12fc51a81e30d6626dc0c885a7134d28d632186d10386081413380f90baa169c0c981b9094a1b7a519c521068e146a518c399112a128c4f141d984ce07642b94a2f846e0aea516c05703d128ae030862c943708dc15f48cd871a23324a8c4c507da15e2103ca1104ae063c10382a68bb3136c266895082b317640ac49f18ad2165a496c1991259138e27184d112a1278e29d846493bb05242be42a38a8e0a8a4e1c38513e1241649d89dc85a70b04169489984d22262470c35511c10ede1db890491db125c4e141e18582278a006c00d03c1235616288d48fbf28343ef42a3854623b2431c4e310c520de2a188369407129c5014a0b8a8e282a4dfc545137d21de2a6887690f7113443d4499889a126216dc4db05b508be134822e9227250c48947e18a9a1f824e4c54d1435251624e89c89287135c4a2494189a6250a273c4e7128120c6229883091af1afc46b430b80660c2a381c34b0e051966019865885f700cc17d42f980660be2514c2ad056209ec0ab85ac932b1d4400787510032005c3084379868a0de21bdc995074d0c4625382e106220dec2364a27835a152c4c5c49b131528960d4822303710bde01982f69447021c02581bc94430adc15c82231389246e22a81a709051246248891a943f0ba41cc4a1d8aa2163250dc38d019e0ee250cc36702ae10b210fc4910882087a50bc445134d28561b3830685a70b4c3ca4a1387fe205429383a29423096c09c8256941f15442c54a0985ce2822506c02f0062096a11ec1b9010e08f2505c1a90542095a432c23f10c928264248a078a760e624b0c961074d0c4602082e10621281614384f50b19280e02081c086f70d1c1bd4a01897e20ba4ffc5ef0c0927f61b0842693f70a74282859693f30d7c1ae859493ef011c0e049f582ae0aac131818303da1e5a4f9c3cb073527c61dd839493df10442b5859893db08fc0d7825a93d708fc16540878372021c0de48718aa222423f0c24110e10c2e18582f684ab1f8412a485182562142222c553098215ca221c4430889097611a8223119201bc063825c93d3030c3e349e7819615341df87be93530fac4d449e5903615f241ac4fd0fc91fe62b180770a861fe411d829d1069278e45385f305a9278625487a693bf03cc09680ee93bb07c4216842900f604a42d649db8bc216b24ecc1f303de11da4ebc1ad0a96095a4eac49f113d274e02481c093a3150c3fc49cf8326029c2d149cd8326169a4e5c195043527160b689c4939313ec22988fe938f13ec229848290c708b443149c582ba01ba4e1c44d09ba119a41ac8d300ee20d24e0c169057d22ce24b88b2937f10542ca40778a02150c2ca813d0b2d01ce03b8073085526f64b083a2937703f41f249b9808e0c424dac191133d17a614082830b6216fc2f489b507ce0fb4302821b136f154c2618572936b16fc2f485750af2154c2aa87c50992086a4d9c5ff0302169a4d8c155056126be17683a8935b0f9c1f6860a93570f9c4d4c5550ae9269e2ba8573068626961f385fe9347) (q (ReplayFast.packedGroup 6 0x2b4437a481f81de03b4563803d0ea214fc1b68396808b0534022881f0762248a40fc14d0df2207c4e286f28f8f01243e349c587fe2b943768649155a031c18986fa903f053401f478189361fea196c455065901160a68045103e0ec60d6854b01960ec43f087e914ee0b2a189c049095220fc0e0431180920b742538312808b0114298814d07290116188804515c61e0433387150e8619523c0c48f157e2b341ff89c5156e0d4c3c08ad895c72bbc571404595c60124576814d15d20e6c02289df072a206c40982df00de14fc49e81a9040d0c46576814d06222b8c57782fb15e21da439f86630e221aa43c0875495e301242538a7d062a0c4c17087e306da030c078808d0ea12bbe02480cb0f8d0c46576814d15c60c4439f86630e221952188c04915d2129c53e87e3007e0bec4ef831095db01a40358aeb854e27e2574c0c301dd2b9e1ff8ae589260bb44e24ae3829a0be41d8881e959b1cdc56649c586b227121d8c0cb07612b86137881b0b012b7609383a495b31a7431d86a30ca900fe2a680cb07621f14077803f05f10c3e16e84a3061d00fe01f89ea8f8b153406580ef01da02143a84781829e0ffc1588ab3055e10ac38287810f892b2e03d842a90ef0d8421642018a7e27ac43b414d829a1bfc3b38201077e1d743ba83cb0e6a02ec3ba83cb0e6a0bb424980ad018e03941d3852908f2066433a8ad9036d02ee17683fb09261c84339824501ae2b2c358814f014e0abc13b8255033211e4294844907460e9c20080ba95970bb43a787210ce6035c0838acb006a0c0c182833915ba2b7e1c08095074d2b764368adb8b96060423c4ad9907e1de2565cac701d205040ad8a9314c526f60d481b6829b26f437a82010ec2053405680cb018e03941e58aca95af0abc1568079042a0562188c2e1009e0c4441f8a0295971d4c330872b09260bb41d3852908f21d8c0cc847b907e06da0a6c76108f605340248aca829b1d4c32f873b0e56124c1768ad10d4e029c4e28405080e23bc15782ad028205340748035060a0c0c19c886d08f2276456ac1810f5123be13b858911de0952569c5a30bbe067a568c65f0e1a035c0838acf8aba09fc132826303062a2223dc3c505f215343f4847b0d0200f456549bd959e26f41ff83bf0de526f656782010df226f405680cb0de60f2c4d786ec938b0e8c29385290b1e271423c49bd959e080437c83bf07961bcc376849305da248413b8255033226f2545c03d1515207e495835507fe2b323e2c28700f6266440f87c4959f24ac1ff8355077e2b3632d87090ca92b2e07481410de12b2617683028e0f0b343834ac78086059c0744a8b81d220b60ad8a8a88f7090441642ef85de11ea562c1950ed1298e4fc8a6304a92b0e42080e8925715744954ac1833211e255fc2c3058a1c241ff83a2957b1aac55dc2ed0d412ade013802b07512ad610b82b0865b083c32c4201865a1bd437f820112471bcc2ae8aba840306b406587e113da18cc0048201093e1bea196c32d0cc22adc1df89228213157413f86f102120992491c2f715621d8a196cab5156e0bdc196867515790cb61968922957b2ac43bc4ab984de27d2491cab7035a152c06b8ab505ee262c4918ab895770ffc0d6854b102a162c13b84f104ae14f432c4ab98cb61c243aa855d04fe09940c98a88956f012425087fa956b06b406587e1153627b413b82ad055e084c0a08a6d01d2127c01e801a95670a244bf491d86a62472509c2c314261c224f6c54b13d92ac60d6854b093e121c29e825b14220394542482d871a033c051882d13912a0622a8a80955f032c1df89e705f22ab602480ee94f30c0c41580389327032c1df89e713260b2a532c53d14f22992555c6cb04d21aba554c0cb077e279c47989ea951f003c00c8a8e954f022428e4aa5835a08044c589eb04b52a8e17383969543014c08b425d835a09740df4a9f877e0e5254ec56b0832167a54dc1ad04a92a6602180f0952f05cc0b0806e8f1b127c3c64a95835601ba549c277055d2a461df8818951f005c31e4a8d81da03cc064804300dd2a2e0b3806e9513025c2e54a87801e005c00c861e950b20fc3c3408f811e146a541c56b14a92a060d7848694ff28343ef878894fb06940de404f809e008253dc27709e20fe42964045808a059c0794201807a06b412a8a6d040203a253cc49b109129de01e80ee92a712b44a948f78a0223da53ac213037123de24f88f68cb3122c32c8482937f127c280848491ef23dc4df4a738a0e114c2454a7184da1f6a2e9c1210ba529be269846a94db06b40dc47178ad21c5a535c49b089a2124532854094d31dac24a873094cf0cfc17f4a65835a27ac4c54a63835201ba530c56b14bf29542344a5d883227224f5c24113d5296e51d843c94b3003c00b80190c61295e00b800f00321a0252ac2e705c60cd4529c01700320b22527c5010fc9293600b8019001e18aa523c0a90d2d13a617184e908d928fe00c860c946f09bc49a49478df6133c4a34a21805e00cc1da474d8a0a01ba1dbc74d076d27e6017803104a927d60a48580938b066413b8254934302841f2495d8a02120a463c42d07a6103239ec3850e790c9619288c692530c9451b4851864a214212ec32504b924961928a208fb70c943ed4899864a22621d8c3250761232619289c48ff30c943fc48c5864a) (ReplayFast.packedGroup 6 0x10541c287d70a8a28844b78903071e10cc09682f906ea2a5447b442982aa0ac410b82150f3e26dc4da815502521c1421480a507ce2b8a595c9b70aae07643f780a90ae60f5c2648600867324dc19c4b2989b6148a593c53d048221241984abd957a1a92592c03700f922fe0888137086d135626a88be91eb090447a45d180f602fc022842d0ba20f4c30d840c9647060c1eb85a492070eec48143b789520dbc1e383b6964312a416e843a959b137425289070f3211b4173804a810f021c56681b8963f29542354b1d815a0fe41d44af794aa2bda4dfc1ad137d2af655e83a894c314d45304b1b8bfe15544d34b198ac6253258bc0a516092c562aa83ed0f292c4e0c085a092df0eec4b743b7904e0eda4ddc41b1375250e0d3818e9227250c48984cf0d9100ee01d802087bb0f7420f4b1187b6107a3a6c5470fbe1d324a0ca57099e1d8a488c9411222133c3b542a5825e0a92402c4eb0fed1ff63fe84e5100924f619a893c961f09e4372493d802e24f23a6c5990b2e105c3a64b0d82aa24ea585c4c90af12c26262857893ff1e2c10d864b13fd2c1e49885510e9507160e28828960b06442d348118022002431e419b8492092c0ce819b10212c0e1c4801a960316942d383ef0bfd2b8629b85650ace2b824a9c82f116a0d0c1e9895295ff0f9c57d4afd8686180257dc4c90986181257cc07f0221181e2df860706d12bde26d846495eb12b4223847495e701143c548ef8aba23bc4104af187a62bb61bf83a28fff012425487fe95d30b9c1cd4ae383221e52570ca5507252b6e34884e10cf124a6494858295b3124c247872c95ab00ac0148478921b28d4414858d03f612d448684f7155b179431744bb898a118212fc54b035a097a22cc55d125d063625d818d08b124f60078019127924362ae8aad14690486090824a90b724341324659835a152c29a853910b619620acc2af055a01e40ac40bb86aa02ea12ec54b04b907662ab81d8954b152c5524a7f8a8e29fa506c56310190d961ab8364840f08fc103447b941a11ea05dc2c7017529ae2a58a6a93270e144c94aa589362a92545c0091515013e01d804e91ef151447b40cd8482033248ec02b123926461e58990953b158c2c04a658a662992472c17311c92a062a28a9c94e7150c53947398a962a022ecc45b0e71138e27084e2869713642ec414d86960532452c48d0efa22945344ad1808606da068c02f01a201ba566c21d00dd23ee24d88fa9597153442d4a51828a294255bc4e511ad28fe00b800f147d056608f815892ab05144aa4aad84c6061e0c381a094df12a441f89f7035206e2066c0cd01f6028a4fbc4a9107e27dc03747d38fa61dc2182c07b00ea0c123e9c4a90fa5217e16182c708e9200626c885f100127162c4837a92d308544e240b1816225a2528c1510b8124b651a892d0b19292e0c08a34948b1374291447b942211ea509c1550de10826104850c93db07e423b49cf89d624224e2c9b714890e0e1c1852a9367066401a81ba935b1a1432a43fd8ab60ff42c749159302292c4d147c1930209e41af47a9930226dc52289a286bf092c04a835e8b931e74358403f8b9200fc37386ff04f21d3c39086730f8220643d447c18e9e1c8433983bf0f531d741258783016e0d7a1adc19106b50d7e15682af049201e40f7835e8b9300fc48a86f50f521d9454887530aa21b7414288a90b1a101c2028285116a1f04157882f00f207cc1a184ad0b9111c62a8828508e2092c1cf88a888e30a142958471065d25e60d382ca92db1d7c0ca86c28f53245401f86dd0dea15744bc87a9122a1bd401f86dd050a197c39d80d7020e206457087530d8625b42038ad68f531a9c142824b065e0ab41578095030207bc0a180790f5125e614283bf0ea6092c19780b701720ab415781ef00f22b52490c44f14dd245648a803f0d9e0a3c4bc8819124125e61df892192421bca48ac9ad122a035c40c8978935b035c48a83bf12f30a1442b8a13065e25e43cd8095076126264e785c0922b00fc48a497d812e03e2403c48f100d249e0ca86f6924706442e549158dae1b44321865486b7168c1ad85c0915f22bc12548ef9312163a43ec71d0aa224ba1b2c4f70bfa18bc1b285b0908309bc48a4443828e2942127c0270052093a189c581124e05f629b856714aa0e620a6c01f05d102ee1a183d30885011603c8aca807f011437f876706261ac40a7803f0a9606b41588213055e09dc54d88650186184401e81b6807f011437f814d06261d9c05d803f05f6012407989df02fa023443e831481771dd439a82f913ce1d7417680bb015a0e9c40fc37d07290c4e02286ff029a19d4189854b035a207c06180c7108200f4308823f08aa081a420c675150a1de2189c1070ece19d43ba803f0eba210439a804913be0c4c3bc48418e4219cc06b849305da02ec05683a70a520e0456d43b18302172a19cc9b70aea0cb64d685c0808b0534022833907620cb433080ef018e2a143b1432d835a152c330803d0086210406180c70d0201bc19688649083152c4f6825b04821a0219cc04512461a9c3b086f50cc2197c386873b029a00fc3a983390e562ab406383130ec50ce6053849305da2b942028841006a0c0c182833910da11d423c84f31365210657282ed09262104056837b0b1225f4157484191de21040784923808a)))) (q (q (ReplayFast.packedGroup 6 0x6442d185df13861d5c14586e10fb609b43b989b70aae1fbc0ec8a2b0ae50a2e2bd80b5049a0a2c0d045bd84d6160228bc5470ac60a6c2cc44238aba179a0e4c55d039101860218061048229fa201c26f0b050cb613e827b065a1fba188c3cb06210866135893480c3151c334803d008618ac3ef8864809b1dc410c8773009a018437c8195122e1b1a10cc04d0e861c5433382190d1e064c05285a7142e111458a87ee8433224c35580610df208dc02689c104d2155c3f840bb814a29b2058c03d038101f60d281b8809b02ec3558769009a018437c85d50ee6129403086f9046e05a433482bd04ee1ae42ab877510aa24343ab8aaf0dc1013634780610df21da405d86ab0baa1dcc3a187150cce1fbc1f3804d097e13743638b171665013603086f901761aac3b485d50ee61a3c02687430e2a199c13486c70aae1eba026c0610df21da405d86ab0baa1dcc34787ef07ce0fb405287430e2a19a433380b10eea1544417851704ee1ebc363862511fa12b425781411192283c4b581eb0806108c3ab873d0e5e0e0c2de85eb0b5a013401b821900f91ebe58b8b2a8a2f15441f383ed0e861c54333858d095a189458b85fe8163029435580610df21d0c38a851704ee0a6c2ab86e1016215ca28bc0610df219a411b85168bab136443940bb81761da2225c3cb12e102ee05d872f0946018437c82370152274c34740bb894a018437c823705fa0be405d877309b2146c278844b0aba02a4347858d12d60a3c3ab89e70dc1112e25280bb130a1dca05dc0610df219a443883f101521dd43d7868e80c31d0c38a86670caa23443a187150cce1dd4030868f02aa029415782b1015207c4355893716a61dcc2ab84290fde15cc1f683e70f16011403a80e10ba20e7c29584af01761892030cb4f020e035c3a187150cce175415882ad028e055c13d8a2900c217340558b53000602643b985570ae61c1429584af089517565aa81470ba92d56157827d0bab2d3c08380d70e861c543338b530ee6155c2ba85730e0a0fb41f381db0c4a12bc258852b04ce026407c80ab0b9a17525a9c563108225345a8cac50d8d2d3e46886e10a8e0aa43a186670d5621fc3cd827703e2224c13e87730ac62a742cc827107f2074457948d18e861c5433387c0903b128c40e451785762324282851b0a3e14b41fc83610a2e2344215487786de0f1c18747af846e1ae43d78853057a01bc0a08877104d1fc63f886c6969b159c2b28a4c9697088c15b4b49857e0ae414c832495a308fc0d28ad114fd276e3a18667030f155c13c84ef055e0924131811903de01e44ed8186968f04641af4b458ee2129429a84670a9e1ed24f9c2dd13e52bfe2ba8aff0ae52cbe38a8b3494f71544536c9cd142d294e24982ed14f525e602484a10379250e2ab87ef088a15cc1a1860108ba23561ea852a881f12a437b8b2f05ba0e621c5c38b075e103c20c803e826f0f7c09b48318aba14aa1dac49f14d903161c680c5076920160b982be897714ac1c0837f11aa0b4c25d40bd849a092409380bc839307dc41482650b1a12d40c180970391179e0fb828f104228d4414858d012a06042f344d785be0b6452944b982922d145a383c710260e54298838907360b7416f82d90a7e2d042be84b7106212e41e3839b0fb2135c16f82d1072a0e2429f8813100920c6246877d106225e42414805897e244423081950882183c4a186c689af201426b8334968f1de45a2c3c7029215f444d84cf16871f6419ac3350032003c00b82c9059a0e4a5a0c7d9072a14c449e470f8a6e159c2b283990e1e003c1744b3f8bc60682450c53f06fa228412d48ef851e23ba59ec03702a603824e7c4d7139d0eae1d582f68fcf06543f34b3b85a2213253dc0b50af60dec53d83a8967309dc1244a2d83a21f545164b378aa613042b84b3584fe254e2a888a90b1a254c1564af587fe0ea24d6c68b0cfe18dc4d642938ae615d41a18af50c4904961498265024a163a599c9b70af20fb42ff446b940e11aa382c557112615cc0c985cb0523117438241f78522098c0fb858c9663127c4aec54312b927164e283a8965f0b7429d838713c60b6c2668908923b0e941d180b912392cb64f18398965726dc4d34a45894a291241cc547093e20e2541c02d007a1c1a38bc3990e2e2a0c2a04afd888a26dc3624ae3825a034a263c4c70f1d2ad603480cd05912a561c48387020928ae1eb8afc83ab155c2b9826302320ab40f681d50f1528860ba8a97007d240e176849308f11e9619f84608d7b0d5c51584f886731af419c86e512061d9219cc6bd0f4a1acc36e89b1042a085c36b86430da2260c19c496f82a22ad23d2c6bd0f4a1b0c481c2790f3d1c1604c852a8d7b1af437289c311121d6a35ec705120618fc35b86bd0d661b0405a857b049a0a041418181133e05444b749038842240c36886d71655240e2108587144205140a88ae3016a2a5447b885712052b8e32d87370e1223dc4da4a218842161c51080b50562085c10a82af004a0a0c54a890392060d4c1aa83a8952b0b0c16283a69443196c39b87090562085c10a82af050626d24b7c0e105620abc03a828105061e2a3d2c55704f21e92481c5c50b62187448185750ae62bec1bf83d30749240e293855508160e9247bc2810faf08541564705871e1c1443a86e28e0b0504481438f8776) (ReplayFast.packedGroup 6 0x9bc20185670aca218c52b48858cbe1c3439d878c828709f40a182ae90f706543af48678fb60af242cc0c704a91d5e0d6875690ab2a2c428c0c700dd0d7e5058a7f105a2a82008c01106bd212e05a8820846b00dc4424091846a0242422c385090e1502004c0091691210e0048a70907f002451044d78012135a416c009105920e600488ee810f0024043483780122c9a40fc00913ed205e0048a6e8d3f002434f481180122a5a405c009151919a6004866884bb002412e46578012195a404c00910a11ff600489248ff7002444c47f9801223222a4c0090a910db6004836c8feb002446247f1801220fa3f1c0091015079e00481e68593002416442cf80120b3a198c00906611f7e00487e2859b0024166432780120c9a38dc0090e351f6e00488088faf00243ef479780121e5a3c4c0090f11088600482208477002411d406f801201ba192c00906491f4e05486908f83069c17d47bb84da20344a485848f1b25bc3c6459d8ed60b4416b884d12420cdc2ce47a38aae15cc3f781d907ae2bea3c6c191126e267c13d87d68f0f009c49947818d9e1df634c8a1b0dc51dd61de83ae8e93111405281950aea15e42aa87488e0f0024383437389520dcc4dc4773890a114c0d6828a8ee315443d745bd8a0a0a74296446f88de16f23b4c46f123d08262378208831b11bc0c6404d93aa01323b0c8fb00991d5e4bc804c876b0ed4026474d907201323a2cb3100991d0e4ae804c8a1711bc2854739937e0132397c7fd00991c562378abc8df324b402646e1908a013212fc25f00991b1e48d804c8cb3196402646b993ae0132355ca2700991a7e558804c8d1f1e0402646758f760132338ca65009919b63c6804c8cd32a14026466795360132332ca6b00991986527804c8cbb1ce4026425d84ba013232bcaa50099194e42c804c8c9f1d14026464d93160132324c8ed0099191647f804c8c7320dc026462b928a01322f5c9c70099179e43d804c8bab2744026454b8ff6013203bc077009915263fc804c8a8722cc026449989320132286c8df0099141e4af804c8a07234c0264501913e013227dc84b0099128634f804c893f1fd402641ab8356013223fc47f0099069e0d3804c835f06bc02642f585ea013224ec5030099126e283804c892f13ec026445588aa01320d6c1ad0099122e2a1804c890f15240264485893e0132241c49b00991206250804c88a7152c026444d893a01321dcc46f0c9d06c623781b0876f122c02642fb890a013217cc48300990a2e243804c839f120402640bb88de1df2035c5010099018e229804c80c31134026403388de0bea018c46f0a1900be23782f8805b1e1c0264023892e0132009c23711c5004608d82ae801300b40048011002601ac31080610046108401980310c9a195c1e483c707762044329865d016a22242bd88210c9209dc3088a0d0ce2294c2ab86690ae6250c5398543097e19944f7844d163d00b601180090022004c035862100c2018c40c865d005a204405a8889104219243088171086e296c4b98137117e044c134805c805b00b4017881680d70184011802d002600240178011015218e41e480eb028205dc43a8632804702ec030801300120044340864d0cae008c3e0863280d3207c1d240618c8a01ac030854700d22bac05dc0310cda00b411b81b680c319140098009002202ec0308611053627e2030c55d01760184322802f0062095412d8539006600b400980090022203431080a90c72279c32e80e904ee004c004801102ee205434040bb8026004400481cf0c65018633881cf0c9202ec3228031005e095413b829b0cea1974016802f05160184078885507921982030c013001200440bb80608517155c32680230026204445a80a9014a098c13281251645073e0188645005e00b40db8a4104a902ee33885570c8a01ac019864d0cae008c0098009005e00443df89e7070a0eec40883b90d020fe405486210f5e15cc2ba80bb0c1e12fc1a183e705161924134866d0c4a08c425581cf03c50a2e2ab864d0cae008c3d781190f3e26c413d8af280c32154340404d809a1d8403086f90bce17541458177076e1b1c3ec881b14b629342be84d31589179e3b8828b009a1d8403086f90baa210c1ba8773046e155c02687610516018437c81770cd20af413b88090f2e1b8448687748bab0a2c02683c90ec1018603085eb0ed2179c36389070ee101862ea877313b61b84145871500c22cd43ba45eb8bd61cbc2ea87730aae0a2c3a1866713b612543708573155e13043ab819308ba12ea2f5c28b009a1d841e485d50ee601244ed86e115de0bec3e945e7958a17ac3ba85d50ee60a2c02687610cd2276c37083c9168a1dc43a6817512ea25cc2f345eb8baa2cbc3b945e7949a06543b48771047213f425284cd0a3517562ea85e7158a0a2c02687610afa0f2457045e78ee2175426c8ac48bab1b1c145804d0ec20f243b884e113c916f6107850c876f16f4135886716990a2e14586f90baa1dcc4ed85570dc20edc3b88ac5009a1d843348b45094a2cbc3ba874d04721ed43d143b78ee20a2c37c85d50ee601343b08b2f0eea1b1c34787430e2a19a405486ab076e250c56687688bab1dc434780a90d5621044008b5085171a3c0268761051608a447480a90d550a2e347804d0ec21d0c38a86690cce1b1c05480a50d56)) (q (ReplayFast.packedGroup 6 0x1a1423e873707460df41cc450d807e121411b8a0d0a1a28f43a5447d877e266a206c3a303a714a4191403f86aa0d4c1a8803f0a52074c39284930c061cdc17f82d1070a0e620e9c03f08821cfc292843f0e8e207425f84d90ae61d2a0dec3cb11dd00fe01f873f091e0c8a01fc747094a0d5c1a9832308fa124c0cc8725037a161c58381d30c3a1a2c01f41d38d0a17b420681d28bdb17b440741bd881a06f44c2874b0f1e0b7425f8a30837b129402481bc8d1708dc451461d879a23ba2f6c26d01521a8a206c2dd10ee0f1c476432386a60d5c23a421b927624141f689a480bf055449d802505621e7c02f85790aea10b448287490aaa0cf458b862480bf0554012893b014a0ac43cf81f107da0f9c58d85ab06461e544368b170c3a17b43168181043613e402f8075008a11f407083a1081910a638c866b0e8e1eba207c36307da10b21b3c9850ef1075e14786f883a700fc0d884290cfa1bfc20786fd0dd2191c37780a501521a6c45b855d03ee1a2c13786b5032a064437b899f02fa074c35384d30af9074e0a986e90c8e0f4442685a505ba099c37681d303ae0d9c59246a792122954272888882fb15940be468b807e10a433e840f0dfa02a434d83130dee065435a85810ace252c4e780590d16045c08a821d101110a621486bf0d4e222a35fc40f0d7e10a43bd8a1303611afe35386bf15721b3235fc4290d4e1c840d88155127600943c646a78362284c214468b80b209bc0f4465f82aa0ac410b893b004a26d2214c1b1007e19fc31b86850caa1a52207c03f081e10a44d686948ba322d41f383ed156625a2214c429058a0b1c2e1c8310e4110a60d8840f02aa24ec01280a505621e7c0f884290aa222d414282890ee220bc53d83e707da1e2c312804500ea12bc1ff80e1017e173c2e1852a885306c4207815512760094214865f0362103c0aa802512760294158879f03e21e2c022807500f6038421683e707da155c13c878f0c261744257839f0a55197e0d8840f04fa1e7a207c03f0dfe1bbc0d886e90cfa154432387af0d6a029445a882f07ce0d0c25f86fb0faa184c25584450dee103c2528a4509d2020c1bb46138c2618921d6c22b043a01ba12ec811035221ac3ee4083810602240f28189037506c60d886a704ba1d8c1d6875f09ba02a4381868a875b197c0d8c1b10ece0eb43af420583c608140dc81b7094e012a0d8c25d03621bd413488250d7e1d942ab827704ba09a442d40118022092a0d8c7630eca155c395868b0ae612fc154825d0e761c3411687f3020e21744a1875f120e129402181b9007e129411684e90ec2119c1bb853d08a2147453f820d0361217625489d28fe71d942ab872b0d1615cc25f825d0e06197c3af4703845a241c25288c1008610ec0dc87030ea706240f2465f8eca1a9c4d485570aea15cc1a1873b0e1a11142ff86a70e1a197c05389cc869f09041a7472b8e561d4c3af8767820e1d9439d870d12851d4e39580d7075b1d8c12e84a511822c8426e843b08ce282452a85350a7614f422882c9072a03fc1e787cd075a0f92395c0a90d4d1b7622a81a70e891b0e25188d08be7129c42e45bb82e623c218ec461087e1104026425d8d861d9443d876704ba1fcc3af425d8d860c742f9887b0b761b743b3803f04ba1f1a2ddc45b0dba1d9c01f825d0cae1b743b3802f13ce1cac36e876501ae1cec386875315ca101424989b7105e13242ff85f515f616ec176868185ae29e212ec7650e761c3432f80ad0186031c065875304ba1fcc3af86810e56124c1768ae5080a0dec27984f5105e13242ff88e10bea0b5c4154681894e0c9403e8a030d01097606588d30902012412e48d38eca0bdc3f986ab0ebd21ee18e86dd0be61b0c3b181950ebe129443d84bf08ce1e6429e8a7e90f71e3c3b245f38ec61b0c2f9887a914f08dc1da45f38d161d94361873b0e1a197c58b85f30ece22d441789b7099217fc1eb81d88be71a2c361873b0e1a197c2f9878d0de917ce252831d0dba1d942b682370536240415b8a250ff209d218ec6c311b609dc3b1896d094a23a418e88a70ece17cc3a98545118229842cc841911a5229e14788da8be71b0c46d876312da23a418e84a50ece1a2c52988d10e550c76252845b0eca1c3432f80d715221d4c01983110e56124c176819115be2c142d185cb114e18a42da85f314f20b4416b8469063a0fcc21f88b508ea23ee0fe84f891df0b7418888ed933600ca474c76312da1b0c3b288e90ece15442b984bf0bcd23a63b2873b0e1a197c46f8199049a02540c885af0f45238e22882ce91b71b0c1248199032a1d7c3b184a511b61bd453a82ac91b709240ca875f033208dc46d48df804601843a148d394ae295426d8a3091a30b744b8839107312326245806b0b2d23160308540917f058411d48b385ea031244fc4d90bcd226e1df87c4912b01ac2ca4869890a0bea431c3bd093d1d963b2886310d21b0c2b38763129a21ea444c399112a129c4f1486990c61d9436188691112295443d4899835a194a444c5650656226227fc4ff00dd21a64348889113325042be488990d2226c3b148638eca218c44440af946a20840d080af1271222637a89170ec52216577802f13cd218e15487650ec6218c3618889007e22143454889963221ea431c8630d4e13843fb82a9007e02a4345486389c2) (q (ReplayFast.packedGroup 6 0xd364ee84d909c20d343b747eb86de05ac1e6843c8f5f029c4e682b1120a1e6a169c56d0f5d07862b985250aa615542308579014e0cfc16981e08f5f1dec3908673032a1b343d787e3898a13044d480a70c251ebe3bd867303261f8c39a87af0ef11f8e24a85730a4a154c2aa8461014e0b4a3d7c1d10f5e02a434a47af8ffe1b3211ec4a70fd5080e22981ad0646120c44c86711422080c3f883ad04791ea62a98573095f12bc25684648f4f13c423247a385da00d4446479585da2b7c2e5431789520dbc18b45eb890a06b42f5479383f61af23c6c3c9072903360618ac7019a01ba3c5c263055a0abc05281ed0306169c31244658926263a1f0c279002107d608c852b013216942d1826704ca07d41f0416f82de01ba1e0c465068a1462023c3c1008d1dfe233851b041a22b23bac411022901de3d0806e808f0dbc20a80470b7a01dc0d847718952209a3b1c07103350c263f183090ec51d9e0a485968ecb1f6c0bc80088ec70adc15c816506491d7e14f83248e9f09f44bf43af882a0eba110c2210a3d1d2e0b2817900dd1d26254851a862b0dbc18a47478062019c1bb474382e210e2277c27909de0abc03c81d48e830bb410f8199132e06da301c4a90c051cfe2a284150b31174e1cf85d285230a444e6432388a60c8a27bc62909ed1cee1a184ad0a051ce60f5806e8e6f03b4063841e8e57230452f4713870e1dfa08ac48b11290206040871302291afe24383850d7d0b5616a85f506b100fe01f8b1a8ba300fc2e84613807e184a008c03f00211c9601f89428e4700fc57f4187807e061a386c03f168d1bd601f87a28ddf00fc3b846d7807e1e32196c03f06591a8e01f8b32897700fc25d4293807e0a4a0eac03f03a91a2e01f8b008d0b00fc57d4675807e1e5232ac03f13fd181e01f8606833700fc0cd4645807e2942312c03f12a9056601f81588c1700fc4c4435b807e0d6a302c03f0f15180601f89148bff00fc3d445f1807e2b5a2f6c03f1331110e01f84428bd300fc32a45db807e28a22e2c03f142d0b4e01f82d28b8300fc4d345bf807e267a2d8c03f134516b601f85e88b5700fc4b14503807e1892280c03f0c0112e601f85aa891300fc3054413807e1812206c03f0b610f8e01f85c487c300fc2e043db807e16fa1acc03f0bfd0d5e01f85ac86ab00fc2ed4353807e12221a8c03f10d90c9e1b5843c864706b433a430982f21f6a0c7c821051e28d4056826504c6066407a81c3031e028c19342db802e0064007870683a70f6c3a0410d87c20f8c2a0407782ca01ba023c37102f206c201fc35306a20b6c39f803f0e4a12540e982d105fd00fe0e982df00ee1cdc023853d06aa0d4c01f845500c617c426b810d0d0a02a435180ff06b21f32086c3cb0f6501de02383bd1025011e3a381d3007e01dc392844d008e04343a5835506ae283c49d874f028201ac28087430e9a191418481990dae093439b80b50e461a1216dc0770e4a00fc27d41d386aa0d4c1cc837d070a0e8c39b404783a60b6c39f810d0646123424a848f0e8e1c941b78047092e14843f884170ddd011e1b783c703a6103429087f1044a104c02384d7062d10361b783c703a61274023831709ae0f6c1ca4047878e074c023806f026210f2191c1d3064610542f643238e8e074c16d873f021a0d541a9873706460f241e383ab0d0a103439243238e6e0c8c37a872488fb05dc07643238e8e074c16d873f06de11f43a7841706461fc428142db8e8e074c34583c705ba128c41e870d09721f3c16d470d87b60e4a0e9c68b0e8e074c386432388820c8a386c36f08651c0e1b584328df30dd43cb46f586aa0d4c1a883a305fe0df43e141d38e8e04341aa835307760f241e387370d0a1c9417b81d30e7e103620683a9160e02d43a787390dad103624a840c83a7074c08685430ddf2c1c3a746bf85ea1dd2046c437011a10ca353c4cf0af910361aa83530819180e1b7852283a7124c1aa81d30c051a2e03b8724871f11540d3838e8c3b0f340bb843c83ef15740fb41258aba04922a4c02915a510ee1948af682e70f14459409182e6024221ac067107d1086252843a879f10841e7437788420dda20ec421083906c621a81b0887310e40d84437886e06c2219c433036110f621e81b082eb05d40d8417982f206c20afc15f0361058e0b181b082cb05940d8417782ee06c2217c42f03610eee1dd81b087870f0c0d843c1878206c21e6c3cd03610dd61ba81b0886310c40d8437186e206c21b7c36f0361105e20b81b08827104c0d84411882206c220ac41503610dae1b581b082d705ac0d8416f82de06c21e4c3c9036105c60b881b0878f0f1c0d844b98032005c00785f0821b04340d8803f00ee1c9424084b90dae15243778b0d0d0a012413c84ef04261e9c124454980ee1c9401f87470a9217b623e874e897300fc25c810d03621bbc01f80770e4a120458686850a1b01242a5410d88fa043225cc8a70e8d0e3e24382f50515043603b84b90e4901de08681b105fa00fc3a3848508fa1d3c0358793071e0bdc28082fb0a6a06ac03b806e821b043423ec55d126104363a3803f021a125439f847d0bcd043608682d106a60d4417f447d8e9e00fc035810d05fa01842a188df099a1d3417b81990dae295459c8a80821b1d1c49d835506a2109c3a78353021a1a8c28686ef161a) (ReplayFast.packedGroup 6 0x10c11c81c08b53176c2d480c702c60f2407645a98fe216a22edc5db0e5a17b4058807d0c1917b611681950d75176e12786ed039a183405882130fe2089443f80c715161a820ffc24f091a124c24787310dda1cb40e681ff0bb6183405882130fe2031c43780e88bb7124c247872d01860904246873103fe1f34074812b0a5f1fc40e041ff807a073430680c30482010c3e681ff04b2298c29781010e5507fe02181ff026a16a60dc81a900dd07fe06182410fe206cc50881350a62028a0e6c23f034a23e403e81ff045a23040e6435f83f613e212ec9610f260dea127c24f04ba0d7c07445298a4a11da1afc35f049e010c0d988668a1b01241e680f084bb0d7c0d4825c86bf093c004835f064a0acc42c425d818e094c429806e849f093c12e442585da25821f4c86b0e0d0de617689030a520e9a1afc1b704ba010c4334305879216ea068c6ab0d1e0c8c32b86710d720bdc021820f01a1076e1cd8379011203ca00dc2a9001a02ec2f686e303b61a441e48473060a1d641af8731072a06543b58ae907b6006a1afc00d03b61a4405d850d07921c9a182c1db15221a420edc0bb0e3219ac36b40bb83b61a4436480bb0eee02a4356826f060a259448941f58aba07d2182c0bb0b0a1dda0fac27f0f15076e00683c901761ddc0d0c7d9103600e6489857c801b02ec3bb800d02fa076c1af869103ea00e436485ed0bb21b8c20186ad10fe1e6c0f8866b094e120c39888850eb20fa417683050c0900e61af8691034221fc01c86ac834319ac1af869103b600340fa8483094e1cc41f485f9042a00bc05d877703420fbe548875887d326040a386e3055e22140938129135e1d621afc0bb0eee00340be871902aa0abc15881f101521ab43a78a370cbe1b220fac1db01761ddc006817d0cd6035c0fa86ad152227cc51b875905ee1cc43648039042a1d3c2fc81a18bc216dc2fa845b0e3219ac0c885a70b3a29e404a82ed0d56068412686e28073076c05d8777001a05f451b86c915221d644f9873101ae116c33582b1028e055c2ed85b70bea1c6433581910b4e167401c8381060e025421283a483eb1e6c13b887f0426003405d877703ea1b242f685d910061b8c3f6853d0f421e220fac0a70e3219ac40741db801a076c39882dd091a116c05d8777109a244459641db83b60e7400682fd09260bdc35587d683b702ec3bb800d02fa1d641c281db0e62124c33287d683b71cf43ac400d8ed606543b581db001a1e6c43f81f1042617b437187190cd602a42f481430d221de430288a515a201c403d8a7f0a7e090400d8993132200f43ac8731036e1d040d6400d8bda1b8c36480bb0eee1c6433586ad04de17a43bc81930ac6160c4898387109a26ec1d681f506da003400e89bc83eb02ec3bb85ed0dc61ab4364826f0ac6160c489838707a2151c38c866b06be1504348843f02aa029429581f5056216a42e38075008a0e7c07041db8ed606540c980bb0eee1c6433586090d5a029c0ed85af07d20fbc2af84128c131b242a7826f0b01076e3b587190cd6053c3d740bb8aae19ac38c80bb03b61dac1d7c57309820a442e041db8aae076c39884a705ba1ed423641db88b602ec38c857507da15cc25f87610926076c3488a910eb21ea417685c10bea16dc34041db8ae602ec2ba83ed07ce1c643358429014a1cec2d0835112ed02ee4138831102a1c6405d81db0ae620bc2aa85530ef215e4280833b067e0bbc398802f05fe0bb43ac836987760e142a283ae85df129c46841db89261cc41e387268177209c41884bf017612342498731078e1f4205dc4bf104e116c41880bb0d221c6433580a510d60bbc2d084c903b50bbe0bf8449030220fc23c83c707761cc4176875883b702ec3488831104e029422d87190cd61a1c2d085a70bf617dc304868503b60b5c2aa82b1055a15d40a8862501b2037c1ea83d306d207f40fc83a5060e0bba435c2e708d5209e40a8719104d20fe58183949063205438c8825104f1c943b54825947a1d8240ac0bb0fa507861a0833d05fd02ee0f080bb0e620f241548ae90f660e5454887070eb20f6c40a86e2903b05d40b1806e902b19ac27743db8a62080c0d282ed1141078605d87190cd61dac534819503c21c9205dc0bb02d60f6a05dc5ed0dc602ec188850d832a1daa188c04915de0c44019868e817717b437186ad0e3219ac05d81e113e61daa0f0c19303c10b361c482cc8177123405d850c901f1d3c0c885a70bf2176a3ebc5ed0dc517f60ba806e86e30dc403742a58b2a16643eb820f054917e610b821506ad17b638c866b07c10d4e2bc835307e2169c1e4817f072a1ecc57482cc83c31f8c0f045b3815a092a2c8c38905be0b320f7c1ef0c09156e0cc824c817706f405d4559883e10e227bc3c706de10f2239c3c90f650f6e1e688ca86cb0e0405b83a4844f089c24281ab03710bc62568572849f088c40840b980920f2c07940738af60ffc1ce824f157e092c40a85910172149c2ad855909e209241d1819903f60bac23982fb06ca1234213807307b624742f685b3067e00e4183407387fe20542ad824f073a2afc2c88559049602e412481fb0a4e0e8c2398365084e066427882eb05f612341788073060e0cfc2fe42f187fe20542c885270ab20e8c17885f909ed20260bb82bc8fe70a140084409897210223d5c7ab0499))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a1c6c6b705da12bc0f08503080a2bb21c0c039105e1b321a9c453035a19c412b403980721b22139c6b70c7e02a405383530cf100e6139803885c316f43a584388073020417088d700721b1452a84db08d500e604080390cc214d43a642e18ad220d201cc44100721b2c19b85570d6e18fc2b984c10a5602643f783d50c2509ce2a38081053615ac2cc841100721b2c20d823b13f6224c34b87f9120100e6040829b0b0e158c28b85d50fca13c44c286c5088200e420c841b0d82119440b86ba84e313e40fe81f30559080e23a847903f6067a09bc0a503021522040c6b70c7e020433c8015073a04dc36582030d8a0c4435d82f704e21aaa101c5570d6e18fc1d787250fc615ca09bc0810cf204dc00a86b70c7e1b1418882030d7609c61768adf04732c4c1bf41378d6a19e409b874f0d6e18fc2f486cd04e21aec02483cb047209cc29f823f1322183a138c6b50cf2005409b81930e9e1adc31f85e90d9a0e7417e82f705c209c408385cb15be0bb434f86c884e309c454e42e1930e09ce35a86b70c7e29fc5058071008603cc0a0882d055e1a5c13d860a826f19e41e4881b0cf200541ce813707921604138826102d61f6439b413788e60f242c08271072a09840b5853f026e03cc57c8a7e8103020435a86b70c7e09cc1708193003e09dc13f86cd0a8e158c2be85990822244a00fc937014a21e43c58561055e0ab40a885bf0b4a007a170c08104e61ad436282e10d8a1adc31f81c90d9a2c6436442e182fa09dc13f86cd0a8e15f42cc841105c109ce04086b50d6e18fc0aa85e905621b342a38937055e09dc13d85630c7e1814423804481031adc31f86cb04e6155c04086bb071a0bbc1c086c4871b1aec1e3838d0e4e1b121c6c6b7071302a43924381832615d434383ed07ce2bf420940818aae15cc25f80a90d2e1adc31f80a507021c9436285a110d605fc0c1860f04ce0e2407a8080870315d42b984bf0d6e18fc1d783e70d8a16843b0818108921cec249847686e714dc2b2856709ae0e621b3c59107350d56240838e862b114411e42e189a62ada05bc96107f611e405b835085330f2423e426182d60f2421b42598e960af2129c53f0a620e241c28ae304b10946253899c8457033c100c3bb0f7d069625283750a42148c25b846e825b095415e8ae302f204b400581b7102e012a0c6c2bd056e05c413a418982660f920bac3bb1031050e14c87db064a22aa086c10d07c900ee254803a82071394269801681e3104421c40cd85ee0eda02ac36f036100ee02483cd0629007e0f68260802b00541df803b00aa0504549801e80ab00ec00a80cb01e223cc024804304022b2c0d481ad00aa01ba027c03b002a153406583c3009e080456581a9035a01443a8806f0a1a015609e802f11d50146021817501e1013e00a83c3019629da01dc01501962214333401f802a153406587e9049e00ec31982410fc223d43e281a9035a0f14017801e8077032c01e83bf01dd007e065838d019a028c4e4813507be040a00ac2510a8e00540d2803b009e09442a386c1003e09041a78a7f008608ac028800b13d20ba2028c32b069201543a9401f80760b24360825100a21d6401d801f05a2013c3aa8251049e1bcc116802d10ba06dc0ff8441033211dc23084f1097e0d9c11681e5036e074c2a38a8b04a627c40c4403b85c21d6424284a9034a1b04128818d04a2161c12786f30186050c02886310d4a074c02b803b10a90b86170825114fe010c032852f0eb10b86120823f0c62069436080b1045a1d620d2c04f032a1d52027c251009e0124253868f14fa00cc3ac81a506e629fc29e82410be618c20d2c25105c20db453f8a0b00ca207a027c2510a8e013c00ac015047e0694028847b0eb1013e17b86ab04a2161c12786f3009e030c318404f809e094453f824f0de60d5429e8848809f0bdc3558251049e1bcc173804f06cf050c3524355894a006a128c251049e1bcc3ae80d70e12196c5674251849e094437942a390e21d6a128c1090eb9050e44285870186050c02883c913be0d520a1c5870186050c53f80a700a21c2432d887f101e084c36081b703a6094403782a301d1050e05387090cb601c403283550286203c43f879b03e218121aac3c906aa006a028c03d0086014431843558fe20634318803d036e03cc0d485fc81870084120835514fe0d9c06142a787620dfa061c7210ce6030c1208093049e091444287cd0eba0dfc0cc818104aa152409a81eb054d0dfe481821f089216821b3c24106aa29fc3908673012606543b781910b5e1bd41b3877a86ab010c0618355086a03a21aac0430473030c120854706aa0962010c021049e1bb4061824104721cd42a38a7f04b2010c1aac277158508e612080c30f9a03d412786ed043b157413f826483a708744de4051847e29fa010c731049e1bb42d487bd00421834028818d847e2b4411c8a7e8043093c37685a90f7a129401080518e6a0654380865104fe0722010c24f0dda00f40ca86bb045a06dc0d481ff110a0664220847709e2151c2c387010ca2035c01080ef01d20f240a08705055e1ccc13b876680431ca427886bb0a8e11043808651015a031c128825300de014401082d105ca11842598193097e07940c685db07f20e941c081d306fe0d5400787330ad215f22edc5470b3e15a40c445a98b52) (ReplayFast.packedGroup 6 0x9a4099869100361bec11187190cd600e43f7878f135602941f684bf0c2628b422282050ed517b600d86fb0ff209b414e87fc8bd326ac0c880a50d0e1a140b744818dea0644343428d917620ba130c01b0df5026e147809a8267006c37d813300721f5413489c08267006c37d824f0dc604cc06b81070e3219ac13083cb077e065439882f70eb21dac0c889670b961de45248adf03320bb4245864c84c30f24099c01b0df605a4076801b0df602b4099826d04d21ddc01c801b0df6093c37181070496208413b828d0ef212044048325082e0982240c71913561bd40ec85d712f904ce00d86fb049e1b8c0568169049609dc15a811302660c921aac06d02c2202a0fec1fb03fa09220b9c48702e60bd4024848106aa20ec3ef45e3802a1b3a23cc2c3058e11e22edc3850776151420a83b28bab19dc05a86a48ba32a443aa45b9918e10aa2d4c19905f5166e0ca85918072245c348458f8a2e19f21a9c7db056d0206040835289b31a4426c86950a2e19f448b80391002166a26cc7f70d2213642b8868c83db07b4302457189c20d022b0c2ed100d0f0601184db078108ce11980388a9b133c2a4c4df05b514be14385510ba21c8c22182b0850f1544502828712a5145e31b867f0a1b04245674315870a0b3418a82f689bb137401c44e5894a1fb2269c48b0ac62312259c3c3103100661b7861c801f006400780170595129e2908a3306ee126e04481c089230bb4379440188022b721aec2ad042e26dc2f8840d13521a141ae8412848f0bb42928527048e240a23ec9ab08f723dc2ff843587da2c2a213c1ad0c9d08c6118803887b30f64408829d16950c36186804a87f709ac01c43d985721d7c15f4219855207140be821887ab1bdc3b683c58f761aa21dbc57d0aca159c16d436587761eda1a4c6d1009e19fa132c42d07a610aa0fcc1fd13d9071e0fc819e835f080c53c85b90bc505be58286a282bf057c0b7408f811e0dda066c455035e114c28380cc838b00e40e381c504da1bb4136819505de1bda0e2c1c7038a0d9437642638aba0a3c13241c586e6160204dc55d104209940e2858f116e026c1ec85a4838f00e41db834882470c840e3855f04ce098c09185a4876f09b4493837190021bea096c399025a0e6a1a4c34905fa0d9618985850e1e20321a4c3650b02252c1a4858486cb21341cc8537128e160a0ebc55d03ad0d060ca8038825b0e141e7411d870a0eec41c41158e9610dc21e841706e101363ea874880730d9435a812d0d9a04543658a0d0d2e013401c86b3015219e41e5804913be03bc19280ad0f550456364804d0d86013409686cd06ca1adc31f86c515fa1f5425489d30cf202a40528697139a0d042ab85c0809b1aec1db86cb025a1b34364804d022a04721dbc6bb025a1b341b286b5141a1a5c054804d0cf10cce19989128763154441784c1098a22d4148845d11aa0d621d5c487115d0e3e1e38712871b0aac008436580721acc35b863f07c104160058104863b01ec30342738936167a100c5b301d1078659b8571098a104a0edc52b07aa15d20d0c5570f6a11aa0a9c1db08790136364804d05fa2a4417b86c100721acc40086c5092a054c3668967079206820a9c7f7097e244c42682d10639013635b863f0d96054c36283810c7e2a4436086cb02a61b1424a81e10d9a064c17e82f701ae1adc1e4881307360b4408a804d0d2e0bb4053883314f107860c984950aa220bc222845d0975054e36582fd15220bdc36080d70d6e18fc0f0869702a61b34100854282a700e4359896707922ba43d9860f02fe054a0f0ca9105fa0bdc0f080230a861b3443883c9072a0e6c3ec853105c61b8446b41e188b62a4436086b709260bb413989a90f52078428142a780d6167a0c6c06b090a14b431c841505ed045601c86b3031a1adc31f82a7091604540cc824904ee232429a85390a6e153c38b83af0d89045603586b70c7e237c36283af090a1d142a782fb10260eac08a42a78d7606340838493054e1b042a28365071a2a4433c438d8d6e18fc05285a10703155c1d7436580721acc0c98181030a1b141248477094a09dc27888c114c2165a153c0390d661adc31f8a5304030bb456f82a6831b041c01c86b30d6e18fc1b283410d7600bc10082770492092c0c080ad012a06342e58a530d8108061c0838d103606040c2873f04010d062b6803906821fac35a83390cf10e3601c86b30d6e18fc1c0881b0e7e1b045298794870300e435983bb07921b04529867886cb01ac1b28277119214b429a881b009a0f1c1d5436580721acc2b686b70c7e09241258199030202542e583390faa12140dc420192061b020c6c5450401054e08380390d661adc31f80d704c22a442e583f906ca1b02096c0390d661adc31f84228083154c2aa8358807300e4020812d0d99050e2428520825b09dc35b863f039102060d684810285010602086cb0102093c421811d948e19e2020c6c900721b3404082a90aa20e0425f824f0faa0ed402086bb0926047436082ed071a2b9c248819902590476040856d0a9a23d4432818d0d6e18fc1d783e90d89010604082a90faa1b241da824f0cf212fc2548603023a1b042a688f510ca183c50180410fce1b1208ec4bf0aa225ac1ff84f1095a13d428e8361084e10ac1a183e702a604744ab434182e213da19ec341067a)) (q (ReplayFast.packedGroup 6 0x65435480610906212431080930b5e1d8449f86f50d5d097612e814b0d3109760d686ad090a040c0dc422384461ab2114c1f50a19088e22a869b0d3a18ec36e86b104461a643b9825d073a0bdc3ab822884bb1a6c11186990dba1ac434e863b002a08a60fa867684471b74358869d0c761fca10dc38510c506961b582208347157c385414b8d361a7431d83e081bb09e4386407f83461dbc03f80dd02961ac40aa86ff069a1dec3908673090209ac10441a381ba0d343bd87210ce6108206ec0dd09761dba06ec0d708ae068c37380dd0dfe08dc26987db034a109a06ec1a30dce129403f8457069a1dec06e8a0708d103761688175028a054439a86730eba0bdc355849305da1ea418180dd04b9068e06b845700fe129450480d90ab6288a03fc07f069a1dec05486b1014a068c37f89ab0e4219cc07d878f0fde0fb430984c10ede09ac39086730e6a103c10489b7160a00fa104c4a5046e09bc07284dd047a0b8c461822302c20ddc104851c834701fc1a6877b014a1c8433982b10f3e1084109876f094a05bc135826f06161374171877f0f220dda0b7c9b7160a086a07dc16f136e2c1403985c080ff0e2425d876f0452134437f8237094a03f406b80a90d6205c450481750eba03ec088805d00ce01941ba807f0872148c2908b1107ba1334018866503761b9c0cc80b5049903f61b58b2881f7129450481a301fa03ec30884510e55068e0ba84a5141205c411b8a950732107c1ef80ff0e8618441ba806f0096068a20fc4a5083e295421c84cd06ea13fc3e444d3846e1294512825889a308a439086730dad08a625d876f07121cd4390867304521bfc15881750eba0abc0f880a509ba21d42f3813706fd08a6102877b01521ac40b880e5045209dc2ab885a89771c84054834d0e4a1dea1c4c4570ede0e243bd857113b90e2622b876f0e420e22258c1030c05128622985ea89330f1c1cd4457878e0dbc25182dd061e0e3c39e883d132a00cc26d8498884302944e683fc880713c42d443fd8b8a254402043ef81fe04421ecc0150db5020e081825309ba0c2c0418376854b10d430041b180de105c15281b0875b12c413340998132171a1d5c6ff049e1a521b3c48f08820ab415789d900f2272a0e3c8fb038e11da0e5c6a10d4a1a64220848f15aa091c25d41b388ae072c25e405b80b606ca0e9c367072907461668394838b07440e2403983a600e21c8c7ff0071088611080388683100c01c4339875a00e2041c08300710c4e3368038861b24a401c430b948a00e2145c1d10671021e043803884eb135401c426f884200e2135cb21007109a6420803884c72ae401c425389d200e211ec649007108be2718038845b1fd401c422991fa00e2111c22f0071086638f803883cf079c01c4205922e00e20f4c9070071014e02980388397072c01c41e583a213b20efc1df007107760ee803880af015c01c41e384de00e20dac229007101760e8805c8367079401c405980b200e20c5c4eb007105860f1803882a707a401c413983a209d2099c4d1007104862708038820708b401c40e584d200e2039c4c9160a010200ec01d0d5a098403986e3049e1f4a039c01d0d5a02a40a9801d0d5a0814072869102a6040c3bc828f00e60fba081c2610d220f641358039003a1ab438c866b032a029c0c8876b0b5e168c4f985f70b6a1cc42ce849314f20bb41f740e5803a1ab43e98153003a1ab4449877701ca1de42ae828f00e61d64077c385077e0eaa072c0e504c2158c1ec826b007206543b584d30906128439783911681039600e86ad0fa603bc130815302661b8c29c853301ca0c94064813b02721d644b385990ef1039607280ef013e04cc0db818b04850396077853f01ca0e52077c26102a604cc371853f01de062c081804302422a7c3ac896704321de2090c26102a604cc37180ef0316040c02185390a6614f4154832504461f540da816101da0efc18587590516259c3bc81950f2e165c3b5850b08cd040e0db832502c203a2077c1330486098447280ef07de0074356815302421cc409986e311261ddc13085390a6614f41ce896705ee1de43cb85990b2e13c410c81b50366040c14585610ed508663cb853f057a039c1ca41038a7a0c940da841b0206119a077c15302661b8c13085390a6603a40778811077e088c3ac89670ef225ec0db4121847a086404f81210f8e1a4211ec53d047a1dac00e86ad0316098405486910092208c1a042198266090a0a9c261003a1ab4054869102ee02e40bb83c902a5081644987768267098412786910243007405486ac803b098415482630eee09b400e817106260afc3b581950fa900760998691040a1de408387190cd60074371828f07fa048200ec2a902661a44102877904c61ddc10c876b032a1f5401c88b70e3219ac05281f70392273413b83570bda094c03887f907320e540d481d303720074186426382661a441028779020e1c6433585f11356048424086e300721fec2f64121814a0a3c1318121149616922f8c2a9020e05c42f880390faa23722f8c719085117b615480390faa09a415a811700a61f6a102c261141a08143bb44298aae1e3c2ba84c3099207641eb8500840b081409986910e3219ac24042058552081401c87d504d20ad45508796840b04cc34885ed0eee006c37d87f902e205b42ab84290072) (q (ReplayFast.packedGroup 6 0x3d640680f6810b01b44008329076e04844938085009e01b42b3838712560fe41f280f50439022e1c3878c80db022c2a68135042601b40a0817104d20ac40e241718b0a225c081406d810a15342be854f076e0dac036843907f205c4242851882e3256c02741358a9a0edc1b5806d090a148a097c6c70f82121c17b406d810a013c09782db09be0dac2be854f00da09a40e281350062147c10988bc826b021402784df06d6089428f84f104fe1632036c08b010a04bc16d84df0b0a15f429b817506d6225c081851f0062019c036808b010a0e541e4817b0ab1022e045812f899e04ae2b2857c821f05dc15f40f18a7215f2045c08b0a9221cc001836b010a08dc291851f090a11bc40480a909b1022e2a4808b09b2071c2c2408b87920cd2042c1710fee048404284111485021604282e10df2022a042c5630afa137c0428171168502160b88085082215243fb408b8a5a14443fb4085810a0dac0b882db0ac60dd42be86d30a221454289852d026a01bc10581b8810b05c42b180f10b3214b42988505010a01bc21c812b113a0f9416d4085887203c4296808b010a1fdc28781c081e31fdc087806702e2137c09082db01e2057c2b188970b01043e0b885630b0215f41e4843909be04bc0bd810f0da60b6a0b8c5630d4d05ae3ba804e82c710fc2208772822b05ac00140e5807a0b2a02dc0e50005013e08a801d02e21dec02d804f02d6058c00187f105a61dbc1e48196818708340dd404f80b60f2406186ff009e1c8433983e0832f129407e88c30fb22652061c237057a09dc46c804e80b7016c3bd80c3032e1dba0e5c0430401030e02d877b009e065406186ff04c61722061c05b0ef602561fd89f480ff0254125405b8e4219cc1c0804f0e4219cc3b789ab003a1294225805b0dfe11ec46184a5047a040c26e825306161d1c28d405b8ede1c84339804f003a129422589ab048a08dc05881c10372010c0cc8a4901f608f410484dd04a60ee402d404f83961bfc373807f0d2a00540fc839d05ee013c3b786ab0186007437384a5039a2824308404f809e05c43bd87210ce60e020fcc6e700fe1a540b8877b009e1c8433983110e0a1dba0e5c6e7055201fc1d541c784da03da0d0c6ab05ee0e7400a842682371aac24180610cca212418a404f8236013c0cbc17d129a007208dc76f0dce065403f811b0d2905c61a6801c8237093c1e4847301da0e5440981a9007214c41038a82809f013c08ac69500ff01fc00e404f8dce1dec08a876f06221dec373824f0dfe04543b78557009e0e7439a82f70d5615cc25f83c9072a030c1ed83e8822b1c84169872481db207407980ed0086214207bc0a9000501560b88002808f1a4c2bd875a80071ab400186a90236015431d869d00061aa402383b10d61011e00186a90d3a18ec023838100061aa408d80558d5e06541024047823603dc34c804704ee0a743cb874b049602b402a85db0ba901561e48a98808f046c11b80f70d32202402383f9082a1a942ea83a900aa2aec0c64055878e0dbc3b88114808f046c00186a90b7a14b43a584f100d6201c02386a515760f1c02a40f7823603dc2a3829b04b228e450540f7846e046a023c369008e00ba001c0030d5e200435640998992130c3f786f503b2064428080f70b5d000e41280030d3a026435881a105ba1a84017849306d21a9455d87a9023e1fba04cc82f097e11ac45a882f104a000c34e82dd0d42124c0ba86a5095e2aec08f40038aae1ed40e586a1038e116c3b084930aae1a7431d878f0fde26ac1a1800306a21684295818106fe11dc04c84ad0971000e3c785570006025c0cb83ad0bba17020e5c1c704ba09420e3c69d0c76076424081911511052e2a1890306be119208dc11b0d52065408d86a904461104247869b0d3a18ec13e844503960ff44d589510bc2104c24485ef0c4e052c45a819306ce07e40e384430b6210b403d85ac829718ec34e811b0d52108433b895113560ff40a5856f0521052e08d86a9088a088c220848f0d3a18ec2308573139a0b4416a8527012a0e6c17e83bf02961a920e5c11b0d5209f422282230882123c34e82ab039611842bc833f0a01072e13e82ab02361aa434d844504461104247869d097e131435685010826122445a85750bca17bc31386b10a9e0d9c0c98277038e1cfc258824503950aae08d86a9044611040edc55503b509f635686af0d361a7431d812104521fdc358425d89ba1ab20eac82f0aa2163445483d30e75052e55d83a68237052c34c811b0d36116c111869d0c761ab413584dd094a230c13786a1005e119c52a82e7087e1144167809304521ac42d0818112062974352411f95e2140419d8a6682370aac168869d0d36088c08d86ad10021abc4db863b04fa1a84297805f0cee047c12e83bf0d4a2aec415832d03a90aae356880103421aba13ec6ad10021abc0b7c2dd0341047e08d86ad0d36088c34e863b09261a840de8677014a055415782b102de2004357411b8d361a7431d811f02360ab413e8b1704f6189213ec6ad0cee0f2412ec4a515d21ecc31084510fb21caa10acb1706ad047e35688010d5e1a6c34e863b055e0ac413e8215042e103437a411b8d361ab440086af04461a7431d838d05561a6412e81450236047c33b8885037a1c5212ec2150bf22c5c1ae422384ba088c0c8869d0c76) (ReplayFast.packedGroup 6 0xacc1ba80310a41088e06c815f03a9088607c853501ee03840c4c00f039d03be24280ef01f2052403581c7031608ec0c2806f0936148209dc13b0311030600b81010181086e22a88e683eb086c0fa86be81df08140ca88010ada0aa41ea806d100202a4346824f0dbe15744b3828f01de1d5210ec169057d08561008584842701ac43440bf870a0eec06d8207017e1c6a106c30d059907d609d81f4810f13c40d84077832a021c19c81ab00ed05ee099822082630dbc27b84a9086604c400f87f1111e135a083c107112d04e6083817a8223041c09c40038222000a089c1130005078e0f1800282b7056c001415d82ba000a029c0530005015e02b800282db05b4001416782ce000a0b4c16900050806136800280b3016400140ff81fe000a0fac587083900c62c38030809f167c02741db8b2a013a0eac599009d071e2cb804e836314b402741a3882e013a0cfc41b009d0636284804e83170a7c0274185853a013a0c1c2a1009d05fe20c804e82bf0a6c02741558a0a013a093c4fd009d01ae035804e8247164c02740f98916013a07bc56b009d03862b4804e81b7151402740d98a8e013a05fc3bd0f7102ee18f812281670f5c34540ad8a622282041c2c105a901ee03083c080eb08fc41b407182060c2a02fc45b038d011626e84e480830fec555402581be1bf200dc15f00050036006802500821c7433786d6801b01140aa82b1001a009400d8041055e07c4337874f0c0a08f4135826f00f601d439982d104290116006802500360104052871d0cde116c104873302ea1d6c11c823c8083006c400800c804b01040528155004a26ac05980fb001a006c26e8045091a11b446082dd0105011600d8041014a055401289ab016603ec006823d008a149422484470b4e1702022c041014a055401289ab016603ec006801b047a26c43cf845b00e201ec02285a1085a060423b873b0b1215cc2a9805e80e301040528155004a26ac05980fb001a006c11e89b10f3e07c422d80db01ee0a0c09b805f08ee154c17840418082003200fc411009d003600681950e22198c36b800d815202ec093800d0cc61c443b6801f014a155c49b87ef0f1e16841a1818304ce0f5c1fa80f90bae186200fc0bb024e00343b686630e2202940aa82b10f3e07c44d580a90aae1d3c13c85a101b6060c0c28075008a099c29585d301c1003605d81270152000c00f80bf070e15ac4dd80ad0cde1c740aa82b1055e07c413b874f04f2064c37285bf001a151c038804500de0fe4282859e817f049c056866f0e3a055415882af03e209dc05285870e9e09e40c989cd0dca16fc30a861b0c5224142a3807b00ea01142dc826501c20fe41d0839f07ee068c19b827105b6201c2b48272803f02ec09380ad0e3a19bc15480a5126e064c2d1801f0b9e177c13b827904f6067c37286450b7e151c158807100ea006c07080bf01b20f1c1b7881b0ee206c206cc71d0cde1ccc1bf818c817702a400180d7009e08040c581e3017605fc2b380d905b5062e056866f0e3a07d2093c0d70ac602ea07bc287024e0a2430240bb831603dc09080ba81ef0d0407b418b95b6145c4ee417f8aca0ccc2c14151814e19d20a5c32b087505160018269003902c608184850161049e2a881d50ae9037e036801c81b3062c2c24041815202941548261016608240ba8127028205440a280df01b2052c106823d0082169c137817f030a0b9c383878f0426076c2d3817f05ce0b340c0824d030a000c30984ab0aa629542ba838307de0fd41bc80530c2e1b541f18ab50e71084e1a187ee8083051405980ad0c36189414382130ae615e429385550082102c19f833b074a1ca410ac493060d084e311861b0c2a084c205821500820fd42ba4215868615d429383a50e52124c19e421386360c84265420d8052196c32883790479052e05480b30851049e05982b1055e00940f8812701c201d449b80da824f0abc06b82a904c2082415881f1004a02cc09380db00e2085c13782e7009607a206dc2150c0902ce05682c3058a192c16083190e22052c38c82090e0205d438483a70166036406d82b1055e0c040f8831c84130e3c1e382dd06de128c187883d001e10ec29d884e82df155c497414b801a1e7c0aa82b103e202b438882c504121c2455f840102de013c384831f058e0b0432582c30e020bdc0a585430c5e124c415840c841302b438882c7058a1cf438085c302aa0ac4109879f04ee02b4388856d0412124c11e806b06460a2a104c2c105860bfc1b084a504122a0428e84cd09b60b6a104c4f110be01aa056c20d05820b1c38c82090f3e0554158821303e202b410e8701092a1184497856f0fdd02b613b8719058a0b0c3848abf074e0e8c3c2804f015a0fe4368854704460a9c29c825e84470c7c002848f10be11e447d8aad033d087616382c1043a123c42f846109e212fc3a4421d877a0e1422686bf05ea127c1fc80ad085603841b088ce841b08240aa80250841082e2a8852a841303dc0838557125e1c92103c415009d080633187110452013a0b9c3cb02e5043e11b810e83f314e444140eb922215fa047c08f0a31027604e80ea822f045c00141cd8fb60acc1ba8522838f24441a58776838b1d6c4b386e4832f1cec41741718aa225aa042c73300db01b40458084826b1d5442586de810b13640368567010a)))) (q (q (ReplayFast.packedGroup 6 0x3434680150e5a1dac4d48711007a07fc17685570525032e0d1843881131b7c04486f7003a08dc37b803901521a343e583c9057a16ec06a40b38962012409883168113198c03f84ef0ed9018e06580be807b01fc3b6806b00c500e601e803900fe1db438886630166022407186f7049e0372071c089016600e403f876d0e22198c2974089807201fc3b687110cc6022206ec6ef0d1902ce01e803900fe1db438886630166093c240868c8167037401e807f0eda00e438886630dee00343468015136e1dac0e180e301721cb417687ef0aae04640ec8adf032202ca071c07f0eda00e406e86f7136e1c44331814105620abc10b832c81bb00f406c80dd0dee003434681150792261c076818301d5037606c805502be0af411b8325034607540d8853901c21da435c403d80721b7c01e80ef007a1b7c01c80dd0d1a003437b805501c613dc09a40e380fe0a343b640dd807a1b7c04cc09912160a6204cc7110cc61fcc37b403d8dbe01fc3b680390e22198c01e868d0bd21a3400686f700721c4433180550ed608dc27b872d013206440528b0501760274314802f016e03cc3aa40b7816a15ec17688fb06f5027611b848504a902662468ad904a9022604c878e807b1b7c01c80890dee00f436f871100fe07bc3b6403d822a0f241cd876b09ee0c9c21b814d05d2081c001803d013902260b4876b046e0af413b81cb01a900e605b800d0d1a022403f876d0e22198c01c87f30dbe00542a881710aea26ac0cb4039816e003434680f102ce056c03780dd0306298c071803881e302dc006868d01ba03c405b808901ba1dac03f876d0aae003434687110aea26ac1f6810301720ed43c7872d095e140a078c7551552226a05bc0b70dee016c3888663084603c205bc6f7016e05b40ae805b01aa079c15b40b78dee016c10c80b70ded03c611686de81d723c43c440dd80fe0932044c0eb001a1a3408a83c9073610dc21e881b07f20d1404480dd0dbe24ac006868d003e2a1c06c81c7031a03b2044c0eb001a1a3408a83c9086e0fe421e80dd0dbe24ac09e8115003e060c03780530112218400140dd80fe1db407585570e22198c06e40eb8dee016c02a82190dee016c07587650dbd03ae37b8055016e09dc02d876b09ee03ac346857b023a1d52075c3c9041d02de02d80d500a6045a03fc07f0dbe1dac05b86f704be03c42b68109001a1a3438886630ba20e7411487d90796203c39682f715be0bb434f407f8ada02dc37b8109029203ac078810700fd03ae4b280ea80ff02dc37b827901e200343888663032201fc2e540f1816e1bdc2b681090292139c2be40b781e2097c05b83c501521a3412786df12ce1d541df87d9122103be3888663013502de05b868d029203d205bc25f01e2198c12786df0ed603bc11b84df12220e1c42e872d0fb22b641df83990eaa0b4417482ed11720bfc0cc8363016d03c60958263150e15f40a4854f0a6e14d4078821501521a341cc82e5049e063c36f42638ace15f212fc06d0ed508ee11d880484bb048c21c405980b2045a12ac06b0a4228cc1ba81f6826b091408e8134810f09dc1d4837b07f2021a116c22d02ba05b40f38352849705b4037423f82f22632114c149122215f20f7c66308f9077e0c18256830f09240f782ac80c7198c03181870dbd018e388866304520034346865908a6018c0ed816b03be068c543823300dd070e006868d01f201ac24286c703860f2411f86df0cb2077c076423f8cc6061a0e1c9b7001a1a343888663135603ec049861f007a152c15286de80c71c440318497095604cc25e87ef0f1e155c0e1834304ce0f5c28140798496042403c86630e22128411f424b8dee092c12a86f30dfa01b44b384a10d9d092e315839d04ba0424006858f049601e603c864b1669097624b832b0dee095437e806d099e121404742558dd2191c1d841e1880e1014470840d098a1e940f041f781f201ac06a822103ed013e027800d0d25013e22d810904ee097410f82ed0332201c2788b0f01b207e412a8b1d009d097600a8b0e849b198c3b684ef0dbd08d600686f283ef01ac0e341ed82be0af202bc057022d0726127813781521a4a092c76d0212049437e8195036a04dc34980a9032a06d4020871d0cde0adc13b81c8826f1ccc42e8776824b04dc126839d0e3a19bc3b682fd04ba1a4c05281930b5e17ec179819502121bf4054804103da08d40fb81250b7d093609b825d0d261db408486fd0e3a19bc3ad824d0dca02a40ca81ad036a01040e482770d72095415a824115c50936052857b016a064c14a824d000e2cfa12ec76d02121bf438e866f049e097209bc76d0e3a19bc09b825d8dca065421141ed8776015410741378eda042437e871d0cde09141278693014a04dc054819503ee049402081930f0e16fc3bb8b3d061104de220821f08ca13d409b410982121c74337822880f3157413f86f1055a04640ca882900f207b2107c20f0735042608487110cc608a2084c2a904c2065409085850212078a128c1e30fb20c32125c7110cc6005411fc7f30dbd083e0a6811683bf03640c181c6830b03dc0708a3e821f081c06d81da81e7081c06d836481d3083c01881c100860352048c10f00da0354088837503be024206ac18b030a01ba005c00b007a03cc07483c301a90626110816b01f2062211cc7db052e) (ReplayFast.packedGroup 6 0x58c1e486ed01da07ac0d480ad090a127417d40ad8066002424a86470dd20f242a882ed15ca11d405684f303c21f0c41540e380160064019858f0012003405480f080330074005801900fe00cc0818177057a09dc1e48551129e10da00cc00b003a006431b867f01c9006603f801901ce009601980090da2190c1d84019806601b403f824512b221f4211400b803a01fc0198109004a08c407183c902ee093c1938437057a006409e800b05d20e6a071c06d00661a4c07580e30dc903ae03f80e7861202a402d40e580660ec4004404d89e22872016c02d049e217436a402d8066002403f86fd0dda1b3c2f18121009212a41ff804d005a06fc278848f033214a42c54047851e047402340b982d202e2071c28f0af605d43ad40bd8dca259c04aca910eb501de054858e80cb20bc019404f83ea1afc1ef81128067013c019889301c5013e07180a9009e01fc04a80e3001200cc34981b5017a1ddc0358485146601dc03281f6817b1a4c0c9824f0dca1c7433780e50e66007405385a30b9e039c0cc837f0179039e04c81b5036e010c06a82bd1022039c0aa821103ba147c51d837681cb0e443bb409580fe025402740e380fe02cc02740df84ee1d8c06a40d380b606d410e40b380b606d405940cd82ba092a064c6830e66194438085e8818f16ac0cd40b3856e0afc0b680d4815702a4341409981320adc45f82b88133062c11d80d481071944380847d00a101a6168812c80c723dc2ff404f80fe013a028c6d501d60e7400a404f809e007409089dc809f018c0068063006600240288693003a01a437280150106013c1c88732809f1104337804f08ca0abc15681f302ae051c3024083802a0e7406c806b019a06b4058834f0c8101a600e879d02061a4c38e866f00d200440c9804f0b961ccc524804913c101a6349871d0cde12140c980690b95014603180330012014422f878e80d303e403586c7012629240cc821301ca06ea028c05100d2020c31b867f07fa155c1484083803a014403481030fde15bc041885d0e01020e1fe845d052225643288ad50ead01a62bc857307da0f9c292855301061182028c78f0982131402883f1029e21fc3cd87ad143226ac0f881290ca901463c7801d02061fbc03480010586001416082c70da20c0c0d78035005900061fe80510b9a000405540698ade215c497805080c700cc020c041001101462b783ae80831bf43748647070100ce06f8033012200cc03186e50082032434980510eb6081c0344051816a0144034c1b101c6031a028c3f903460c9415e842f00d10106004803300c6010406a82770dca026409b83c30b66014204cc6e50eb615ec182803c8083035411f8195008100e60da80388123034c05981ec80c7018c0198009003a08dc04e809904b20af40aa81b1085e10c428f84bf0012110423082d1110e0e4c29b81c680c7018c01980d502f200741ba843880c7002426380ef00660354091801f040e062c0af8277012200741ba8063046605ec2bd8a58812300cc00e818b064a03541ba851f046605ec0488a8e81df00cc06a823f0012065402d40e3820e1d2a064c177018f0af4059c23700390266246848f04a9018e1ba801f024608cc0bd86348073015402d82ba8067037c07a800d00661a4c00486370cfe031c33f8724806700240ca803300721b941e480ed130e041201cc009003a00e40598099073a018c1a48643018d026608182f7011a038c03584850216084c1a38133044206b40b58634811b123c2208ad5018e0b0c00282c1035e1c02019c03300ff0654004403381ea002401980ef003a023403f80f3013200bc035407f8e6619bc38e801d048a1d6c17b8193014e16bc3178b0f110206641098441033a119427c80c9121d00ce07a83c9001203bc00e80b3021e081c079807f0e0600bc019800e81670f24059410f803a040c17b8115023203e4071806b090a042c1a381cf044214f40874119848a123c4ac8783018e0b0c1608701125e091c4158186822b1c2432d80c6821f05ac07c806b090a1b84519893c81d70bdc01080ea821701ac0a1408d82060f341b7808d0c05041e0aa801c820b036408240f5804a002432386e9018e03d2082c1a903bd03d600480f18dd21c92077c039003903ae0d6821281c701ac18940c7818e029c4e689a9088a0d62064c4b509f1031e1f98b08813301fc1e1820701b6043c29b80f7076608bc16d80c903490236117801f0865022610380bf070a0eec381807f05b603dc09d8437011a04e203fc0e1024e043a01ec4d90d2500e61e4839b022a13dc1938437029a0ba40d1801f020a000a019c0f702d5002603f876d0072224c01c803d0112002401e86f7001a0f1c346804915de1dac01d831700660b7c22981ad0cd227ac063825a801300f401c80090dee0226127808880131cb401e800900fe1db401c87110cc600343468015116a029c1f983eb105e1dac04c89b701bb2c141ac40998206140c25783b4807b00e401e808981521a3201ec6df0132002601c807f011200f437b80d303da002408881b481a7057c12780d902ca1d2c0d487dd04ae07e41208223040e034a01ec03d01120034346801500920f341ce89e90ed600ec18b803305be01ac283861e807b022401e86f7049e1a340548038807b01fc3b68039007a1fbc08581d8807b022403f876d0072)) (q (ReplayFast.packedGroup 6 0x5c43e875b09021a2200bc133070a01741cc808106da0b24067801701fe028a027c003020a02c402c813300fe012c0188aa68087003c021804f022e21c437281c5070a0efc41c404f808602f4027805b00a61b4432189ab00af076404b80fa80a711644ac809a809f007411b802102d20aa43c08a2f008f09dc3d882488087010400e8021007621f44ac80430bd2026c3724043822e256443e8693105e064425f85cb00f2024c02e80008077000c11b811700b60164082815300fe058402983b9009606ea019c43f097e01e2016c04f0931009629a853d00ca24f2011c12104021602001c0250005002e07182608007011c00180230216098407c800b00c201ac2428137039e0be411082f7077e0e14422821b048623340bf81188047008c001801d01f2002c030806b090a073c09882f7006600b2011c003007603e40058061021e02e40da8023038206e41c380f7008606ac0d3854101aa01bc40883310142027c0cf813e808f011c00540038016000c023c10b01a1000e001871d02121c62005c04700160474035801c808f002c02381210235011e00580570016003409c80470df9017603f812c80af011c2c7400b8016003e071801c8017003c0058693001a1bf402b809d0eed015e005800f021603e4030877700d6121403d8221011e076c0e7805f02fe0bda007c00f004b044c00e400b82de15b4005402180ae0072005c00b0006009408580f900c2043c05c8a23015a069c04082cd0592008417b847f017e088404f85408043043c07c8061004201740e740258016000c08580f900c2043c05c8a230046069c07b8387004a007c4d0833081830b3407b87d906620f3c07f817f07c9002e00180610216256400585e9135603ec08780b9012618f4097806b00b9002e005801c8007000c09c86e50cde1fcc37e4003801e04e4001877680bb043c030810d015a12dc04081e4804702b408380ec800708dc0058061090a02e409b8023023202b40dc81c1044e0e1c0d3804310220b2402e806f0182040429c891900060444517400f82721ddc09c86e5027604d4007413b890a01844b3875b090e075a084ca01021104e641784bf021900064718000826f052c00041358412000202fc05f0001034606880008027004c00041339186000208dc11b000104c64f9800081fb03f4000412b89a60002022c045000101ee03d8000824b094c000412386e20002090c17d00010476191800082331cac000411785de000208ac1bd0001044e44f8000821f120c000410d8ec20002030c0610001042e27d80008213179c000400980120a4a038c0710001041e13a800080eb01d4000410584de000207ac26b000103c6460800081df2a8c00040ed94aa0002075c5d90001039e4f1800081cb1fb400040e39002000205cc849000102c60f48000815f133400040ad88d2000204cc00905ad023626d8000810b118c000408185c6000203fc2e7000101e6233800080ef11440004065889e000202cc4dd0001015e2528000809f0b7400040498f320002023c0010102068201dc001047a0982019c111013100b600083bf02d20d5440583250356194a012c0f7003e0e1c08640238002008c4604021800203e40308023029601ac3708188801708f4000400988b60006000803b001100060198109000221c400540098042002c019807f001209140128049008e15b42f18ae70df61f540164049804a00840048245001600cc2f1855d035a1d5c1ce83ff05ee162c27888690df5011e0198001001621c402340258012093c01040098012191c02486ce8013008403f802500110126019807f08450026000800b0066002443886e48013002c019800900020124247804e809300cc005896700020a8c0058033000200240b98049092a013e438812480930004005803310e21cca020c871026d0086000803300ee0084020807f0b2101060058033000200844388692804302a4000c0330042000416282c70dd2082c0844001804201fc019804f0092008402380410012002c0068033000222d2020c0210082002a027c56d03c60424375404980420194023c03302121bf2010c021007711640194021804201fc012c2050039008601d8009004a00cc010848f0249008601080250dca00cc33786d9146a07f40c080ae804b25640724021807601fc0108591004a00860198009004218dc1d8869280430084019807f00b6002c0b4804912ce011c3ad8219077e09dc46c404980fe016c3be404780661544004807f02d2016c02c84410a560df402b80b9143d0086010803b80fe016c1164021801200842cd802580fe016c0b4811700ae00940a6884d073214dc106402587960dcc12881d28043256401080e50d25008603f805b05521e04005803312ce03943ad807f02d2016c0058033077e013c1074019810a1cc2007c0470dc9002e00e807f00660024081801901c60f2400584a9009200ec18b82eb05b2008403c87d9001d0086220848f158206ea005c02101c60074005808d006612cc17b80ad090a0094142832f08062872056c033001211042478ad5004a11c438487f2811b006407a402181c601fc00e839101c600541ce807f0792006400e800b00120bdc0b180ad00421214058865d03a1008600a824501ae00cc004802115ca023410f8465005207ec2c48158815b002400a839d05ee) (q (ReplayFast.packedGroup 6 0x1c7401080010dca00541768adf101d000600180050e3a19bc3f9801113020004140875b06b60bb456f4013801a04c40718732801f001c0068261026200140a2873300460252004c007000a048c37e40058012005c009800d001e000c4db89ab003a04c401080010032124c21a801b05da00a400f8027007e001416082c7035d009e2fa85b70132003c53c401f80060bb4249898111ee11f4160885f10561af200dc00d07b2196c38480628033020c00640178012004c00e80170032008c006801d0722194427780508033003400a865b0e120f8436d4017800600341c8802f00b2036c1c283bf01de03143ec8397059203b409380e103650026009801d004200244d58003000e003408a86ed0c8e1ba400086f305da2b7c07d40018006003408a802f01b60e141df80ef018a1f640008118801300340038003022a1bb4249800d000e000c0108107024a24241e881150dda1ba4548855709220022009c00d0026005c5488abf0a5e009c0158af50cb5005e018801c8027001c001800d022a1bb454886f312ce0ffc57286ce801f035c006c019001e0034016867f0c6e029c4d489b700260fcc06e4013814e15d40398578801b001c001801b0032004c00b800d0cfe18dc1308135005e1a0c079868905da2b7c491401b800e006c005801e803700b400c863700a500660038003005a006400d801704c204d43418089092600cc344402d801a004a00dc01b001f003c00f401b912600660018017028a007c00d802d005e03cc00c867f0d061a2400182ed0f1e1fbc257834315e2140200cc0070006006c0168019002e00bc079823504c2008e00184930069007e01186928037001c1308059002e008408280f501e2010401b4013800e19f405480070006005c33e86fb003e04d4376802f01e61bcc00986cf000e005c06c86fb0042006c04680af05b603dc1c380750a8202141cc401b800e000c09a86ed005e03cc37982ed092600e416882ff06c2148c11287f10036032a01cc0e70731007e003801f00721bf4003803b0cf900de03f80c101d9007e00380030df6040c010801f00b2005c07a8079005e1bb421f80390dfa224c079851b0f4e1bca00fc0070df6016400b8021020a03d4083804100f201fc07685350a76000406080ff003e0f9200bc01d000e163c00b80e30045005e003858f007a005c0068007000604d400c849300861ba445a89b702ea08d417680368087001c0018021026a0064249802f00b20414022810300820b4403f8079059210fc1158235159226cc481403d800e163c018800d0077001c37486470bd100c6001802100b201c4082810301ea0204099851b06ee019c0184017800e163c00b8023001a00e600381228047001c00686fc802f000c003858f002e04d400c8493004608d41768035001a22d44db86e9006f02a408f4035800600ce08287a30161008e0ba8017800e163c00b80488033001c00686ec802f001c00689590dd21bba009c00309260bb42bd80b5010d001e0098007003205dc010801d006a22c2003c019002602440038017015200f2003c0030026005c01e8023022e1ccc24980190dca1c74337802f0eee010c05280f303221d6c05d80070c5a02da00bc01d0032004c00b815f0255005e001801d046e004c00c802101fa005c08b802f007200cc07989590006124c05481910cfe1a2405382ed0b4604cc2da8a8f167629e2019c021003a01540198035846e00ea019c0030322256400e816f092600842b68117006a00dc36d867b13060bb405280bb0b46047c2ef85770066080a01bc003022e008411b80fd032205bc02a8493006e0bb456f8b050c5202ec05b85ca806f00d40998a59003e03dc01b4035806a000a01cc0130032045c34186d5015600e201dc0d506ea097429040398006045c02a823701fa061438080df026628fc00f80378362075421c851101c900d601780f28053000c0138029084a194200cc013003200740368035004208dc1278809008e1b9201ac01d004208dc4048277105e12fc026851a803300e401a801d0006004c0368117004208dc01b803b007a006437280b509260bb44e2857a807701b42a88959105e12fc28d84f10b16101441784c9136e22d443e819102a2140201cc01d04620164009811700420414038851b06ea000c03f81330096030c0184035802e004c00e806d00721c243ad8021046e00d201bc12b006e0c2201cc01302e900de0018239015e073201ac5510aea20bc4db8343097e146c278858b0b1a0f4c0948408802f000c009801d00b208c400b81770042146c01b82bc802f000c00b801d0072124c082807105a20d841838035016100e608b80aa802f00740098016806f04cc074401780e20dd401080d300721f6c01d4013801e004c00b801d022e008411b8037094e055440840378006045c0108237057a129c09380e88027005c01b804f003a07241f888910af2153c25f822300260fe44fe404f806e007400b815f004208dc15e8a25019900de08b804f0192256402b86e500061a4c38e8117092602940c885a7018e00dc0348a1480af2564029c9ab02de015a027c04f0fa6012602c8117004201c4024812506ed013e00b80b28087008401d4017801e005a020c07700f1005e021824f0082000c0218117049e00740108237144a013c0648ae700fa014c00b865a80a7) (ReplayFast.packedGroup 2 0x704c20084006800101160f24099811901da1f3a000c00704c2038c000800300120014337871d014e203a001c0070016000c006800704c20e44017800501d61ccc0108045020a01e4040802500461d6c1df838a8003001c13080e3000e0034001800504c2004c004800f0cde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468493 : (runProg 6 (evenMask 217) (s2468493,get4 s2468493 0) p2468493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h28 h29 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2468493 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u71 Z1163 71),Z2389,Z3666⟩,⟨(R u71 Z362 71),Z1558,Z2641,Z3947⟩,⟨Z638,(R (R Z1840 u44 44) u164 164),Z2837,Z4079⟩,⟨(R u18 (R u1 Z814 1) 18),(R u57 Z2080 57),(R (R (R Z3207 u110 110) u122 122) u128 128),(R u18 (R u1 Z814 1) 18)⟩⟩,⟨⟨(R (R Z87 u74 74) u82 82),Z1212,Z2435,Z3773⟩,⟨(R u65 Z430 65),Z1597,(R u84 Z2683 84),Z3968⟩,⟨(R u7 Z716 7),(R u37 Z1885 37),(R Z2910 u128 128),Z4101⟩,⟨(R Z940 u20 20),Z2188,Z3317,(R Z940 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z1277 121),(R u57 Z2490 57),Z3902⟩,⟨Z520,(R u37 (R u1 Z1666 1) 37),Z2758,Z4009⟩,⟨Z758,(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122),Z4121⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z2254,Z3384,(R (R u84 (R Z1022 u82 82) 84) u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),(R (R Z2562 u58 58) u178 178),Z3926⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1754,Z2794,Z4045⟩,⟨Z790,Z2011,(R u57 (R u29 Z3124 29) 57),Z4148⟩,⟨(R Z1123 u82 82),(R u101 Z2320 101),Z3501,(R Z1123 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u71 Z1171 71),Z2404,Z3696⟩,⟨(R u71 Z367 71),Z1563,Z2645,Z3952⟩,⟨(R u10 Z653 10),Z1846,Z2847,Z4087⟩,⟨(R u65 Z849 65),(R u121 (R u106 Z2100 106) 121),Z3231,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1219 84),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u26 (R u10 Z452 10) 26),Z1606,(R u84 Z2692 84),Z3974⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),(R u57 Z2926 57),Z4106⟩,⟨(R u84 Z948 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3910⟩,⟨Z526,(R u101 (R u65 Z1692 65) 101),Z2773,(R Z4013 u56 56)⟩,⟨Z770,(R u101 Z1937 101),(R u121 Z3039 121),(R Z4125 u56 56)⟩,⟨(R Z1046 u5 5),(R u106 Z2262 106),Z3390,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z327 71),Z1540,(R (R Z2591 u82 82) u122 122),Z3930⟩,⟨(R (R Z593 u74 74) u92 92),Z1761,Z2798,Z4065⟩,⟨Z796,(R Z2035 u56 56),(R u121 Z3142 121),Z4153⟩,⟨(R Z1128 u82 82),Z2333,Z3545,(R Z1128 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1177,Z2411,Z3703⟩,⟨Z386,(R u29 Z1568 29),Z2650,(R Z3956 u56 56)⟩,⟨(R (R Z700 u74 74) u110 110),Z1867,Z2888,Z4091⟩,⟨(R u26 (R u18 Z869 18) 26),(R u106 Z2145 106),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u26 (R u18 Z869 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1223,Z2470,Z3854⟩,⟨Z499,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2710 37),Z3979⟩,⟨(R u71 Z740 71),(R u101 Z1898 101),(R u121 Z2937 121),(R Z4110 u56 56)⟩,⟨Z969,Z2218,Z3328,Z969⟩⟩,⟨⟨Z285,Z1381,(R u121 Z2523 121),Z3915⟩,⟨Z538,Z1712,Z2783,Z4036⟩,⟨Z775,(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57),Z4131⟩,⟨Z1076,Z2276,Z3425,Z1076⟩⟩,⟨⟨Z334,(R (R Z1547 u90 90) u93 93),Z2607,Z3936⟩,⟨(R Z597 u92 92),Z1788,Z2806,Z4069⟩,⟨Z800,Z2055,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4158 u56 56)⟩,⟨(R u7 Z1137 7),Z2345,Z3613,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1204 u20 20) u56 56),Z2420,Z3749⟩,⟨(R u10 (R u1 Z396 1) 10),Z1585,Z2676,Z3963⟩,⟨(R u7 Z707 7),(R u37 Z1874 37),(R Z2906 u128 128),(R Z4095 u56 56)⟩,⟨Z917,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R Z3260 u128 128),Z917⟩⟩,⟨⟨(R (R Z162 u2 2) u20 20),(R u84 Z1227 84),(R (R Z2485 u110 110) u128 128),Z3896⟩,⟨Z512,(R (R Z1655 u92 92) u128 128),(R u101 Z2736 101),Z4004⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),(R u121 Z2941 121),Z4117⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z2222,Z3357,(R (R u84 (R Z1018 u82 82) 84) u92 92)⟩⟩,⟨⟨Z293,(R Z1390 u92 92),Z2537,Z3920⟩,⟨(R u10 Z547 10),(R u106 Z1749 106),Z2790,Z4040⟩,⟨Z780,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57),(R Z4143 u56 56)⟩,⟨(R u18 Z1083 18),(R u37 Z2291 37),Z3469,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z342 7),(R u29 Z1554 29),(R (R Z2618 u59 59) u179 179),Z3941⟩,⟨(R Z621 u5 5),Z1814,(R Z2830 u56 56),Z4074⟩,⟨Z804,Z2060,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z4164 u56 56)⟩,⟨(R u7 Z1146 7),Z2382,Z3645,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1165 71),Z2392,Z3668⟩,⟨(R u71 Z364 71),Z1559,Z2642,Z3948⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1842 u44 44) u164 164),Z2839,Z4080⟩,⟨(R u18 (R u1 Z817 1) 18),(R Z2086 u42 42),(R (R Z3209 u110 110) u122 122),(R u18 (R u1 Z817 1) 18)⟩⟩,⟨⟨Z88,(R u84 Z1213 84),Z2437,Z3813⟩,⟨(R Z436 u74 74),Z1598,Z2685,Z3969⟩,⟨(R u7 Z719 7),(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128),Z4102⟩,⟨(R u84 Z944 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1282 u90 90) u93 93),(R u57 Z2493 57),Z3905⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),Z2762,Z4010⟩,⟨Z761,(R u37 Z1913 37),(R u121 Z3036 121),Z4122⟩,⟨Z1023,Z2256,Z3385,Z1023⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2573,Z3927⟩,⟨Z577,(R u106 Z1755 106),Z2795,(R Z4046 u56 56)⟩,⟨Z791,Z2022,(R u121 Z3132 121),(R Z4149 u56 56)⟩,⟨(R Z1124 u82 82),(R u101 Z2322 101),Z3505,(R Z1124 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1172 71),Z2406,Z3697⟩,⟨(R u71 Z368 71),(R u29 Z1564 29),Z2646,Z3953⟩,⟨(R u10 Z659 10),Z1853,Z2855,Z4088⟩,⟨(R u65 Z851 65),(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z851 65)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1220 84),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z1614,Z2700,Z3975⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4107⟩,⟨(R u84 Z950 84),Z2201,Z3324,(R u84 Z950 84)⟩⟩,⟨⟨Z189,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2511,Z3911⟩,⟨Z529,(R u101 (R u65 Z1698 65) 101),(R Z2776 u56 56),Z4015⟩,⟨Z771,(R u101 Z1938 101),(R u121 Z3040 121),Z4128⟩,⟨Z1056,(R u106 Z2264 106),Z3412,Z1056⟩⟩,⟨⟨(R u71 Z328 71),Z1541,(R (R Z2592 u82 82) u122 122),(R Z3931 u56 56)⟩,⟨(R Z594 u74 74),Z1765,Z2799,Z4066⟩,⟨Z797,Z2051,(R u121 Z3143 121),(R Z4154 u56 56)⟩,⟨Z1129,Z2339,Z3547,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2412,Z3742⟩,⟨Z387,(R u29 Z1569 29),(R u60 Z2655 60),Z3958⟩,⟨(R (R Z701 u74 74) u110 110),Z1868,Z2897,Z4092⟩,⟨(R u26 (R u18 Z873 18) 26),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3257,(R u26 (R u18 Z873 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1224,(R (R Z2482 u110 110) u128 128),Z3866⟩,⟨Z500,Z1634,(R u37 Z2712 37),Z4000⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R u121 Z2938 121),Z4112⟩,⟨(R u84 Z1002 84),Z2219,Z3351,(R u84 Z1002 84)⟩⟩,⟨⟨Z287,Z1384,(R u121 Z2525 121),Z3916⟩,⟨Z541,Z1724,Z2784,Z4037⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),Z4140⟩,⟨(R u18 Z1077 18),(R u37 Z2278 37),Z3443,(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1548 u90 90) u93 93),Z2613,Z3937⟩,⟨(R (R Z598 u74 74) u92 92),Z1791,Z2817,Z4071⟩,⟨Z801,Z2056,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4160⟩,⟨(R u7 Z1139 7),Z2349,Z3632,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1205 u20 20) u56 56),Z2424,Z3753⟩,⟨(R u1 Z398 1),Z1586,(R u84 Z2677 84),Z3965⟩,⟨(R u7 Z710 7),(R u37 Z1875 37),(R Z2907 u128 128),(R Z4096 u56 56)⟩,⟨Z932,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R Z3261 u128 128),Z932⟩⟩,⟨⟨(R u84 Z179 84),Z1228,(R Z2486 u128 128),Z3897⟩,⟨Z514,(R Z1656 u128 128),(R u101 Z2745 101),Z4005⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),(R u121 Z2942 121),Z4118⟩,⟨(R u84 (R Z1019 u82 82) 84),(R u106 Z2250 106),Z3359,(R u84 (R Z1019 u82 82) 84)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1391 u92 92),Z2541,Z3923⟩,⟨(R u10 Z548 10),Z1750,Z2791,Z4042⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57),Z4145⟩,⟨(R u18 Z1089 18),(R u101 Z2313 101),Z3488,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z344 7),(R u29 Z1555 29),(R (R Z2619 u59 59) u179 179),Z3943⟩,⟨Z626,Z1817,Z2833,(R Z4075 u56 56)⟩,⟨Z805,Z2061,Z3193,Z4167⟩,⟨(R u7 Z1148 7),Z2383,Z3651,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1167 71),Z2394,Z3670⟩,⟨(R u71 Z365 71),Z1560,Z2643,Z3949⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1843 u44 44) u164 164),Z2841,Z4082⟩,⟨(R u18 (R u1 Z821 1) 18),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u18 (R u1 Z821 1) 18)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1215 84),Z2444,Z3816⟩,⟨(R u26 (R u10 Z443 10) 26),(R Z1600 u93 93),(R u84 Z2686 84),Z3972⟩,⟨(R u7 Z720 7),(R u101 Z1889 101),(R u57 Z2923 57),Z4103⟩,⟨(R u84 Z945 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321,(R u84 Z945 84)⟩⟩,⟨⟨Z185,Z1341,(R u57 Z2497 57),Z3906⟩,⟨Z523,(R u37 (R u1 Z1677 1) 37),Z2770,Z4011⟩,⟨Z764,(R u101 Z1932 101),(R u121 Z3037 121),Z4123⟩,⟨(R u29 Z1028 29),Z2258,Z3386,(R u29 Z1028 29)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),(R Z2588 u122 122),Z3928⟩,⟨Z581,(R u106 Z1756 106),Z2796,Z4048⟩,⟨Z794,Z2026,(R u121 Z3136 121),Z4151⟩,⟨(R Z1125 u82 82),(R Z2325 u110 110),Z3506,(R Z1125 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1174 71),Z2408,Z3699⟩,⟨(R u71 Z369 71),(R u29 Z1565 29),Z2647,Z3954⟩,⟨(R u10 Z665 10),Z1864,Z2858,Z4089⟩,⟨(R u65 Z856 65),(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z856 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1221 84),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨Z493,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2703 37),(R Z3976 u56 56)⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),(R u121 Z2935 121),Z4108⟩,⟨(R u84 Z952 84),Z2203,Z3325,(R u84 Z952 84)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3913⟩,⟨Z531,(R u101 (R u65 Z1703 65) 101),Z2780,Z4016⟩,⟨Z772,(R u101 Z1941 101),(R u121 Z3041 121),Z4129⟩,⟨(R (R Z1073 u69 69) u93 93),Z2267,Z3415,(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨(R u71 Z330 71),Z1542,(R (R Z2593 u82 82) u122 122),(R Z3932 u56 56)⟩,⟨(R (R Z595 u74 74) u92 92),Z1773,Z2803,Z4067⟩,⟨Z798,Z2053,Z3158,Z4156⟩,⟨(R u7 Z1132 7),Z2343,Z3550,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,Z2414,Z3745⟩,⟨(R u10 (R u1 Z389 1) 10),Z1571,(R u60 Z2661 60),Z3959⟩,⟨(R (R Z703 u74 74) u110 110),Z1869,Z2901,Z4093⟩,⟨(R u26 (R u18 Z882 18) 26),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R Z3258 u128 128),(R u26 (R u18 Z882 18) 26)⟩⟩,⟨⟨Z141,(R u84 Z1225 84),(R Z2483 u110 110),Z3868⟩,⟨Z503,(R Z1653 u92 92),(R u37 Z2716 37),Z4002⟩,⟨(R u71 Z745 71),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z4113⟩,⟨(R u84 Z1015 84),Z2220,Z3352,(R u84 Z1015 84)⟩⟩,⟨⟨Z289,(R Z1388 u92 92),(R u121 Z2529 121),Z3918⟩,⟨Z545,(R (R Z1734 u2 2) u42 42),Z2786,Z4038⟩,⟨Z777,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z4141⟩,⟨Z1080,(R u37 Z2281 37),Z3445,Z1080⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1551 u90 90) u93 93),(R (R Z2615 u59 59) u179 179),Z3938⟩,⟨Z599,Z1799,Z2824,Z4072⟩,⟨Z802,Z2057,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4161⟩,⟨(R u7 Z1143 7),(R Z2351 u42 42),Z3635,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1209 84),Z2432,Z3754⟩,⟨(R u65 Z424 65),Z1588,Z2679,Z3966⟩,⟨(R u7 Z713 7),(R u37 Z1876 37),Z2908,Z4099⟩,⟨Z935,Z2170,(R Z3262 u128 128),Z935⟩⟩,⟨⟨(R u84 Z181 84),Z1232,(R (R Z2487 u110 110) u128 128),Z3898⟩,⟨Z515,(R (R Z1657 u92 92) u128 128),Z2748,Z4006⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R u121 Z2943 121),Z4119⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R u106 Z2251 106),Z3375,(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1392 u92 92),(R u18 Z2548 18),Z3924⟩,⟨Z551,(R u106 Z1752 106),Z2792,Z4043⟩,⟨Z787,(R u101 (R u71 Z1999 71) 101),(R u57 (R u29 Z3118 29) 57),Z4146⟩,⟨Z1111,(R u101 Z2316 101),Z3491,Z1111⟩⟩,⟨⟨(R Z360 u136 136),(R u29 Z1556 29),(R (R Z2620 u59 59) u179 179),Z3945⟩,⟨Z629,Z1818,Z2834,Z4077⟩,⟨Z808,Z2064,(R (R (R Z3205 u110 110) u122 122) u128 128),Z808⟩,⟨(R u7 Z1149 7),Z2385,Z3663,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u71 Z1169 71),Z2401,Z3689⟩,⟨(R u71 Z366 71),Z1562,Z2644,Z3950⟩,⟨Z652,(R (R Z1844 u44 44) u164 164),Z2843,Z4083⟩,⟨(R u1 Z823 1),(R u121 (R u106 Z2096 106) 121),Z3211,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1217,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u26 (R u10 Z446 10) 26),(R Z1603 u93 93),(R u84 Z2689 84),Z3973⟩,⟨(R u7 Z722 7),(R u101 Z1890 101),(R u57 Z2924 57),Z4104⟩,⟨(R u84 Z947 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1358,(R u57 Z2499 57),Z3909⟩,⟨Z525,(R u37 (R u1 Z1678 1) 37),Z2771,Z4012⟩,⟨Z768,(R u101 Z1934 101),(R u121 Z3038 121),(R Z4124 u56 56)⟩,⟨(R u29 Z1032 29),(R u106 Z2260 106),Z3388,(R u29 Z1032 29)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),(R (R Z2589 u82 82) u122 122),Z3929⟩,⟨Z590,(R u106 Z1758 106),Z2797,Z4049⟩,⟨Z795,Z2029,(R u121 Z3137 121),Z4152⟩,⟨(R Z1127 u82 82),Z2332,Z3524,(R Z1127 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1175 71),Z2409,Z3701⟩,⟨(R u71 Z370 71),(R u29 Z1566 29),(R u60 Z2649 60),Z3955⟩,⟨Z681,Z1865,Z2886,Z4090⟩,⟨(R Z859 u82 82),(R u121 Z2109 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z859 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1222,Z2468,Z3825⟩,⟨Z496,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2706 37),Z3978⟩,⟨(R u71 Z739 71),(R u101 Z1896 101),(R u121 Z2936 121),Z4109⟩,⟨Z958,Z2217,Z3327,Z958⟩⟩,⟨⟨Z284,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2519 121),Z3914⟩,⟨Z535,(R u101 (R u65 Z1704 65) 101),Z2781,Z4035⟩,⟨Z774,Z1958,Z3105,Z4130⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z2274 u124 124),Z3424,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1546,Z2594,Z3935⟩,⟨(R (R Z596 u74 74) u92 92),Z1787,Z2804,Z4068⟩,⟨Z799,Z2054,Z3166,Z4157⟩,⟨(R u7 Z1135 7),Z2344,Z3551,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,Z2418,Z3746⟩,⟨(R u10 (R u1 Z392 1) 10),Z1584,Z2674,Z3961⟩,⟨(R (R Z704 u74 74) u110 110),Z1870,Z2904,Z4094⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R Z3259 u128 128),(R (R u18 (R Z887 u2 2) 18) u20 20)⟩⟩,⟨⟨Z159,(R u84 Z1226 84),(R (R Z2484 u110 110) u128 128),Z3895⟩,⟨Z509,(R (R Z1654 u92 92) u128 128),(R u101 Z2729 101),Z4003⟩,⟨(R u71 Z746 71),Z1905,(R u121 Z2940 121),Z4116⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z2221,Z3353,(R (R u84 (R Z1017 u82 82) 84) u92 92)⟩⟩,⟨⟨Z290,(R Z1389 u92 92),(R u121 Z2532 121),Z3919⟩,⟨Z546,(R (R Z1737 u2 2) u42 42),Z2788,Z4039⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),(R u57 (R u29 Z3112 29) 57),Z4142⟩,⟨(R u18 Z1082 18),(R u37 Z2285 37),Z3449,(R u18 Z1082 18)⟩⟩,⟨⟨(R u7 Z341 7),Z1553,(R (R Z2616 u59 59) u179 179),Z3939⟩,⟨(R u29 Z618 29),Z1813,(R Z2829 u56 56),Z4073⟩,⟨Z803,Z2059,(R (R (R Z3183 u30 30) u58 58) u190 190),(R Z4163 u56 56)⟩,⟨(R u7 Z1145 7),(R Z2354 u42 42),Z3641,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1210,Z2434,Z3756⟩,⟨(R u65 Z427 65),Z1589,(R u84 Z2680 84),Z3967⟩,⟨(R u7 Z714 7),(R u37 Z1883 37),(R Z2909 u128 128),Z4100⟩,⟨(R Z938 u20 20),Z2183,Z3263,(R Z938 u20 20)⟩⟩,⟨⟨Z182,(R u121 Z1276 121),Z2488,Z3901⟩,⟨Z519,(R (R Z1658 u92 92) u128 128),Z2753,Z4007⟩,⟨Z754,(R u37 Z1910 37),(R u121 Z2944 121),Z4120⟩,⟨(R (R u84 Z1021 84) u92 92),(R u106 Z2253 106),Z3382,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 Z304 7),Z1393,(R u18 Z2554 18),Z3925⟩,⟨(R u10 Z557 10),(R u106 Z1753 106),Z2793,Z4044⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),(R u57 (R u29 Z3123 29) 57),Z4147⟩,⟨Z1122,(R u101 Z2317 101),Z3500,Z1122⟩⟩,⟨⟨(R u71 Z361 71),(R u29 Z1557 29),Z2639,Z3946⟩,⟨Z632,(R (R Z1839 u44 44) u164 164),Z2836,Z4078⟩,⟨Z811,(R u57 Z2076 57),(R (R Z3206 u122 122) u128 128),Z811⟩,⟨(R u71 Z1158 71),Z2388,Z3665,(R u71 Z1158 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468493 ok2468493)
