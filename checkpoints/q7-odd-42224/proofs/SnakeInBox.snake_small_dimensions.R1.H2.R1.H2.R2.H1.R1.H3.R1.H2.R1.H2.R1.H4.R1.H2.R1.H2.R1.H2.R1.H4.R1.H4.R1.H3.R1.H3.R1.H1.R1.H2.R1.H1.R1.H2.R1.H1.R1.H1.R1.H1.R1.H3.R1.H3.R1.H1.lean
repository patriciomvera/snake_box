import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1756603 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 7010591510958326464662) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 47832447000599) (lf 869299194036617376) (lf 140203773452463) (lf 47832447000599)) (node (lf 2617548835) (lf 15101206729) (lf 140754468831452) (lf 2617548835)) (node (lf 3288719399) (lf 1826911) (lf 3260711) (lf 3288719399))) (node (node (lf 1188972293469110281) (lf 864792845495992488) (lf 7047028777) (lf 109962437656616)) (node (lf 13745371906056) (lf 179226167279687) (lf 1007699) (lf 13745371906056)) (node (lf 1384613) (lf 6241689621) (lf 141304359002337) (lf 1384613)) (node (lf 35737416622121) (lf 1144037465621479582) (lf 3277119) (lf 35737416622121))) (node (node (lf 385055) (lf 69823350956079) (lf 7449960547) (lf 109963377180726)) (node (lf 1302559) (lf 468418346611163144) (lf 974935) (lf 1302559)) (node (lf 100617059377319) (lf 9076798002144061472918) (lf 3260675) (lf 100617059377319)) (node (lf 12953460881) (lf 6778806307) (lf 3178833) (lf 12953460881))) (node (node (lf 7674638256168252833928) (lf 12819292319) (lf 1941709) (lf 125357748158536)) (node (lf 53330676293663) (lf 6241755205) (lf 8389615723) (lf 53330676293663)) (node (lf 8560118009301034123428) (lf 14698569883) (lf 3277077) (lf 8560118009301034123428)) (node (lf 29140413874196) (lf 486444291670442020) (lf 3211631) (lf 29140413874196)))) (node (node (node (lf 1220749) (lf 9076653869361651826838) (lf 9076870068535266164902) (lf 1490998)) (node (lf 10256777031044749778962) (lf 9445602264933327044768) (lf 17248919785) (lf 10256777031044749778962)) (node (lf 3422871587) (lf 1008921229187940496) (lf 69826438225983) (lf 3422871587)) (node (lf 7449468967) (lf 69825498701855) (lf 3211569) (lf 7449468967))) (node (node (lf 11342651529) (lf 864792845361676440) (lf 15638257865) (lf 126455112319016)) (node (lf 101715631349909) (lf 14362935495) (lf 679987) (lf 101715631349909)) (node (lf 1482917) (lf 6174572564) (lf 141304358772929) (lf 1482917)) (node (lf 11879702697) (lf 53332622835744) (lf 3227973) (lf 11879702697))) (node (node (lf 1433759) (lf 11732696719620923834398) (lf 1941613) (lf 126456051843126)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 8523800631) (lf 4228112407)) (node (lf 1384489) (lf 119311441666201) (lf 3350935) (lf 1384489)) (node (lf 3691405347) (lf 13060772241828668530722) (lf 3277149) (lf 3691405347))) (node (node (lf 1220629) (lf 140200551833775) (lf 69826438324327) (lf 125358687682646)) (node (lf 53330676293649) (lf 15906513101) (lf 2072701) (lf 53330676293649)) (node (lf 8560118009301034107016) (lf 8389369947) (lf 3277079) (lf 8560118009301034107016)) (node (lf 828761849185206420) (lf 1044961022799544484) (lf 3342703) (lf 828761849185206420)))) (node (node (node (lf 1613973) (lf 101717107974297) (lf 57731273498697) (lf 1835104)) (node (lf 118209782210711) (lf 6778626117) (lf 1153052362329948336) (lf 118209782210711)) (node (lf 29139809902627) (lf 679955) (lf 572024230268092478) (lf 29139809902627)) (node (lf 12819243183) (lf 12913288357932669026334) (lf 3195187) (lf 12819243183))) (node (node (lf 110511187435657) (lf 11946770586) (lf 15638241449) (lf 109963242962996)) (node (lf 6789122479188201341064) (lf 44535120453701) (lf 2023603) (lf 6789122479188201341064)) (node (lf 30239321546787) (lf 531476438915366982) (lf 17248821441) (lf 30239321546787)) (node (lf 12953460911) (lf 8302034753247350751392) (lf 3260743) (lf 12953460911))) (node (node (lf 3288473609) (lf 12953575583) (lf 1639378441399517260) (lf 117660629778496)) (node (lf 10805829783) (lf 745549) (lf 17114783975) (lf 10805829783)) (node (lf 26940786647049) (lf 119311374549144) (lf 3162383) (lf 26940786647049)) (node (lf 1482931) (lf 128658297356515) (lf 3318163) (lf 1482931))) (node (node (lf 3556974613) (lf 35738356260897) (lf 1648378493627318318) (lf 126458870415456)) (node (lf 106113677910169) (lf 8707854109071898083468) (lf 68727664902236) (lf 106113677910169)) (node (lf 1433771) (lf 8389369933) (lf 3277089) (lf 1433771)) (node (lf 34638307680279) (lf 61029808365639) (lf 1245208) (lf 34638307680279)))) (node (node (node (lf 22541666230281) (lf 106115288703145) (lf 57731273269289) (lf 2080894)) (node (lf 13745439023113) (lf 15369609413) (lf 974947) (lf 13745439023113)) (node (lf 1315079681179164706) (lf 14631485651) (lf 1153061708849987774) (lf 1315079681179164706)) (node (lf 12819226791) (lf 123710025162911) (lf 3277117) (lf 12819226791))) (node (node (lf 13758505101) (lf 1564735) (lf 1925227) (lf 126455917625396)) (node (lf 7969822190145161560200) (lf 44535120437257) (lf 135255098540210) (lf 7969822190145161560200)) (node (lf 30239724199971) (lf 9076798002144061571270) (lf 3195139) (lf 30239724199971)) (node (lf 1581233) (lf 9445746396616225063072) (lf 3244363) (lf 1581233))) (node (node (lf 5436219409) (lf 140200686117047) (lf 16980484325) (lf 138551351017536)) (node (lf 14966841503) (lf 15705260236) (lf 16577781943) (lf 14966841503)) (node (lf 468396903785332744) (lf 14967087323) (lf 3293455) (lf 468396903785332744)) (node (lf 29140480991253) (lf 59930162274341) (lf 3195245) (lf 29140480991253))) (node (node (lf 30238247673875) (lf 35738289143840) (lf 17114718439) (lf 139653278580836)) (node (lf 123705863905425) (lf 53331750363153) (lf 140754468831452) (lf 123705863905425)) (node (lf 129754184630436) (lf 123160135155916) (lf 3227941) (lf 129754184630436)) (node (lf 531458844581576726) (lf 4353900032388126785574) (lf 105563317338136) (lf 531458844581576726))))) (node (node (node (node (lf 1155209) (lf 9076653869361651925158) (lf 9076870068535266394278) (lf 139648178307096)) (node (lf 47832446984211) (lf 1153027620231119024) (lf 1144045712696983726) (lf 47832446984211)) (node (lf 2885984291) (lf 123709085524113) (lf 2089087) (lf 2885984291)) (node (lf 4228259887) (lf 69825498701915) (lf 3309863) (lf 4228259887))) (node (node (lf 1188989885655154697) (lf 864792845495992472) (lf 15638257893) (lf 117659019165736)) (node (lf 17593863946248) (lf 179227241021511) (lf 1007667) (lf 17593863946248)) (node (lf 15369314469) (lf 6174687300) (lf 141304359002305) (lf 15369314469)) (node (lf 35737416572945) (lf 1843297) (lf 3350935) (lf 35737416572945))) (node (node (lf 148437157003280) (lf 69823350956063) (lf 16040960235) (lf 117659958689846)) (node (lf 2214846487) (lf 468418346611146760) (lf 974903) (lf 2214846487)) (node (lf 127005338443943) (lf 9076798001593970114710) (lf 3285391) (lf 127005338443943)) (node (lf 3691421747) (lf 7181492323) (lf 3211601) (lf 3691421747))) (node (node (lf 1543675923) (lf 17114325175) (lf 16980484325) (lf 126457259802696)) (node (lf 35736342700049) (lf 7315497029) (lf 8389615707) (lf 35736342700049)) (node (lf 8560081976655523119240) (lf 999920078253867162) (lf 3162391) (lf 8560081976655523119240)) (node (lf 32988905898004) (lf 486445941139210276) (lf 3244399) (lf 32988905898004)))) (node (node (node (lf 1351821) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 1572928)) (node (lf 10256777044239291965458) (lf 1153027619828400288) (lf 1153052362330144976) (lf 10256777044239291965458)) (node (lf 6644097059) (lf 1728595) (lf 572024230805094494) (lf 6644097059)) (node (lf 7449600047) (lf 69825364451415) (lf 3260721) (lf 7449600047))) (node (node (lf 13490135177) (lf 12752142506) (lf 15638257833) (lf 138549740404776)) (node (lf 101715094446217) (lf 15436677319) (lf 549504032302579762) (lf 101715094446217)) (node (lf 15369412773) (lf 1761367) (lf 17249050849) (lf 15369412773)) (node (lf 12953460911) (lf 53332488618016) (lf 3342661) (lf 12953460911))) (node (node (lf 11678236816) (lf 11732696719070564040734) (lf 68726792478821) (lf 138550679928886)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 7986798679) (lf 6375596055)) (node (lf 26940786663461) (lf 123709622395033) (lf 3178761) (lf 26940786663461)) (node (lf 3691405331) (lf 15504023779) (lf 3211615) (lf 3691405331))) (node (node (lf 29138736029715) (lf 140200551833759) (lf 69826438324271) (lf 126458199326806)) (node (lf 10625612834976808763408) (lf 14832738501) (lf 68727732019293) (lf 10625612834976808763408)) (node (lf 1400875) (lf 6510321741) (lf 3326231) (lf 1400875)) (node (lf 99517749035156) (lf 1062975421309026468) (lf 3252619) (lf 99517749035156)))) (node (node (node (lf 1613989) (lf 106115288719529) (lf 57731273498665) (lf 1867876)) (node (lf 117658348617879) (lf 1459221259950293061) (lf 1153052362061512880) (lf 117658348617879)) (node (lf 55528088969251) (lf 6107619411) (lf 572022031244836926) (lf 55528088969251)) (node (lf 16040468655) (lf 12913288357382577635358) (lf 3178813) (lf 16040468655))) (node (node (lf 110512261177481) (lf 68723839311925) (lf 128108474212521) (lf 117659824472116)) (node (lf 7969714099905612644488) (lf 40136939708425) (lf 1859795) (lf 7969714099905612644488)) (node (lf 56627600613411) (lf 531476438915366934) (lf 1157564759124213952) (lf 56627600613411)) (node (lf 12953460905) (lf 9445746397716005191840) (lf 3342663) (lf 12953460905))) (node (node (lf 5435957257) (lf 17114341567) (lf 16980484331) (lf 123158187999296)) (node (lf 12819112095) (lf 876621) (lf 17114783959) (lf 12819112095)) (node (lf 57727649128457) (lf 123159866572952) (lf 3211535) (lf 57727649128457)) (node (lf 1499315) (lf 1876069) (lf 3342687) (lf 1499315))) (node (node (lf 1243022086067363858) (lf 35738356162593) (lf 1648386740300103726) (lf 138553498501216)) (node (lf 123705863954585) (lf 1712209) (lf 68727664902204) (lf 123705863954585)) (node (lf 1925291) (lf 12839492374438441861196) (lf 3293473) (lf 1925291)) (node (lf 34638307581975) (lf 61029808136231) (lf 92369177608216) (lf 34638307581975)))) (node (node (node (lf 40133852274697) (lf 106115288703129) (lf 7047258185) (lf 98967321215016)) (node (lf 18143619768329) (lf 125358017413317) (lf 974931) (lf 18143619768329)) (node (lf 1315106069458231330) (lf 6241804357) (lf 1153061708313116862) (lf 1315106069458231330)) (node (lf 16040583343) (lf 140202833862815) (lf 3309885) (lf 16040583343))) (node (node (lf 1679501) (lf 35738356211759) (lf 7449976939) (lf 138550545711156)) (node (lf 1269787) (lf 57729796874249) (lf 2023543) (lf 1269787)) (node (lf 10847144907794660253730) (lf 8191327264458147414166) (lf 3219847) (lf 10847144907794660253730)) (node (lf 1450129) (lf 1859683) (lf 3260747) (lf 1450129))) (node (node (lf 10805715085) (lf 140200686117039) (lf 1941733) (lf 139650862661696)) (node (lf 1318945) (lf 5436448837) (lf 16577650871) (lf 1318945)) (node (lf 468400752277372936) (lf 14832853147) (lf 3326223) (lf 468400752277372936)) (node (lf 33538661720085) (lf 486445941139456068) (lf 3244397) (lf 33538661720085))) (node (node (lf 47830433718291) (lf 35738289045536) (lf 16040911023) (lf 138553901154406)) (node (lf 123708011454617) (lf 1513254010118275088) (lf 17181941996) (lf 123708011454617)) (node (lf 129754184630412) (lf 138553499295962) (lf 3309861) (lf 129754184630412)) (node (lf 531454995955236886) (lf 4353927054535982366758) (lf 117657945423896) (lf 531454995955236886))))) (node (node (node (node (lf 1220745) (lf 9076653869361651925142) (lf 8781695141208057757862) (lf 1376296)) (node (lf 47832447049751) (lf 1153027620231119008) (lf 17248936173) (lf 47832447049751)) (node (lf 3422855203) (lf 14027399313) (lf 69827243663423) (lf 3422855203)) (node (lf 7449485359) (lf 69825498701911) (lf 3309867) (lf 7449485359))) (node (node (lf 1188989886728896521) (lf 833265998702641304) (lf 128108608659657) (lf 123156577386536)) (node (lf 17593863929864) (lf 179227241136199) (lf 811091) (lf 17593863929864)) (node (lf 12148088997) (lf 6174687252) (lf 17249067233) (lf 12148088997)) (node (lf 1369121227842846736) (lf 53332622934096) (lf 3178821) (lf 1369121227842846736))) (node (node (lf 1302673) (lf 69823216672815) (lf 15772442795) (lf 123157516910646)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 8523800679) (lf 4228128799)) (node (lf 127005875314855) (lf 123709622509769) (lf 3293443) (lf 127005875314855)) (node (lf 3557187619) (lf 6913024035) (lf 3342673) (lf 3557187619))) (node (node (lf 3422740499) (lf 17114325167) (lf 16980484301) (lf 138551887888456)) (node (lf 53328528744465) (lf 7315628109) (lf 8523833451) (lf 53328528744465)) (node (lf 8560118005452542083208) (lf 1810525) (lf 3211543) (lf 8560118005452542083208)) (node (lf 101167217918116) (lf 1062977070778040516) (lf 3285391) (lf 101167217918116)))) (node (node (node (lf 1613965) (lf 106115288719541) (lf 1908841) (lf 1638472)) (node (lf 100615985504407) (lf 1613893) (lf 1153052362330144944) (lf 100615985504407)) (node (lf 3615787041520735256611) (lf 712787) (lf 572024230805094462) (lf 3615787041520735256611)) (node (lf 4058562945784431853606) (lf 69825364418591) (lf 3309873) (lf 4058562945784431853606))) (node (node (lf 13490266249) (lf 12752142490) (lf 128108608430249) (lf 100067638165556)) (node (lf 119309428007061) (lf 15436792007) (lf 2023651) (lf 119309428007061)) (node (lf 1876133) (lf 47834326425623) (lf 17249050817) (lf 1876133)) (node (lf 1450159) (lf 141302345490641) (lf 3211591) (lf 1450159))) (node (node (lf 1187857) (lf 12953575607) (lf 68726792429645) (lf 139650191573046)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 7986798647) (lf 6375858207)) (node (lf 22542605918217) (lf 123159866687688) (lf 3211529) (lf 22542605918217)) (node (lf 11289650596080848748562) (lf 15772459235) (lf 3244383) (lf 11289650596080848748562))) (node (node (lf 1677893651) (lf 1581121) (lf 69826438291503) (lf 138552827412566)) (node (lf 10625756950164884619280) (lf 15906611405) (lf 68727732019261) (lf 10625756950164884619280)) (node (lf 163834346455083) (lf 8389402717) (lf 3178785) (lf 163834346455083)) (node (lf 101167217803412) (lf 1062977070777794724) (lf 3187075) (lf 101167217803412)))) (node (node (node (lf 882795696851353736) (lf 106115288719513) (lf 7047274569) (lf 1884262)) (node (lf 1253401) (lf 13758963909) (lf 1153051262549885104) (lf 1253401)) (node (lf 55528894275619) (lf 5839151123) (lf 1153061708850118878) (lf 55528894275619)) (node (lf 11745452199) (lf 140202833862875) (lf 3195197) (lf 11745452199))) (node (node (lf 110512261243017) (lf 173727132655668) (lf 15638012073) (lf 123157382692916)) (node (lf 7969822190145161576596) (lf 44535120453641) (lf 1859763) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 531472590289027094) (lf 3162371) (lf 30239724216359)) (node (lf 11879653521) (lf 9445746397716005126304) (lf 3162443) (lf 11879653521))) (node (node (lf 3288604689) (lf 106115691372719) (lf 1941739) (lf 125357211287616)) (node (lf 10671579287) (lf 181426532859980) (lf 17114783927) (lf 10671579287)) (node (lf 216195324652584968) (lf 1794139) (lf 3244303) (lf 216195324652584968)) (node (lf 1482805) (lf 59930162520133) (lf 3195235) (lf 1482805))) (node (node (lf 12147957909) (lf 35738221944865) (lf 16040943847) (lf 126459138850916)) (node (lf 123708011454623) (lf 53331750395977) (lf 68727664771132) (lf 123708011454623)) (node (lf 15906201765) (lf 139103322218715) (lf 3178789) (lf 15906201765)) (node (lf 279253416822489110) (lf 4353927054535982596166) (lf 98966247473176) (lf 279253416822489110)))) (node (node (node (lf 40134926016521) (lf 101716973658265) (lf 7047258153) (lf 100066832859176)) (node (lf 18143619751945) (lf 1630279) (lf 974899) (lf 18143619751945)) (node (lf 1315106070263537698) (lf 6241804309) (lf 1148553160883421374) (lf 1315106070263537698)) (node (lf 8781505959783715651750) (lf 140202699612375) (lf 3326269) (lf 8781505959783715651750))) (node (node (lf 253969) (lf 35738356211743) (lf 7315742819) (lf 139650057355316)) (node (lf 14698143899) (lf 468418346611163204) (lf 1040503) (lf 14698143899)) (node (lf 10847144912193109426215) (lf 9076798002144061571222) (lf 3227907) (lf 10847144912193109426215)) (node (lf 106114751733905) (lf 6913040483) (lf 3293515) (lf 106114751733905))) (node (node (lf 11879587985) (lf 140200686117023) (lf 16980484301) (lf 117661166649416)) (node (lf 35736342749209) (lf 6241787981) (lf 1144050110474928310) (lf 35736342749209)) (node (lf 468400752277356552) (lf 14967070931) (lf 3195157) (lf 468400752277356552)) (node (lf 32988906012708) (lf 486445941139456036) (lf 3260781) (lf 32988906012708))) (node (node (lf 30238650343447) (lf 35738154827808) (lf 17114718383) (lf 139653412798566)) (node (lf 123708011454609) (lf 15101206733) (lf 17181941980) (lf 123708011454609)) (node (lf 129753781928076) (lf 138553297944780) (lf 3211559) (lf 129753781928076)) (node (lf 531458844581478422) (lf 4353927053985891008550) (lf 123155503644696) (lf 531458844581478422))))) (node (node (node (node (lf 1351817) (lf 9076626847213796245654) (lf 9076843046387410583718) (lf 1474612)) (node (lf 10256632915856673923090) (lf 1153027620231053472) (lf 17248936113) (lf 10256632915856673923090)) (node (lf 6644080675) (lf 15101206673) (lf 69827243532351) (lf 6644080675)) (node (lf 4228243495) (lf 53332690001951) (lf 3178801) (lf 4228243495))) (node (node (lf 11342585993) (lf 864792845495894168) (lf 128108608659625) (lf 125355600674856)) (node (lf 101715094462613) (lf 127008023060679) (lf 811059) (lf 101715094462613)) (node (lf 125906229469349) (lf 5503483924) (lf 17249067201) (lf 125906229469349)) (node (lf 1369129474381430800) (lf 53332622934048) (lf 3195205) (lf 1369129474381430800))) (node (node (lf 1433745) (lf 69823216672799) (lf 1071986469458690218) (lf 125356540198966)) (node (lf 6375612447) (lf 7969930299079227113608) (lf 8523800663) (lf 6375612447)) (node (lf 126455515512999) (lf 123709622509721) (lf 3326211) (lf 126455515512999)) (node (lf 3557187603) (lf 7181459491) (lf 3178845) (lf 3557187603))) (node (node (lf 3025491222364862709779) (lf 17114325151) (lf 1957999) (lf 123159664394326)) (node (lf 53330676293657) (lf 14027432133) (lf 8523833435) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 6510321755) (lf 3227927) (lf 8560118009301034123400)) (node (lf 101167217918100) (lf 1062977070778040484) (lf 3309935) (lf 101167217918100)))) (node (node (node (lf 1351829) (lf 101717107974313) (lf 7047274597) (lf 1753174)) (node (lf 118209782161559) (lf 6778593349) (lf 1071986469257216176) (lf 118209782161559)) (node (lf 1351717) (lf 745555) (lf 572024230804963390) (lf 1351717)) (node (lf 11879702695) (lf 12913153249393756520478) (lf 3326257) (lf 11879702695))) (node (node (lf 92919001391241) (lf 12752076954) (lf 15638241481) (lf 105565196386356)) (node (lf 119309428007049) (lf 1646665) (lf 2023635) (lf 119309428007049)) (node (lf 1368103) (lf 52232641372183) (lf 141304224555201) (lf 1368103)) (node (lf 106114751783081) (lf 123709890961569) (lf 3227975) (lf 106114751783081))) (node (node (lf 2214731785) (lf 12953575599) (lf 1639370194860933196) (lf 109964048269376)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 7986667575) (lf 10805829787)) (node (lf 26940786663433) (lf 123159866687640) (lf 3326217) (lf 26940786663433)) (node (lf 12282405043) (lf 15772475619) (lf 3277151) (lf 12282405043))) (node (node (lf 3556941843) (lf 35738356260913) (lf 1648386740300103782) (lf 125359358771296)) (node (lf 10625756967207516225552) (lf 14832738445) (lf 68726792364093) (lf 10625756967207516225552)) (node (lf 163834346430498) (lf 68725987057741) (lf 3211553) (lf 163834346430498)) (node (lf 1499191) (lf 1892455) (lf 3219847) (lf 1499191)))) (node (node (node (lf 1122313) (lf 101717107875993) (lf 7047274537) (lf 2064508)) (node (lf 18143619768341) (lf 15369576645) (lf 1007735) (lf 18143619768341)) (node (lf 55528894308389) (lf 14698602707) (lf 1153061708850118846) (lf 55528894308389)) (node (lf 16040452267) (lf 140202833862871) (lf 3244349) (lf 16040452267))) (node (node (lf 1187981) (lf 173731159187508) (lf 1049465172316979368) (lf 125356405981236)) (node (lf 7969822190145161576584) (lf 57729259986953) (lf 1728691) (lf 7969822190145161576584)) (node (lf 56628540153895) (lf 531476438915268630) (lf 3187075) (lf 56628540153895)) (node (lf 1450153) (lf 9445746397715736690848) (lf 3195211) (lf 1450153))) (node (node (lf 5436088337) (lf 106115691372703) (lf 16980484331) (lf 126456722931776)) (node (lf 14966579355) (lf 1794253) (lf 16577781975) (lf 14966579355)) (node (lf 468400752277372964) (lf 6376104027) (lf 3260687) (lf 468400752277372964)) (node (lf 33538661834773) (lf 55531981545509) (lf 3178861) (lf 33538661834773))) (node (node (lf 1237015) (lf 35738289143856) (lf 17114718443) (lf 138553766936676)) (node (lf 106113677861009) (lf 53331750395921) (lf 68726725247036) (lf 106113677861009)) (node (lf 96768433094796) (lf 139103322218701) (lf 3195173) (lf 96768433094796)) (node (lf 531458844581576742) (lf 4353927054535982596134) (lf 100065759117336) (lf 531458844581576742)))) (node (node (node (lf 40134926082057) (lf 106115288604825) (lf 57731139051561) (lf 105564391079976)) (node (lf 17593863946260) (lf 56630687899719) (lf 1007715) (lf 17593863946260)) (node (lf 12148088997) (lf 5570600981) (lf 17249067261) (lf 12148088997)) (node (lf 1450033) (lf 140202699579551) (lf 3211583) (lf 1450033))) (node (node (lf 385041) (lf 69823350956087) (lf 7315742763) (lf 105565330604086)) (node (lf 14631026843) (lf 468414498119122952) (lf 974951) (lf 14631026843)) (node (lf 10847144912193109418018) (lf 9076770979996205891734) (lf 3252619) (lf 10847144912193109418018)) (node (lf 12953460905) (lf 7181475939) (lf 3342667) (lf 12953460905))) (node (node (lf 14027202705) (lf 12819292335) (lf 2072813) (lf 123158724870216)) (node (lf 53328528793625) (lf 7315529805) (lf 8523849851) (lf 53328528793625)) (node (lf 6789194545579406164104) (lf 14967070875) (lf 3227925) (lf 6789194545579406164104)) (node (lf 32988906012692) (lf 468429893160960036) (lf 3309933) (lf 32988906012692))) (node (node (lf 47830836387863) (lf 106115691389089) (lf 140203773485287) (lf 139654889193596)) (node (lf 1008911880453079184) (lf 14027432081) (lf 16980476124) (lf 1008911880453079184)) (node (lf 129754184581260) (lf 138553499295948) (lf 3227943) (lf 129754184581260)) (node (lf 105015777091751) (lf 131407143526567) (lf 125354526933016) (lf 105015777091751))))))
set_option maxRecDepth 524288 in
private def p1756603 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x190e1c0850e8b6f0b5423885b70bde17821d8c34b06020ec22c5c0690c850d6e2c585e50ae10d4e1a982ab0a160e0419c403380660d6c305437d89b60244102435b83721e0412684e906ca074c1ad837d05da0bbc0bf810f0f3a17c23c0c4e90f021eae10a824d05011ea6047833a8f4f074c0b9822a8f4b11dc28b47a389be13c23d0c07103bd1e7e03887748f3b01c43a8479788b60fb23a5c30f09551aa6298828704721b3428683070e950d06038869680670d943cb80330682182c0ea85f10c1a01c43a883250652043c250828d051e13c4309844907da06e43ce817902e21aa23cec5310862089414547978c12182c3cb83408f371d44192811106220c3c3494799871a0e2c35e46878d0e010a3cbc4e90f0206e4298828704a608e426183650d9a186418384df0a1a13c4233844909211e1e3c383228f2b0f2c21183e48f27087c14082390d9a10c40fb802f025e059a3c8c52708f212322b6c56d008503ae02180eb0adb15442f6856c868313a416b40338066182a19dc33b095e0d022bbc5ef0aed168626b82a70681092612485a10085155e2f285568c9b0cbc1fc403389d200cc16b4643821e1a52221c4bd0c990ebe0e186a685930a74164435b86b608b20cdc4c10986190a0b4c12102d1065e0e181f6806713a429881b90066066c3c0819700621e420cdc1b90a620754112819b0d9a0a0a1acc4610921066e07e828a832f06e4180853109d21e041a583b706b21e4403082ef06f900ce0dc8301086a00cc180853109260ebc221835b06b20edc354819b032e08ba1d7c3af0f231b34143403381fa00cc01b80608f1f0c3439f84ab05c60f5422782930ede176a3c6c253050d1e2e214847909251e2603883248b530c7c17184ab052610f42d485eb0bb6113a393c11703c113b626181c30e4e13b434a8329064a0f6425084f08e4f13dc3be83d903b913b60ed87870e4e0c8c27683d509551e1e252831f07bd1e1622483ec8dc70814101808d0dc51e0e21883ec8887124c24a82ed08860b623c0c0fb05ad19f625e867c8d7301dc19946b389ae0a9c1e584010682119c35c4629851a0b12135c26b08421054314426b8d6618820d7c1bd035d09a6134826b00951dfe04780b68efb13d43bdc4a106450dfe186833486f7050c240840285af0dfc16b837a8ef312740ef477789be13d23b6c3cb0ed90f361e583cd09051dd637b81de8ee710a4201477189be143a29ac5ed0a6a00023b7c5eb0b511c9e1b6875909ee13c40ed87268edb134423c840084ab084c12a476b867e0d0418b83a08e9f1d3c0ef476988be05fa3b3c21903d91d962df82d48ec70be416040d3840e08140cc80d28ec307440f5475f80e202923aec03505951d6e1e183c50d251d661b683248eaf1284192475580fa01e43474753822e1a5239ec28f0e791d460f0874f89520c923a6c081099e07e23a5c467092114ee29d87498aa6010a3a3c14504051d1618683248e87049c10c81e48e83108c1f3464d898619322dcc5b905a91cfe18683228e7b0ef41ed473b81ce027a39cc3df094a0c9a39bc28f0d951cd614783288e67007c052467d897e19f2398c08f042e0812397c10f03c11cb603883268b7701c40f0454385aa150c2dd472b803e0282394c077013d1c9e24f83dc8e4b0f2c26b82a7084a101a353c4cd0d4d1c8e26384df0dd11c8603881e28e3f074c126822c8e3b0d6c05f471b84361ad238cc043049616862ab85e50b411c5e129851688a7114c2454715862e0ce20d8c1c10362012a2dac305009514de29b85b505a91c4e04782a7067d1c461de83dc8e1f17bc29c470d855a10b4154470b845a0d7c28e470989be13ca383c051009e09ea382c43b08820f6a381c0d706be0e82380c30d06650af615f805305791bfe03886fd83be144e25483268a23144c24b85108df71274251850e8df314ac34c46f7894613d2378c1710de11bd615383428de716dc16a46f184be08aa377c4d504091bb610e8267823e1ad2132c26504cd164e1cb84d30a31158e2b185370b2608da375c36d06511b3612786cc8dd30e1428746e784c6081212ec25b04ba012a372c24d04091b8e0a0804a8dc308cc30046df836e1b7609181688db70f2c1f246d988920d9427c46d7823e06dc0b446d588f2145a369c5690b6317942d846d1854e135c19f46cf877a103c1ef46cd84a2012a12ac1410d9a0954104c4b1041106460c880d381a6012a366c255040106be0d7804a8d970c3419346c988c613ea363c21d043e18ba362c30105991b0e21786368d83086c10e861e8b0317942c046bf81ae02fa35ec04305aa154c2f785b68d770e141d346b98702142a35bc13707ed1ad60e881e48d67105c33146b1825607aa357c043004a15442f6854a8ab713341fb84a703f5152602185490ab51ab60dc82868d570c7425546a981ea03f402546a7826e07da352c28d064d1a8e22d812b07cd1a1626686848d43116c1f3469f822e077234ec0e704f11a6e18383b48a7f17bc2a9453d800214fc29e469988be13ea34bc1c303bd1a560e181e08d27000416a853d0bd616e2133c26700951a4602181a50aa217b42c3468f8086154c346c53b0a720002345c17f023e04ac21b4689851e0c8a343c5530aaa14ec29f85390ace000409880868d0b04dc1fb84a703ed1a0e0428387047a1a0619984a903f1) (q (ReplayFast.packedGroup 6 0x5440524845853a0cda388c36706d61c422d5c2930a8e16aa421c0e704f51ebe03887ae908308f441fc0e104f120f60fd81f70a8203242b4808890771a342d682a0906f13240e1823f03f11b960e986e48f5f045c3d788369073169c2dc4837822e0f7a41ac301059d01fe03f807b0d1d20ce0e481cb0d190d660dd82ff06b120c6292826309aa1e92417c13702b520b611f84c90a1d20ae26383850a1520a60dc828a904f0da427a4825888212aa411c36d061a131c1c287590666025c1d3482187961a8a40fc0c301960e9a40ec189030a055a40dc11d02b120660c285b6902f0efc1ed4815894a0fe23fdc5350ff5204e0ab812f040520462dc83c10a79203e0dc82bc901b0db43bb480b83e6056a404c1a1048209da2efc44f05aa177a403c30f06452016235850c9007068c071827c900319bc292867881bf037c03e80a28ddf096437747ef87821fba352c0690d491ffe18b84b88deb135c37a43c7878e12aa12bc20d0516095c14247fd8b0e069a23fc1f708fe07e23fdc57502391fe607185448fef0574080815a827f04fc0ad47f589aa073c1068259040513e622c84f888bb117416c470189821c023f9c2390a2d1fc612382450e911ec608b87b08fdf044c1ee47ed8192027a3f5c53d0f011fa613e87e78ab208da3edc0190fb50dce2e483728fcb061428647e3803e05623f0c367074d1f7e1e283f88fbb07ac0f681cf044d1f6e07180a48fb30b7416d83288faf0a4c36547d585c60ca22e4c32505c20c9a1b9c5430b920dca2e3c7c30aa20c7c2e385cf071e0c34365832505c20dca2bec68d0af91f4e3e1838e8fa3118c27f47cd8b960e3a3e5c1a301c609ea3e4c0dd0196027a3e1c30f06ae0c923dfc38501151c3e18683110e1e022a3dec5510e9216943468311064a0c9c17082928f570314063850e8f3704a40f6425784ae06c23c7c30f06ce0c923c1c38901151e0612082430a891d7617d85370b811ce60738610833306640a3472582560792388c06f0d251bce14783de8de30d9c1b587648dd3131c37446e38a8a169c15146df899a04dc20983bd07f11ace20f828f0e71140622f85008d530e0c1c486bc8d0f006407280a48d070c4403c80668bdf0c4419245ed8086179c23845eb883e1f0a2f2c4b3067111fe09a81310ea91006268847f0801177626f877104f209dc27a80c706ae0e3c02a82818a92174a0d5c24d042a176414081ab036202342ea45d98366087c14045d583a6080410284d9028d0cf619d833d09ae0aaa2e8c0bd0e3d16fe01380608b7b181408b86128b5f070c0fc4405880a12b420445a38a6a14f42ba85b9089a046a1f6c4cf07d9151e2d185468b3b168c2ce458f8b46163a2b5c5a30ad5153e2d1854e85ab174416a40438ba2010a000c5d1000115ce2e885728a8317942a045a98bca17722bfc5eb0afd15e62f585788acf17ac2b3455f8bd6157a2d3c5eb0b5d07362f781cc879317bc1e445958bde1bca2c8c5ef0bb115762f785a68ab317bc2ca45558bde15722a8c5ed0aa10f262ea83c885ab16f416a41cd8b220732021c559008515462a880428a8b155402140018a8a00022a0c5410001151e2a380008aaf085c3714553899e1a0a1bdc4d106f514fe20787108a77074c378453988621b7a298c2630f910fae1de83f686a71d5c27a42bd87d6182c126828104260a1c15e86050f96186425e84df0be201c4298861106da1d643db87bb06520c2c186810f022e1124171828d0c1e0d4c30943eb8f9e182430582bd07d50fb6186808106650fae2f880710d2a043c0e187cb0c321efc1f6860507d61e8c1948449051a0f643c1861287d7070c1b686110a620fac14342bd8c161eac30582bd0f9913b6153875c857b1f3c30481c30f7e0254276860507da01bc3438287057a0afe2988610857b01bc0e187bf09be02541b687bb0f7a1ddc30981db0d520af420684170842185430682bf0c1e0e143c7843b0a150afe1a487250f021aca15ec245057e0af428483a7074a0b7c02b844f008614fc2ec42bd857e184c28585a9070a0e0c30a860f08460f2c26b853b025e04c439284070002183414e85470a72168c2f785bf0aa60b5402182e3057914ee0fd815702b202240288569063f155c02142bf8c2610ec21f843d0a1616a425583850c2a0c7c30784230796135c3cd812f02621c9420380010c1a0a7429c82bf003a14ea3cdc1fb021a1e4e044870f80021c3c2b246a989be1dc428681f703f21a9c1c2843b026a0224238856b0b4617a2343c2390d9a07dc0fc804d026a1a1a1f6c4df0d2a043c08b861308b61aa4308836d0f761d6419484a5051a0b8c1f6879b081a108c21d86b70c2913b60e1821f05160a0429882390d9a18443c981f7005e0db4309812f09da10340b347cf898618223e6c7cd0c1516a609b83fb07ee05642528323056616a23e6c6190f97149c3c647c989aa14723e3c1c7038a14f23bcc31109551736038877886a71e6c1f684db087610bc211835287d708e43a681f703f21dc403c85cc833b12b41f54143828606723e2c02702bd1f0e14782be8f8304dc0ac47bf848e07e406587708f7b0db420e84ec8f770db427847b9851e0f8a3dbc36d0ea1064602e81908f6b0db427a47b3894e0f723d8c3dd0f5f129c0f045cd82020da41c7853d0b991eb60dd81ad00951e0603b812f03f5) (ReplayFast.packedGroup 6 0x241c0b2809503aa126c013833904460994203864102d2109c47b8646880f099421681688673009c0dac263120d009e2618609120e02540b28523004e059424d81b50c9e23dc19c8654836b01c40b28145120e12ec07385d4804f05940a28907097610b41538409080e120425a820b0122012c01381b500e2059424e872f02c51b9e25f84c10cd519d624b849d03ba24042794007828a001a32bc145113d148e26084bf0a4518fe13181d30415175613181d30e51148e25d819b0cd6051413181d3045a03541054339884e24120b2c339120e094c19c8165120e130429485930c1d114e1a283b682cb126c22981650c21114e48383390c2e126c291890b09f9111e2de81dc884b0bec1d24339893a0ce430f8071121a0ce42ea89070982188c261861d0c56148448843398baa241c04a81d50452111c03883390c9e130c31f84bb0e5601dc1f4c1d30dcd0ce62608651068a12ec1cb84bf0cae0a9c19c84b300e21c9c32a842507d1111e24e844704661e82223c5d5098212fc48384bb0a4a114c33a83971226145423c8446922712fc26086750a4a1b24442867a9223098c2c94675922219d2229c9070baa149422985d5120e0e5c25f84bb121f145422ec4790c29114e29284c1097e12ec336866b085211e418084530a2a243c1ca845c910b11e4442491185521db4335490f88f210a424545d58baa1842486c23303bd175624d85d50c3e01c448687590cb12436038890d0e4e1952486c49b0f120d943e845d5921a039c24e87a10986241c04a81d5045222f403882630a761752486c49b09fe242e1b287889213074c25c4907897a1862482c3cb07d10e7e13485190a2e0e7c23e804a9203043c4804903825e08e4100439387560d5c1c9490188920f9a344c49b06da1a2245ec8bd0c9523fe30b82330c151ebe038873a8e4f127439346758cba1ebc33444478cea1ebc33143cf879e111a47ec14f01450b761d382dd075123ee2b3808a89ff117c27f48f983a6081a1f4c49b093a01c439681e1051a0fa247bc28f0e591cc626d81d30e6123d60978077040123ce2a385b291d70494475489f8426227a478c1b305791c960e88724823300042bd8118824f049c0f248ef82021a3a2e3c8690b8d23b603781de91d701d40f648e987820432473c077066d237e0e788de89f714ac27d48e58a3e13ea471c1290ec1238609587608bcb179420548df8422079a46ec0e90a91236e147877c91b304dc0fa48d780d21d8246ac12111a700240bf4767823e1d9a196c32d07f1175604f80770ba9234610a84db0dcb023c37248cf841e099a466c2190d69232e03181fa9193072c03c81fa918f089c0f241fd83ea026c0ad41f583fa12740fa48c5833e09da461c23310192306253849903ed22fe0318878917b08cc31f48bb84661c2245cc27b01ce09dc37085f485db13ec17684fc8ec700743b148b780da17ba033c07b00cd22d6129822a85d3124c174848c91670a3c44848b18a1e062c28548af8b3a08d20e0c28b050a070412e48ad82e205da455c31f0ad2022a454c679047e191a453c01f01450446088853c8adb15b407648a58df61a9a23ac1c3099a04dc0fd444782e6115423a844687cb12cc1f248a3843e00bc058487b803221ea389c4db0e251a0e03686828dbb131c36e4681899e1a02241c4cf0905212626588488e270d2438947c589c6209a341c1cb0d051cf60da87c48823104439e402d886600b244dc5271135221626988848e830f2c3a0479588b21e52450c52d0a0110061e78400906b0d2c41a4871803221c2379c3bd08221bca0f4c075024a07a22e9c2f30755115e22b84fa874315242e9839086bb0db4119879e81b303641ae83a09093212419a44ad895a0f9a44fc24d03a6080a3e2c1210f8905060e9814104be080a17cc2f901d20eaa36ec3850dd21284198416184c6145a003c161000e059a0b4c1b5004e05a2262c4c5048211b4286402d805a1b7244ec5c105f5163e2c787649137096c44cc47d0a2d1fc626487f10e92225e1c4850e81ab035404947af883e1eba104c1d10459080610482008813135c21682a708111ffe26987fe829b05340fd48958eae13c2449c4e1089613ca448c327094a0f6a408c3bf1021221e293878b08f20c1444347298e52082a447c18503020fda446c14509b2085c10146d589a21b5234fc4a70d3d222e0ee84a707bd222608a853c9043108c410488789a2149c12e85168b6b1e2c44185b48edb108c3b64885872e149428a488388f2134428a80d90a2d2206029804f0751205640a833090ff0a7c19846ff851e1bfa43ec1c303b9172e2e5839090f703940514879826a04c4347414d829a028243bc45b025a0f9a1f4c10f07d121d6073887386da0e9a438c8330e9121be254833490db112c089869290d70284434c06d0d19202e40580a290cf20cc0fd4865847e13240cb414b838609dc0fb814b03b9218e0d180e904f921863a485450d1a1f1c03581de90bf21641ed47af851e1eba42ec30d02cb01c43ac400f800a003c0b2485b80c6021a42cc49f09e1215e03b80db016d0cfe17584fe86770cec19f876b096e03641be4855853e0fea426c4e51099214e186833090a31bec0fb484f80ca021a426c4e70d791f9e3f38748909701dc19d4849894a0fd2241c0810e9a12a41994193892a122c0c98482908f))) (q (ReplayFast.packedGroup 6 0x84404a832b07de0de4200829f067e1812059c401070a1c04186826b048609040cc80b306d60d9c07f88810536175435e40ff86ce0dac20b829f070a05740ad811707e6142c27286f10b7215ac3b7885b0fad02ce12181a304de100c3c040498c1e0844024860680b70e0c3f04049811e136c1f78049025a023c05688c30c2e114405980ff00ba016c3b4445187de023c26d80ad0ed600ac155412d811e136c056876b025a105c302412d853a043c228812d0c25051e1de840f07f1012602481d304c2051a228c3bd118614fc1fa86cf08d20a4422885db0bae1f1c29b84e70e95051e0a3820a815b02b430c44ed870a13b2092c12503c902b63088215015a182a2fbc33109421294287890307f11756234882a8b9b183c23183368b1f163c307446d8c66230c33643798c0e0ce64618616815b02b4103c60702cf23fc1bc40ad815a01dc1038349067102b60568207006a0d2410b814902ce07bc04a860f0c2a0e14186846d0486172406d80e904e202c430380690f02077c2b381c7010e0cca2e4c5c90c1d11b618683850b9a038407483330a1e1444236829a8b9b0e141d4858f00b209ea2e4c38505ce0e9a2c7c3850a1e144413d82dd09ca139c236858f0349081e0e98167015a085c1038069069a023c26d8205047215b6155834305ce0c921a1c30b0942190c1a1420783a6081a158c50d098a11a43544207815a085c1a6808f09b6081c0978167055600a405880db01a6013430a860d082a0b9c1d383ab07020e0c1c482f506860c2c19182b107f20fec1e1846d0d7902b610a80ac89db20341b6849c815f074c05744b583a6102a056c0ad0c210dee13b8279034615b2056c0ad06f512763b8849784e20e9a201c567080502b6056860a891720ac1f884aa815b184430c80ad011e01dc19c40ad815a1842216c04f0ad902b630c8605015a059c04a842c88cb1b74231c615088f0a7c306442d869a0abc19fc1ef0c1e100419f8639084e101a19fc3850e0207bc13582e7033109ae18683850dd2144427284e708da0cfc13d82dd04d6068414f85b6867f0384074829b909a0c7c2e4856910b509ae13d82dd0752068c3ae419984860e143a28701074e216c07485670f0102b60e980ad02ce136c057c20703320812056c1d30c0a02b40b38349015e09ac26d840b04c2097c0258037085a0054223829b08ca0cfa223c4630f5a05fa216c12d0403181c30682010c25102e105839d845606560ca81468673183c1c2870082cf059c10ac07511bd080e10184a10d7223e2101c385028a1364374850b0472119c10184b50671059e10a8007042e05141a68035085a06dc0b342158c1618441f781ef012a08541578349081618f430d8633070a0c342008701054616b42d985a70ad6111c24580e101d20e7440486e289170e9c16e83670b29111e272882b0dd21104121884f0955102e10a8349055e0fbc0f78095084e1864203c4070816183a213c8ff0c321814307838508021c0415185ad0b66169c2b5839d074e0b741b283670b2a1f4427286130b7a20ac20e83bf08760f72205c38508021c0415186d30805101e121883e8807216c043806503bd10061c28852875b0e1437486dd0e7e0e9427284e705460b6c41c439d861a0384138885b0dd21e3c2e484e50b71085610a837b8c0e23fc30c8379901a185a10ac4d903a6085430342eb8a8a1e040d0827a85cf0d9427f4215869a183430284210402184c1e584b9062e1e543e882eb06f1080608b828f07be06d435983bf07821c420dac28f0f0e1cd2049c0e1074d023645885b70a15009e01384bf0c29009e4838027011a22140cd408d920e009c442808c804f130c04984bb120e066c01385f7088e187417381b50c8a1734203864a836b130c4838093004e17dc223861d036a109c1e5837b0812094c2ec41b58986024c10081b50c8d080626180930b9a191425d89070336009c2fb84470c3a0b9c32086890c9506d626180930b9a22f4223861d0c960f2c2138674812702344838027042a051404982590426080404785f0812708540468093011e06d420540938b9a009c04985cd004e122c3004215811a17342238027097617cc3158625073a187c10a86e4873b08cc201408d920e098c01384c1011a17ea173c349054e00d421684ed08020b3417382d9073a1c52046c4c1088e188c0a28217120e12ec205808d0e7a0eb2223c7cf092e130422382150c1e12ec372448b880617f2223c48b0baa052424e84468bab23fc2e6c9070a47117c4724497804e17c2245c48b093a0774087845b0e81122e47f890708b62392003c08f000d12061ba82d8800f10ac003444388b21e5400987408817085c0a28200881303dc078804a880f191c34486408807125c3da43ad828a09a402584b509020ce202fc48b00be1232134c2690aad003e018804a800f00a410b81450402001c00781910161088e24683ad091d059621d881881271b842fc40278976009c11184bf0986101c29480930dce19241cb84028127088c01384070986059404a84bb012614a41cb84030c11024e29484bb0126066a203c22302ca12ec22186570cf9024e0a282590426100c100839b0125100e12c85188673102c3868402844717343e788ff004e059425e80950c3214844888522804f12fc30a84bb02ca009c32b87ce804f184425f86150986) (q (ReplayFast.packedGroup 6 0x1842103c0e70ebe1a743d087210f5e09f411f815104be099a0f0c007040e17c4073875f0f5e01c402d829b06ca0dac3e8861303c208fc432869504f61c1c08081810ea90a6e3d7807700e2039c3af80930f120eac1d3874506520c2c250805305720e04307860d0d5e1bd4262861484cf12a40e281c70e5a1a3429a85650b4a0a4c15c82b3075210043c141e181ce01c43d7875f04be078408a829b04861c3c396826707ae220428384aa853701c40f0811501ce1ebc3af870704ce128444b870e84cf23dc396802507ae153425584e50b29097e25481c5038e23dc346854d0aca009401e87bf1101081e00385f101ce1d7c00c82e701ce024c45b879d02220baa0f4c2e104bd06a62738383092e143a0c8c23904de204a024c5af00c60122003c0070c3104e600e8878809309dc13c819700aa060447740078c2204e402480070c16182419c81e904ce025431d836d032206a20f4c21d0c0d04e609c860a836b106c0da41a9829606a209cc33f012a04e40a582e7035206460e58190835308fc11080930351052e11f8385029621420d4c1f7035207e20c8c4a903920a6c19240938712024a057c27b075606140574139867e219409c860f029708fc1c2834d03d2154c200851101d20a7c0c4819082730cac19f809505ce08fc4328837040e207c044814b0ad204e418f822181d209ec02c83aa840b1b1c475862e83d308fc1c281e90802144437d83f303ed049e10e8126835306a419284a1059614342b48189063d06a603180890aca1554039414b8a8e150434685690112010401e881f0fe2139437840ad835222b2024c0ad0ca618940038645009219cc0a58204809302b402482058c6a02d603a88e2816708fc1088204809302b43298625000e191411f83af0ce2012403484430ea619ba024c0ad000e19143128653047e0ebc33881d50442012441b80b500ee199c059833a86f3106414f8814869b0e1411f882d0946128427284e703ee154c1988511075206241f9830588e216dc2f482f70a910b2e18683110111081e03785ee829708fc0a54167826e105c1fd855b053a212a056c0ad0c15051e09b83ea815f016434840ad8092025419f823f0c0a02bc0b383790c2e0db439187710c1e02b41c08615054e183421082cb069902be19f80af0c1e0e1418240af80920cfc30280af047e025419580ad0c2a135c1d68613083a051c1c082a70c1a0a3c1034147847e20b425082e7028d0eb604a833f0c0a0cac056812588861852057c23f012a181c1d788370c2a01dc05782af016604943074305847e143c37d85110942139427381f709fe06241b283a5074e0c8c16d83050ec90d5e011815a854f0a9c2d0807706ad080641981f8816b070c11f883700ee021405a820106c3036c0d1827a86af135c0fa81f9025e128c37d850d0702119c2f240b38b421b4438184b7016501260248610840f13fc1b2832306520c2c03482068093182c0248604860b038446e4049800e0c140b380950c12181c30b823f06da13b430783490c1a108402482cb0c2a0d364108612860b0cfc11f8095069a183c19f8095040a18541a48357012a183421081d508860c143094357867e08fc04a8357069b0cac1a682af02490d5e19f860f0692181c057c23f075e02bc30a433f800e18220a5c23302950cee04a8653000e1914195865f0842081433884430cde045c14787b90ea60f7c037849f105a1e1c172835710210c6647982a2860b0b9c165c28f036a1cd4191811306220a6e2a0856100e509ae16d8322824b04940f4425f85ca0f8a108c137082e229446c88c10c99081e0e8820703d60eec08783de840f074425c4205847e1a9c45288d90392072c0658792815301540544203864616e4188855f00e508060fb81f9010621e20a3c147064907a620086e90546139427383ad0b5a0dac2ca4191905a144427285ec828f1bec1d381f703f2038407488be825b12ac28283f6824b0e1437486dd0df61284353826b066502b611f80498d4e23640e586fb071202244198564800f001c30c402d842e073c0f440078092085c00381cf0249001e30882070c1600b402480070c1e0e14024821709b2001c0a28202805b00b426d8049042e04b401a860f070a02b42e488570e0104b6100860e805b02b40248149042e084401a802d0c1e0e1430a870103a601dc05b80d3040a036c02682390b1d00b60248217011e02b447c812f005a04b414e81470c2900b602480ad042200b41568613006a10cc14b82ca805b02b43098217006a023c05b8731032200b2108c049042e02b4155812d0c1e085c0e983850b9a01dc102823908c9066620a829f033100a601485388403118c200419991ce17da096c08f06750126024861081ff22040ad40498092182a06cc3610631012630280d900ea012206cc60511be0126024809501b20de43038615065607bc05780ff055e101a07fc6070c2a02bc157842681b3012405686150c1e0de4057808f03a61c4c2d087030167036411640af8c1a1084221820081571a7c1ef40498c22182c10a83ef009202bc0f7860701561812057c4db011e02ba055c0950166183a054c0590751029e0d1827c8093182c30282110c0e084402480a90156029c1f781ef012a02cc30784db096a0de426d806907de08e4130825f0ada012c3d6830500120182024c60b0092) (ReplayFast.packedGroup 6 0x1822203c3710bbd100e1ec881c88030e1424142dd85ba22741d443f584c21eb21f5c1cd09550c4e040831283c3009c0f0431390de1d3214bc313066509ae1a58217006a1cc40d4826a805710bc015829710690fa614f81e70a120fd21f1c44d07b50f8622283d087af047c3b043cd86fe028c00f80190dc5059e2668166878f106c3dc4147899a051a134c4d504d10eee29686c8815f137c05742a789920a9a108c4c704210de626583788687126c1a1439f89aa0e7a0a3c413028d0eb626384008383149c0e041e78996079a1bec4d512110dee07b88a286e7009c2d74197804e065a1b5c4d50c7d0d9e26a83e8836b0ddc1ba87a705b10246048804a809320dc13c8697009221f20ccc19911ea06d20c8c4df0a1a01641d1819104ee06142ee419189be1dc4286827704f20e340c8434d8f921f0c35e433f80ee0dfa057c4e509ce1284057433b856213c41b48819077e205c1ee8321108d0aee15d850e85630dc41584339839e102c06a820885f308542f8414b81ba052a0e6c80310121d240e6810502120562175c0dd0ff104fe3fb813e85bf007c0ad40498186012215dc80904f2031c1bd42b98642078a135c2ad03d900fe01f80ec84bf0bcc163420385220c8a0f6c4350d89079e186887e8333066420a829f0a1221220dac199082a0a7c28483fa835313643a3419180aa05960c286908297038c3a4405980b21842049c22703cd016e47e81f480b309b428181e10c0e140c13681e100b206440b28203036a016c073827905ce024a02dc0e7021e09e413d805b057201a403681ed04be052c049836b063a0cfc2878389075a1c1c0d480a28127024c13583aa8573039c13d80a50e0e0ae41b5833f0a1e0e241d642b98eae024a0dac05902ca080c1368503000e043c0a487dd00d2039c423884282cb01640b2823f036a0a6a12fc64b041e18aa0dac50300b2064413681b503a2043c0f081eb00d2039c12182410d0e02943a481510fd10646136850303c2181c1b684df0406039c0c8809306da137c073850f0f4614344218221075610ec0d082df0d510646101819100b2043c1368503000e08fc12f829b8c0a083c304425f84da05243ee80690486090411f836d09da1a1c39d88b71155080e28181b584da0baa0c9c2030651064602c8165821e1ad202cc50304da016209ec12b08b61a8c247817902e20f32045c45b0929016600381e100b214cc0b281910be2185c1b684df01ce0904121823f029220343dd849d09da22dc284808b06da0cea045c0e707560b7c179805b116e11241208243047e177c21c843d087e06d402982f9014a028c04585650ad2157443485810b620a4c15083230952043409e83ef07ea10340c941b5916e039c1208243047e1e042a887490ace15fc2e0808b05f6028c39d82b905760ad4434832307ea12a409e810c832305242f880e7036a039c0a4833904f20dac1b381910dd2143c13d8389075a014405280a300da0c740d4c29b046d059600381e100b214cc0b281a904be17c20aec01f0842057212fc25f0c090cee02d83ab0676113422580530b7223ec051425f84be185a19dc36d09be016c15886bd05b7112c27842b1889a13c212fc36d09be039c11f8239101a1eec1378823116e0eac16f825f003221ec343815502ba01dc034812f082e10740e882b111c2191a158c20b09b2136c335425f8482090c11f87810a92159c2e2808b114e0bea0d4c00703c2016429985f101ce06a431581b589be0db404941a9908606840d1819f0d3a039c0c8850d0a1e119c1c4831f0b3208dc1b687bb0892174c248419189be0ce41b5833e82cb17d431d80e709be0db440687bb0892208c1d5846d05e605940db8495086a10c431881b50c6d024e049825e82cb17d4073863b07560bcc0d4849d0892137c30d822902ca08e411f862d03a6136c1be8191081a1eb424a416587560b7c110850d11720ac40b240af86e61d5a02cc0590c21019603284aa80b30b9c17580af09d2078407383a7070a0eac45b8243047e0b6c0298059014609f42b1808a85b7039c1d38385075622dc1208243047e1e0418f80430e92159c2cc8585011608dc39d80a304fa21a4348833b029e0b4c16d816d064612a4252810c867715242e28691003e0bea19cc0e70756024c110827b04f209ac28681850fcd09ae250826b067d02be17380ae8537165c2cc85670a7a150c04581c9078d02be17580af0672052411080e70756024c02d833b05b60a6c191433985d6039c05781e107560bd417c8093029213a413c83ad04f502be17580e7067202bc173834c875b0cfc3f28690869b188413d819f00b6024c1d5822105e60cec16d82df06461284252850d07c2119c3138459085e123a057c2eb01ce0ce413c81e105ce13a41d582f5012602bc286833f89ca139c11b859d0ec90cee17d85c30b8216542a884e510090ce60f082eb05ce039c13d81a303421a7427480930fcd0c2e314832285d7001c2f842cb8a921aa42e2842483c30784305402586520eac05280530fb20ae417d80250a9e1712103c881014507860f080070596081c2fe867300e2077c26f879f095207140e3836906e2078c39688bb07b21f1c29a85b90aea10ec08d850d10061e02103c2eb00e2081c1b5874e85d7230c30042cb83c223fa14dc4a104bd099e0e388ec84bf02bc28641e183c2)))) (q (q (ReplayFast.packedGroup 6 0x142c3e9830d09561f1c30340118056004401dc0710c0d00ae01581b50076185c002877706e20da438484df03aa0194036809d063a1814139824105d6052c2c884bd00c2113c21e853d09560424082815480cb12f402c81b50076185c002877706e20da438484df00ca090412181d507461af418f8893087a10ec2e7850b0fa60c3436584ab0c0a0904175876f00f61cac149407b84820bac3b78243047e026c03d81cd08420a4a01dc0050076019640186048077001425e8059036a09f401d86170e121ddc18e832106e20da426f806d0482090c1d18691063e15442e785d700ca028c0a8814f02a6019c227843d0876142c1fb83cd071d019e40883de80cb01a40ea809900c223843094061848608fc25e841d10220faa01dc1b50c2e0046002877706e212f4384827d014a0144120824300b20e8c05786910f021ccc0a8814f0ede209c35e8893087a10fc3de82930a260432002c4bd00b21be40024009864212ac1ea84f0800b12f404880590c2e137c01d845508c20b6400880bd02521eb40028605010e01a4004817702e2012c02683070b7e036c03087710a1a09ec3e4816480c31814015c23f119e1822002c45508c20b6400880bd01221eb409480bb08921e8c1b484df0056184c25e8059083a04f40bb817100960c1c0438069000a2244030831b01b6027c03280b30a19019625e84df056201641d1824300fe019c032408791c60242008c45508c20b6422487a306ca00ac309809103a212f402c8209046208e40ba877107020d8c25984af062e07ac0f2860f00d2004400287370c1a0c040438605053610d41648312810f12f426f82390a1a119c13680950292021c113861503fe1dca01dc08d018100de01b803b009602f416c40c1812218140db811f11aa1d82046c617027e00ac30984bd09be0ac40488059074604a409e817d02fe05cc3d680c1017a0b6417e88e300d200441788365116e13c43a2832500fe112c187808c82bb09ac40883df10da0f6a03fc7db047e090c1208271013e01fc455408d810e023209fc091029209b404a81d1025204f40bf87ad04120984463413d825200243b0412380a21a42033c4a7094a0efc1de8811011a01b403340b384f6021c19d40ab88360a3c45984ef065101fe20e874500fe13bc3f74091897a016437c81170c2d021e25e84df0a1a1dc42628469012100ae04381170055024625e805907461f6c3e4831f069a173c1b887450fa500ae0158616810f021c22d88e10c0a06dc46a4087829212f402c850304da025422d8821025623843928069044e021c180842f027a12b43cb81bb035a0a34365860f01220fd425a408791c201a401588210c2a105c0ea83d30c2e183426f801f0e66131413a814b02ba1fdc020c577023900a601f80290057021c08a40298c2e02ac02080290816181a014c23f015600ac26f80290be200fc08a877706d20dc438480b30c1208e425e84df03a6183c04784db0416048c211839c8247023c1a3844902461ea419e82ab062e0f941e7829905b1048e22483810732142c23387ad044502ce3068421097a0c34133803f07a604541d185df087a12ac1f481c50166068c3f540b384ce0904121823f04fa10b42be813e815700a4302404189be12f408a83a3057500ae2f88115005600fa014c5f1007e02ac0208029016618ea014c4bd0092192c10b8028808302ac02040b3843a1c92020c4df02920102055c1150be208fc055803f0c12074c11c87090892085c21881230a7212b40178556815708e425e864b03a6085c39881d9035219b433281990cf5021e22c84fa808304541d184bd057100fe30981150df2021c055803f0be2045430b80b30082106c3068605046607b2020c0b30466137c25e83a30a1a0644020860d0c0a07b63038193806a10d410e86d68323137c25e82b104660ef423481910c0a18341a58435006a07b441a829d051a0fe4367812f021e06dc0b14191851e104413584ef032502ce30b83a3032100fe08a85f10df2182430b83a3097a107405980410c1a0d2c3b883810c2a0a9c30783a3097a107405980410c1a1dc41c084df0a1a0ac4186838d007e112c1df846b09e212ac1b2883307620d843a44041897a137c28682b10ee20a3c382826b097a143401f804084d70da4403403f87160e342a188190b6e15c401f827a816712f40594041811a01042db40ab815606d637c81148157021c08a83a3015619dc0da826a8157021c08a83a304d602ac30b84bd09be08cc15cc50d04ee09e40c280550f5606941ad80ec8157185c20e823301561dda135c2f90c0d06d6119819189be12f415d8190810f08fc3048087047204540da852b0a01045e1198606810f021c08ac4bd00b1021e309826d0816045420580870be208fc30486170472074c1358607022e107430241178472074c13587770c0a02ae08b82b9015507660e9826a810f184c136840b010e045647f8606810f08fc304840b0be2185c25e82390826090c11f84df11261c243bb82b106d2181c1338115061a10940ec85950b5a1594151808706690766186828f0e6e204425581d907bd109625e830d04ce0ef425581c50d25045625e84df07460454046c5950f9a0232055c117015504561f781150cba136c398808f096904563798117022a168a209c1d3081e107420d8663111a1882205c23f05f2) (q (ReplayFast.packedGroup 6 0x204186833507da07ec3a68131026e04d406686e30546006443585ac810f106416f407b8a0a12aa00dc2650036146406b822c80cb04dc46c814703f6062c438406183c2196a02dc4e105b501661c28336809308fc0244037861a00dc1c585b90d26169c04182a3066900de18687010662020c18c401586660cc404286e2802303e42048006800b130414f841507f100060308523002a09b447f86170002181c00284d504c614ec3d3820900221ce4308827b10ea067c1c085310a32121401b4011919e025413184d50a4a164c28b84790671001630380110292047c00287390c22235c01240118c12130c00a800104da025411386050e4a1f2c309841d010e072c0e4801101ba09d443c81fc80231f2c13d81a10eaa016a002c607023e235c00a860900b2036c000800504da181c08f81490c12130c0db801103ea07e4050812f0952072c00b832502c613bc2068431011a184a008c5250746182404a80810c1e004403d860d00ca1054224845b1166184a02cc607023e235c000827b02920e8c2618005014a027c383807d010200443488185030223040fb8059106616b2046c1c902321eca043c0010f9611fa012c36d004901fe06c84b8807721641ee4015802a018200dc04b04ca226200ac001010e005429084570036148427e401b86ee120200ac6170076006c03f80150c69006e048803b0036023403887a109461c8437e84f3021e0f6422487410c2502362928001011a0c04462878a811b000413c86310a4a025406d888506a20aa4319876d0c6e0a3c39f83650d960ecc04b83810e01006e00d860700e20abc3cf83710f42128c0e281c70e421bf427983d90b5501ee2928301072e114a00dc01b012a01ec19583510a4a00043cf827906ca036c1d983b9072a0bf441882d880f7009c000807b0cd619743d08277082a129c0e2827901ba038c447886080f70e5c292800104f21e7c06d83650d360e7a00dc525000218c431c84bf082a09e413b8093111e01ec00f808d0c660e5c00d40938f8a127c1de83c309ea101c279401b800209e407180dd082a12fc136809500f61d240a4822901261cac43483c50266006c1fb409380ee0d9a048c03b0c0e0d04304408d81b60c34265829f03ce0cd41608381012e0bcc3a28365076901ee000827904ee037407186908077185c03d81cf000209e413b80dd01c6067c4678605034200ec309845b0256234c358407b80f60234325808100021c043a681f504f209dc0e4818101ba038c07385c70295023603d8001000a09e413b87c501ba038c073860901020fb40fa839103020a0203dc07b0c2e18242248001098609e413b87c509ee13cc06e80e306e2128c27081f703021af203dc07b00021494043c73904f101fe000869c80f70004136809504f209dc06d819f0c1e1ce4032c4d3072e14540e8888508ee019416c87ff07a21ac439288d5044d019617e8495076a0edc17783450d15000600286190a46000430b4061800a186200ac35d0c21000600a823300e201940f7800503be1dd425181c5038e0dc439080670dfa13cc1ec868d000214d42cf857b0b4a092c14981870306018408d4067818a1fb200ac0150c0d019600a81170c1200541a0860680b30ff41fb82b7054100f6260885280570d7c35f4015800a18640e88239005608ac116801504e205cc0b8803d0c12135443983810a6214642428487006f04a401b817e807b00541b683a3005609c404a803d0976134c268860f069e0ab418680810e7e0a3419a80a30756118c00b825e807b00ac00a81d1047208ac0b88173045a09c4094803710e60e0428e8519090a121c0bf4015800a18640e88239045608b404a80150c12184426a805901aa036403d401b88ce14c200ac02b0472074411681ef0c2208ac0b9817100b2183c040830d033608f411d80bb04e2001409480370e021a0c01e809f0146013403480170036012c00a860d017a0a5416c403d863e15143a485cf0a7a20cc1c8803d09c612aa015c0050c32074411c802b045608b404a806700ca0cac06a80d90e72182426a807b86ce0dac107819500f6149428b407b87fe0df2033c02b01ce038c06e8239000a08ec3e2806507420fb2032c73900b2183a030c42105bd00f624c810b03f500ae015818304f900ee3e2889300ca1af2015c02b0fda00ac002803b0fb61c6401d8149005609b404a81ef04fa089c0d1809f014a010c0f981f102a21d542c287250c26224c0b688e8807700ac13e8123014900ae11c802b007a08f406480cd00da01a4002827d0e02028c439803b06e21df41488060807700ec3e2806903a2019c3be84f50dee13dc27082d50b7208ac2c6853d02d601840d283d9029e23a2033c069064218140a8815300ce01860e886b10cd219e440085930cdd00ee034803b00c201961b882910ef9018603487c5029206942c4803b1126165202cc5250b2500ee0e886b1119e191a015c02b00d20744002826d012a09f438c81ef0d220524049402b8056029c302402b80d20f5a008c6190c221854442860e800b06d430b8005097a004413c80dd04ee015426f87770e1214341b48371030a10ec35e4011848609040158011036a001431d87a1038a1f1c43082eb04fa01443af4011800a12f4384877706e20da426f802b0482090c02c83a30022038c01d86bd05d60c7c21e843b0b9e) (ReplayFast.packedGroup 6 0x8fc30580fb015e1ab2004c009002a130c26f850d047e182c07d81ec8013070c2618009082e04dc353850901b212941f88330801305240e180150986008430985bd083a1d4c02b830d00de002430b80af00fe01ec03081e9040501ee09883c100f607da030c4c300c200da03fc4e51049018614783c70db21cfa004c41d09be0ac4004815c80af025401ec03f0c15008607380dd10ed005600a8617007a137c415836d00420914123823f070a130c3d183a700ae0e9421d80eb05ea020414b86bc80b3016c3d18057089a0b2a01ec4df00420914123838509860c341b68139075a122c01e80570dc50056010823f04720e14062801500b2018403f821f0c3501fe30f852d11421b04104871d019e20a2030c385004208e411f80c5002a0164030821f040901861c28021047208fc062801500c201662fc85f30a5a06fc14380db01aa0e9a02bc057074d005603f8021048a091c1c28059084203fc2a88043002a17042f384a1105611c416982fb05ce0e9207fc0590842130c03f8021047e0e1412d8881020a20ac25084e709ca0ccc19881f3054605542d6810f01fe1652082c4c3070a220412d8059084210742068021027201fc2338505020a0554186833109560a8c0838441079216b207fc2f7074a0d9407f4105825e07cc422810481ff103422f80ff083a228432a40ff81ce0f9a02cc3850986031403f802100b203fc0f9870080b30e141228247047e15442c38059061a0ccc19881f3034e056c15a80eb0751016612382450aa2161c2a5823f0dc601640f981a706ad04b62a887fc818b008412383850986020409c8333018a07ec18a8879070a02042618337053a008409c81fb025e01fc19984a11056119c0828245048e031402185e70b06129409d8101081a11c421d83dd01ba045c313407f80420e14261807f010204e4199833703f612841f9882a80ff00841c284c300fe04dc20b812d01b204e625481f10665036606c81fa825b0e14252827506610366196812c80ff0c3428181ef06560364010823f04720e142618701075a07c40f98275025a103c09c816d03a2097c03f81270e8617e209cc277027214b403086c90bfd09de00386c90ca909d624f83f1105505b62fa861b00c218ba03fc1d1041208ac0b6807e84bf187c09cc3bb0c4d021637685f0804310041c284c30d021ba428886fb010a020c25084e709ca119c0fb8331025e062414e83f3020a0c1420683a504be154400a884d0a960b8416181390041097e1c284c30dd2139c28884e50d02021437d81f70312128419883f3060a0e940978467053a041420682751102097a02bc057074909d61c286e90a22128427283310546169c2f1847084bf0b0c17085b681ff0e1407f825b870a02a210fc0070d3108060d1882e82ef020403e85450eaa169c0bb4079906608040fb807902621a320afc21f005e0dcc0cb8077025e0dec2c5815e84a30afc41440d3886a069416740b38166023c00880d28177099c3e284f50efa13dc37b84e105c602ec0ee424b9082218c2a281a1047609da121c1ad092506be10c8283050a03d40d7423d84720944366850d035a119c11e4241826e105c040855a847b1eb4248423181ea03f40254229834a0b3203ac1d100e9089e172843b0bbd07f615f80fd01ea07f2111c5b10b9d083e091890e841706440e341a983520b1a103c1ad04b907fe29681ff09fa0bb40e282d883ff14b422b41fd809606c4099849283f306d407d81c680cb133403241598992056200ac4cf002907b6136880e83d709b447840c78832031a02cc4c700b105ce29381728023011c00840078a5a001a0f2c3a3061107861d182d683b30edc30841cd876a18420e3c3b90c2103e607c861081fb03f430840f381e6184207ac0f50c2107161ba861081f703ec30841c1868e18420dec3450c2106d61a58610835b0c1c30841a9860618420d2c3010c21066e1cd861083330e543084195872e18420c8c2fd0c21063e1bb8610830f149430841818a56184208ac5290c2102be2978610800f147c295800680c314b40df80ae800f009c00380610302045430141818002018205dc0bb0bbd0566286850b048a1e62052c2650a3901b6399806d014903de0dc821b0a4e03da08fc11f119903de0e0828301ee09720a1c89b028606c40ac407580ea1ac202fc45d0a2e017c13240d182e2012a02ec285031e034402e804a82fb0db427b417785421f7a0bac3890f560e9a0b9c47d04b6146a0b6c3ef07c10246048861482d70fbc25a4165879e18520b1c8870c290586410861482b316d430a41538daa18520a5c6db0c2905163ca86148287220c30a413f8f22185209ec1430c2904ce23d86148257051430a412389a2185208bc42b0c2904361f784368217136430a410988521852082c4050c29039e1e5861481cb0fbc15640e387de0aaa06ec4230c2903661f784dc80a3055c028815881ab0d9445040c7803e1f02062c0e5040d0306293851880530004014409d843e027414281bd0d9902ae03880ab0dfd02f60d5853b081102ee44485b881670d243bf40af843e0272024c0270091029e0e888b480cf01f404f8067018e1a02052c2b1051e0572002c421098204dc14f8379000a0fec1c384a7078a23040fd818b01061d8c347409d85160a0c07b86cc813707ec0fb80c90111024623c8160811b))) (q (q (ReplayFast.packedGroup 6 0x662618417000e06e430c852700860754233813704da019435381fb047203240c582870a36092406d83810031019609b88c9094e07241fc806501be056c0c288f3025a0a84040887a80cb04dc25383f9039212a446481510ff60264040833311b203340324051882e04dc261881d00a2055c0d3817710ce1622021c1ef029202541128042808f186422d807d0a4e06e40418007082e04dc2338491091a0bcc217860d003e011c161810f051a067438b408381ba04fa03ec0010c1501ee12686ac80eb03ec0d54055813a0a3c03f4053810202341bf81c903960c62012c0710049010e1298282808306240c5819680330064054880a803b045428d81950be20204307401780aa001c00b81c1098601ec0b3849f070206542858618802f001c02a8137082e130c0f78043008221540298017003a051c11c86370cc219540da81a51152061c0e88209045605c402780b3038e066c38e40178082001c02a8075036a005a03ac4c3082e04dc42a860c802f010400b80e5000e069421782c5051a04dc261830d00f60c9c047832304d60dc43ad40538082010c072800700aa04dc20b84c300ea0f4c15f807d00a61b0c0da81a5016e0b141b2828d0e7d01d6021807d028e18da020c0430c66010403a805480fb105c02a80070d0a08e410d80308087005c021800700aa025409b84c3075e01ec11c83c500fa08cc32880fb057e1ab203ec1c301d21a5a021c07d000e04dc20b84c3057e061c23a807b07f6127c197850b0086196a03ec3af047201ec00380550086182c07d86ac808708cc049401781ca001c02a8137082e130c021866d10aa19940da81a5028e19dc21782cd0106005c32c815b00fa022a041c2bf061a215433281b5034a02dc2178365061501f60038187003a08fc33f40538c6621543184043800e060434c4041828e19a200ec4170d09001e09b84170986156c03d83fb0d0a03241e28007047600740028083065e01040d182730aa20b72020c15b0a7a22042a2401d882e1a14003807b078a129c09b855b0192130c1fd814700aa0254020823b047e032409b84170986010c00e831f0a92173c2b485b300fa026c1508063056a1a5c137815a8087130c138824b03be023c29e4041847608fc09b804304e602bc0208156808704dc00e831f008615242e7857b0b6601f415082b5103500761008053003a01f411182a080fb0e4c1d4400781d6105c34281370ab6032402a8097021e01f41dd86c9000e01d4317409782ae01440c1812c80fb01f430580550e36181a03ec61701d6116c02a860b037205e40b8840903d901562f882410be203ac1e98137082e130c464855b00f60fec34283c5026e026441d818300fa105c0638055012e04b4139873280ab015439985350aea01c408e40eb828e184a04cc0871075025e04c80971016060c3aa40e9811e20f2071c52d0d3103860d2810903f9036626a809081ab0d6416c40cf85221dec158408b833e022a059c1a50165031606d804f04f211f43f940bd88ba090c13240b98246149c0a140b7834a07e2059c04f03b102c6039874480b312f41b680a3070622c402c409d883e0a3c04e8322815f0384074874880bf048c02f403586da1edc0878895006a1baa035c381039900ee0ed806b00760f741b7881080f310742618137028e1b7c46482a10b5a01e434688330316044c0fd805102ed00fe000803e8147016c278844d0ec9028627084e30b710276252831107c60572047c1cb119501fe1b883bd07b613ac033815c80f7130c20b86b680cf072c3bc406186e21f52023c4210fc500c615f828500c20a0a007c30d036a011c018800f0d4a02e202ec05d0505018607a81b080af061c0a94035851a1e12017c2bf04620a22010c4350041003e025800f01f206a405b829d067d00b62ca85ca804300d40da82288023183c04780210022085c0148056804302f43054011805a008426d808f017a085c317802703a61cc41b3814111f2098411c865b0256012c0178011016602c405b80e300d207041a18759064a0b9c32c4021811e085c04a8021039e049c01f805786ce1862010c6070466085c04783670c0e185c30c80070041013e07c80f3009501261b680ba804300040104015835a1b32004c0090be2020400a860706e6091c12281c30102130c186872d00e20dfc34a80a1013e0534159804f0d5d005600485f1000200242f8860b0092185c26f81d5002a130c02b84f30f4608d42cb85990b3615cc033861300c201be08f860480cf182c0e8808111c21d0c03486050142027c033801901dd018604084c3083a1fbc030810f0ec214f403481cb029901861ee81e9094a0efc2a1838b0665015e040860b09be112415f823d037206bc143860501b6027c05180690032007c470860d0c260694226844b0922119c0ac4049802a01240ff860a8093002400085f08013002430380950092182c11f8057043a18141088161007d015e04a8725007d012600a80090c0e086c01ec0fb04a100de4578764801300540048605006e00f430588ff009100f607d81b30bb208e40af86cc806f00243028095002a001c01b80fb013900de305800700431b2401f40098042065c09883af0012185c04a8007006e228427c803c806f0c3400a84c306ca063c0e2832305b20a3421c81450c260a3c14880368043002430b80150472) (ReplayFast.packedGroup 6 0x6415f82390a1a119c00a8490803706e415f845d00ae081c2484019800a185c00184df0c32094c02b4017800a185c00184f110be137c147861902c61832009c0070012005c002861706da09b4009861909be12f43bb8175115e016200bc0050c2e0db404e4013800a185c1b680030172004604e860c8013001c30380050006182c006803f0c32048c22e816503a200440f0800905b2004c13280a5045a08ac06b80d0802711840dd82ff00720bc4009817e8013001c303860b001a184c0028617000600fc30c841d03a200441b6805b019e00042f880090c12117409183550e1616e416a85950472169c2c285e7044211bc00b82a5003202bc35e827b0756207c3ae81f5029e17aa00cc1a1026a06340ab810302dd005e2dc855f098600042a9874501621af409a808e8023059422e8123030e083c00d819901a900360018160800f001c206841d0842184c00680110be100363068027000a185c001800100e2182c0198035057e03840d281c7037a183c029807b0c11001e001800701ce0374006810f0d41004622d800301ba001430b800f0022182c01480490c32061c02f4011800a185c007845b000609b40dc80830c32203407d82bc801b001430b800d0b76077400785f0801b000c06e84a9001a17c4396828d08b6052a006c0030386182408584a3000a185c00787b500ea182c0148619030e0242003c149000a185c30985bd000e17c400781dd03c6222c190800c801f002c47f400d800a185c25181d709e9001e03887210f6213bc3a84005800a0f4c2918619007e038c30540058c260494001c0050006182c00386170002021410f8606800b000c30580070c2e000400286090be2087c00440058006182c302800d000e185c00783af0d4e128c00281a10346148c11b86990c3215643f88180800b04dc20b815b0d4e20cc2b785650a9a072c46c800104f61c1c06180ed00460014044400f8006182c0038617047e148c30c400d8006182c0148619000e148c30b40078006182c00085f1097e001c0068233005205f430c826709ee13cc1b884a3014207740888605003218240e984d5042e05040088269009e005c022800e80330034001860b0466001c27984a303ba099c27b8371014222242bc8111023604043028567097e05f400085f101360cac00b80e500410036001860b000200342f840178006182c0148007097e183422381e706fe13dc27987c501960dc4270802c800f000c30580010be2001c119800d816a181a003c007001a02ec303400d800e000c30580010be212fc0ea84f50efa128c27184e106a60b8c2a180690012158447080730c12184c03181fb11b604dc30681930c09001e00386090006182c014861904c613541b68365000217c40c387a5018a146400c800c80130854303400789d60da41b880030c1600042f880070c0a00243768606801312fc0e182670d2e1d6c355400786d200a425f8417002e089c1b88369087616542f0807f080611ca001c4bf04da038c30b80030c0e001c26f801d0432083410d86050c1217c420b8017001211a400f802b09ea1f14113805500f100ae13680e30c2e000c003801d0c0e0834304821b0be20864302801708d2007c00484df09de08d42cc859d0b5200ac168826b089e0a3c03c402b8146150c309806100d2238200fc4df0f4613cc1b88369006d007600f801d01c6185c00384df0f7600f200fc01d01c6185c00384df0006181c2f8801f0c1200243d1802b0e4a184a015c4bf081e0ef429f841107b6019c03c831b02320724255401f849a00740718617000e137c3dd8030803b112400186070f36000c30381290372234a003c0070be2186400180f70c0d001e00f86190006181c0038609039e09643fa86ef0a4e0172003c0070c0a038c30b8619003a0db40018607036e1d9c034889508922352003c619000e007200fc619003a000c3038219041a086c3028609000e17c200ec1150006181c0dc80a70f1a05c4118400d83320b62001c00d0292038c30b81eb01b600742f88003004a08c2001c00d01c6185c0f5801d0be201c406d809f00ee06dc127817104aa18241a08695021e000c0bc401d81c6002c30b400d81c6185c00e801f001a17c446881ab01f6183c06d836d0d750036038801f01c6185c302800d03da036c04f807702d6136c29d860f10ba08c200fc0e30c2e0074302800d03aa182400b83af0a1207b406d800b044a21cc018401d8c0a0034071861704da186400f8609002e11d41d7846700820324124800b0be200740388686803f1c7c26a802b0181003611c824d075e1822001c003001617c422d86130076115423082d906aa11240ea82250c0a007c0184003807618240f6845b0c26002c2f88121008608c40b880ad0456003400184b11136186405580090c1a183c0de80d28087002c2f8814903da036c012403b83da115423082d906aa116c3098449001617c40dc85d10a7608c4025801f0c0a084c141848902d1007e20e803b0f61002e0f6840901e205c4127822f017e10240b8824f045e03ec0dc835f02e6186426f87bb089205ec00581788033064410581cd036a07041c0860d0c1e00a40f380d90c31001e02386190a4e001c22e81230e2d001e0dc86190a4e09b4003801f0032014200fc467026e0524157801f010e043406f8185025a124c174804d03c9)) (q (ReplayFast.packedGroup 3 0x9406d82bc8013001430b80070c0a06fc00180090432181c0f5827f046204cc0b8813c8013001430b80070c0a06fc0018117001212f426f84670266143411c802e80130afc24981ad0d9a00c2003c0070c0e002400686128013107400480070c0e001430b8003002600441b28015002e036c07d80fd01c217c412e860d0c32137c0364017800a185c15f81b90472095c30484c30f1a1b3430c81ad00d61dc200ac1b9057e000c00a860d01c20a1a00ac2bf083a001430b801900620a1c10d80db00da17c2008c00900260afc0028617000606e400a828701c2004200ac0030012004c20e81b9002e112400d8619097a) (ReplayFast.packedGroup 2 0x1430b8003000e181408b80090c1600042f8800b0c0e003c01480490c32061c0db80bd00ad002e00386050012182c00080848013000c0048619024611742938716801300242f880050c2e002c0084009800a185c0038605037e09b4004800d0023181c003806e801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1756603 : (runProg 6 (evenMask 217) (s1756603,get4 s1756603 0) p1756603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h44 h58 h60 h64 h66 h78 h81 h86 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R (R Z3966 u14 14) u78 78)
  have u39 := (R (R Z3969 u14 14) u78 78)
  have u103 := (R (R Z3970 u14 14) u78 78)
  have u42 := (R (R (R Z3971 u14 14) u78 78) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1756603 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1388,Z2641,Z3958⟩,⟨Z503,(R Z1653 u94 94),Z2850,Z503⟩,⟨(R u1 Z814 1),(R u120 Z2054 120),(R (R Z3210 u94 94) u122 122),(R u1 Z814 1)⟩,⟨(R u7 Z1135 7),Z2382,Z3503,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R Z1442 u124 124),(R u60 Z2667 60),Z3987⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2924 57),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u86 (R u66 Z902 66) 86),(R u42 Z2135 42),Z3293,(R u86 (R u66 Z902 66) 86)⟩,⟨Z1187,(R Z2432 u103 103),Z3610,Z1187⟩⟩,⟨⟨(R u7 Z314 7),Z1562,(R u37 Z2712 37),Z4038⟩,⟨Z705,(R (R Z1843 u44 44) u164 164),(R u60 (R u57 Z3002 57) 60),Z705⟩,⟨Z948,Z2221,Z3323,Z948⟩,⟨(R u120 Z1228 120),(R u57 Z2497 57),Z3689,(R u120 Z1228 120)⟩⟩,⟨⟨Z386,(R u93 Z1591 93),(R u120 (R u86 Z2795 86) 120),Z4108⟩,⟨Z768,(R u37 Z1910 37),(R u57 Z3110 57),Z768⟩,⟨Z1018,(R u101 Z2320 101),Z3417,Z1018⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2566 u58 58) u178 178),Z3820,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1392,Z2645,(R (R Z3963 u14 14) u78 78)⟩,⟨(R Z515 u3 3),Z1657,(R u120 Z2896 120),(R Z515 u3 3)⟩,⟨(R u1 Z825 1),(R Z2059 u103 103),Z3231,(R u1 Z825 1)⟩,⟨(R u7 Z1148 7),Z2392,Z3546,(R u7 Z1148 7)⟩⟩,⟨⟨(R u66 Z181 66),(R Z1446 u124 124),(R u120 Z2679 120),Z3994⟩,⟨Z584,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2928 57),Z584⟩,⟨(R u86 (R u66 Z907 66) 86),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3300,(R u86 (R u66 Z907 66) 86)⟩,⟨(R u86 Z1209 86),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635,(R u86 Z1209 86)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1577 u29 29),Z2753,Z4045⟩,⟨(R u7 Z722 7),Z1867,(R u57 Z3012 57),(R u7 Z722 7)⟩,⟨Z970,Z2258,Z3328,Z970⟩,⟨(R u57 Z1250 57),(R Z2511 u33 33),Z3746,(R u57 Z1250 57)⟩⟩,⟨⟨Z440,Z1597,Z2817,Z4141⟩,⟨Z778,(R u101 Z1934 101),Z3158,Z778⟩,⟨Z1022,(R u42 Z2335 42),Z3427,Z1022⟩,⟨(R Z1338 u122 122),(R Z2591 u122 122),Z3825,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1423,Z2650,(R (R Z3973 u14 14) u78 78)⟩,⟨Z538,(R u42 Z1729 42),(R u120 Z2909 120),Z538⟩,⟨Z866,(R u57 (R u42 Z2074 42) 57),(R (R Z3235 u64 64) u191 191),Z866⟩,⟨(R u71 Z1163 71),(R Z2406 u39 39),Z3555,(R u71 Z1163 71)⟩⟩,⟨⟨Z185,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u120 Z2686 120),Z4022⟩,⟨Z593,Z1819,(R u121 Z2938 121),Z593⟩,⟨Z919,(R (R Z2191 u44 44) u171 171),(R u120 Z3310 120),Z919⟩,⟨(R u120 Z1217 120),Z2483,Z3647,(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 Z340 7),(R u93 Z1582 93),(R (R Z2777 u22 22) u56 56),Z4071⟩,⟨(R u71 Z736 71),(R u37 Z1875 37),(R u121 Z3036 121),(R u71 Z736 71)⟩,⟨Z982,(R (R Z2273 u106 106) u124 124),Z3382,Z982⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z2537 u81 81) u97 97),Z3756,(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨(R u42 Z456 42),Z1609,(R (R Z2829 u39 39) u56 56),Z4148⟩,⟨Z790,Z1957,(R (R (R Z3179 u58 58) u64 64) u190 190),Z790⟩,⟨(R u93 (R u86 Z1051 86) 93),(R u42 Z2346 42),Z3472,(R u93 (R u86 Z1051 86) 93)⟩,⟨Z1353,Z2606,(R (R Z3939 u14 14) u78 78),Z1353⟩⟩⟩,⟨⟨⟨Z158,Z1431,Z2657,(R (R Z3979 u14 14) u78 78)⟩,⟨Z548,(R u66 Z1757 66),(R u57 Z2920 57),Z548⟩,⟨(R (R Z885 u2 2) u22 22),(R (R (R Z2112 u73 73) u97 97) u106 106),(R Z3260 u125 125),(R (R Z885 u2 2) u22 22)⟩,⟨(R u71 Z1172 71),Z2415,Z3602,(R u71 Z1172 71)⟩⟩,⟨⟨(R u86 Z289 86),Z1553,Z2700,Z4029⟩,⟨Z598,Z1831,(R (R (R u121 Z2945 121) u122 122) u125 125),Z598⟩,⟨Z928,Z2217,Z3319,Z928⟩,⟨(R u120 (R u86 Z1223 86) 120),Z2487,Z3665,(R u120 (R u86 Z1223 86) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z1586,(R u120 Z2790 120),Z4077⟩,⟨(R u71 Z751 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3040 121),(R u71 Z751 71)⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z2304 101),Z3388,(R (R Z994 u28 28) u148 148)⟩,⟨Z1296,Z2560,Z3811,Z1296⟩⟩,⟨⟨Z496,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2837 120),Z4157⟩,⟨Z802,Z2029,(R (R Z3205 u122 122) u125 125),Z802⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z2377 u78 78) u106 106),Z3491,(R (R u86 Z1124 86) u94 94)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z2618 u179 179),Z3945,(R (R Z1364 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z1389,Z2642,Z3959⟩,⟨Z509,(R Z1654 u94 94),(R Z2858 u103 103),Z509⟩,⟨(R u1 Z817 1),Z2055,Z3211,(R u1 Z817 1)⟩,⟨(R u7 Z1137 7),Z2385,Z3505,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R Z1443 u124 124),(R u120 Z2674 120),Z3991⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2925 57),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u86 Z903 86),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3294,(R u86 Z903 86)⟩,⟨Z1199,Z2435,Z3613,Z1199⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1563,(R u101 Z2729 101),Z4042⟩,⟨(R u7 Z710 7),(R (R Z1844 u44 44) u164 164),(R u60 (R u57 Z3003 57) 60),(R u7 Z710 7)⟩,⟨Z950,Z2222,Z3324,Z950⟩,⟨(R u57 Z1239 57),(R u57 Z2499 57),Z3690,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z389 1),(R u93 Z1592 93),(R u86 Z2797 86),Z4109⟩,⟨Z775,(R u37 Z1911 37),(R u57 Z3111 57),Z775⟩,⟨Z1019,(R Z2325 u125 125),Z3422,Z1019⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z3821,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1393,Z2646,(R (R Z3965 u14 14) u78 78)⟩,⟨(R Z519 u3 3),(R Z1658 u94 94),(R u120 Z2906 120),(R Z519 u3 3)⟩,⟨(R u1 Z827 1),Z2064,(R (R Z3232 u64 64) u191 191),(R u1 Z827 1)⟩,⟨(R u7 Z1149 7),Z2394,Z3548,(R u7 Z1149 7)⟩⟩,⟨⟨(R u66 Z182 66),(R (R (R u93 Z1495 93) u94 94) u125 125),(R u120 Z2680 120),Z3997⟩,⟨Z586,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R u57 Z2929 57) u58 58) u185 185),Z586⟩,⟨(R u86 Z908 86),Z2170,(R u120 Z3304 120),(R u86 Z908 86)⟩,⟨(R u86 Z1210 86),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641,(R u86 Z1210 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1579 u29 29),Z2758,Z4048⟩,⟨(R u7 Z723 7),Z1868,(R u57 Z3013 57),(R u7 Z723 7)⟩,⟨Z971,Z2267,Z3351,Z971⟩,⟨(R u57 Z1251 57),(R u121 Z2516 121),Z3752,(R u57 Z1251 57)⟩⟩,⟨⟨Z443,Z1598,Z2821,Z4142⟩,⟨(R Z779 u14 14),(R u101 Z1936 101),Z3166,(R Z779 u14 14)⟩,⟨Z1023,(R u42 Z2340 42),Z3430,Z1023⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z2592 u122 122),Z3854,(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1425,Z2651,(R (R Z3974 u14 14) u78 78)⟩,⟨(R (R Z541 u67 67) u73 73),(R (R Z1735 u2 2) u33 33),(R u120 Z2910 120),(R (R Z541 u67 67) u73 73)⟩,⟨Z868,(R u57 Z2076 57),(R (R Z3236 u64 64) u191 191),Z868⟩,⟨(R u71 Z1165 71),(R Z2408 u39 39),Z3598,(R u71 Z1165 71)⟩⟩,⟨⟨Z186,Z1513,Z2689,Z4026⟩,⟨Z594,Z1822,(R u121 Z2942 121),Z594⟩,⟨Z921,(R (R Z2193 u44 44) u171 171),(R Z3313 u124 124),Z921⟩,⟨(R u86 Z1219 86),Z2484,Z3651,(R u86 Z1219 86)⟩⟩,⟨⟨(R u7 Z341 7),(R u93 Z1583 93),(R u120 Z2781 120),Z4072⟩,⟨(R u71 Z739 71),(R u37 Z1876 37),(R u121 Z3037 121),(R u71 Z739 71)⟩,⟨Z989,(R (R Z2275 u106 106) u124 124),Z3384,Z989⟩,⟨(R u121 (R u93 Z1274 93) 121),Z2541,Z3757,(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z1614,(R (R Z2830 u39 39) u56 56),Z4151⟩,⟨Z791,Z2011,(R (R (R Z3180 u58 58) u64 64) u190 190),Z791⟩,⟨(R u93 (R u86 Z1058 86) 93),(R Z2353 u14 14),Z3473,(R u93 (R u86 Z1058 86) 93)⟩,⟨Z1358,Z2613,Z3940,Z1358⟩⟩⟩,⟨⟨⟨Z159,Z1432,(R u60 Z2661 60),Z3981⟩,⟨Z551,(R (R Z1759 u97 97) u106 106),(R u57 Z2921 57),Z551⟩,⟨(R (R Z887 u2 2) u22 22),(R u42 Z2122 42),(R Z3261 u125 125),(R (R Z887 u2 2) u22 22)⟩,⟨(R u71 Z1175 71),Z2418,Z3603,(R u71 Z1175 71)⟩⟩,⟨⟨(R u86 (R u66 Z292 66) 86),Z1558,(R u37 Z2703 37),Z4032⟩,⟨Z599,Z1837,Z2999,Z599⟩,⟨(R Z940 u3 3),Z2218,Z3320,(R Z940 u3 3)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z2488,Z3666,(R u120 (R u86 Z1224 86) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z1588,(R u120 (R u86 Z2792 86) 120),Z4078⟩,⟨Z758,(R u37 Z1906 37),(R u121 Z3041 121),Z758⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2311 101),Z3390,(R (R Z995 u28 28) u148 148)⟩,⟨Z1305,(R (R Z2562 u58 58) u178 178),Z3813,Z1305⟩⟩,⟨⟨Z497,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2839 120),Z4160⟩,⟨Z803,(R (R Z2034 u39 39) u56 56),(R (R (R Z3206 u94 94) u122 122) u125 125),Z803⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z2378 u78 78) u106 106),Z3495,(R (R u86 Z1126 86) u94 94)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z2619 u179 179),Z3952,(R (R Z1365 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1390,Z2643,(R (R Z3960 u14 14) u78 78)⟩,⟨Z512,(R Z1655 u94 94),(R u120 Z2887 120),Z512⟩,⟨(R u1 Z819 1),(R u120 Z2056 120),Z3226,(R u1 Z819 1)⟩,⟨(R u7 Z1139 7),Z2388,Z3524,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R Z1444 u124 124),Z2676,Z3992⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2926 57),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u66 Z904 66),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u120 Z3298 120),(R u66 Z904 66)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632,(R (R Z1205 u22 22) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z1571,(R u101 Z2745 101),Z4043⟩,⟨(R u7 Z713 7),Z1865,(R u57 Z3010 57),(R u7 Z713 7)⟩,⟨Z952,Z2254,Z3325,Z952⟩,⟨(R u57 Z1244 57),(R u57 Z2503 57),Z3696,(R u57 Z1244 57)⟩⟩,⟨⟨(R u1 Z401 1),(R u93 Z1594 93),(R u86 Z2799 86),Z4112⟩,⟨Z776,(R u37 Z1913 37),(R u57 Z3116 57),Z776⟩,⟨Z1020,Z2329,Z3424,Z1020⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z2588 u122 122),Z3823,(R (R Z1336 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1421,Z2647,(R (R Z3968 u14 14) u78 78)⟩,⟨Z525,Z1712,(R u120 Z2907 120),Z525⟩,⟨(R Z833 u145 145),(R u57 (R u42 Z2067 42) 57),(R (R Z3233 u64 64) u191 191),(R Z833 u145 145)⟩,⟨(R Z1151 u151 151),Z2401,Z3550,(R Z1151 u151 151)⟩⟩,⟨⟨(R u66 Z183 66),(R (R (R u93 Z1496 93) u94 94) u125 125),Z2683,Z4017⟩,⟨Z588,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2936 121),Z588⟩,⟨(R u86 (R u66 Z909 66) 86),Z2185,(R u120 Z3305 120),(R u86 (R u66 Z909 66) 86)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z2469,Z3644,(R u120 (R u86 Z1212 86) 120)⟩⟩,⟨⟨Z334,(R u93 Z1580 93),Z2770,Z4049⟩,⟨(R u7 Z725 7),Z1869,(R u57 Z3014 57),(R u7 Z725 7)⟩,⟨Z973,(R (R Z2270 u106 106) u124 124),Z3352,Z973⟩,⟨(R Z1256 u29 29),(R u121 Z2519 121),Z3753,(R Z1256 u29 29)⟩⟩,⟨⟨(R u42 Z444 42),Z1606,Z2824,Z4145⟩,⟨(R Z780 u14 14),(R u101 Z1939 101),Z3167,(R Z780 u14 14)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R u42 Z2341 42),Z3469,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z2593 u122 122),Z3866,(R (R Z1340 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1426,(R u60 Z2655 60),(R (R Z3975 u14 14) u78 78)⟩,⟨Z546,(R u66 Z1751 66),(R u120 Z2911 120),Z546⟩,⟨Z873,(R u57 Z2080 57),(R Z3258 u125 125),Z873⟩,⟨(R u71 Z1167 71),Z2411,Z3599,(R u71 Z1167 71)⟩⟩,⟨⟨Z187,(R (R (R Z1521 u14 14) u22 22) u29 29),(R u120 Z2692 120),Z4027⟩,⟨Z595,Z1825,(R u121 Z2943 121),Z595⟩,⟨Z922,(R (R Z2194 u44 44) u171 171),Z3317,Z922⟩,⟨(R u86 Z1220 86),Z2485,Z3661,(R u86 Z1220 86)⟩⟩,⟨⟨(R u7 Z342 7),Z1584,(R u120 (R u86 Z2783 86) 120),Z4073⟩,⟨(R u71 Z742 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3038 121),(R u71 Z742 71)⟩,⟨(R (R Z991 u28 28) u148 148),Z2276,Z3385,(R (R Z991 u28 28) u148 148)⟩,⟨Z1288,Z2547,Z3767,Z1288⟩⟩,⟨⟨(R u66 Z480 66),Z1620,(R u120 Z2833 120),Z4153⟩,⟨Z794,Z2022,(R (R (R Z3181 u58 58) u64 64) u190 190),Z794⟩,⟨(R u86 Z1109 86),Z2358,Z3488,(R u86 Z1109 86)⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z2615 u179 179),Z3942,(R (R Z1362 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z160,Z1434,(R u60 Z2662 60),Z3982⟩,⟨Z557,Z1765,(R u57 Z2922 57),Z557⟩,⟨(R (R Z889 u2 2) u22 22),(R u42 Z2124 42),(R Z3263 u125 125),(R (R Z889 u2 2) u22 22)⟩,⟨Z1177,Z2420,Z3604,Z1177⟩⟩,⟨⟨(R u7 Z304 7),Z1559,(R u37 Z2706 37),Z4033⟩,⟨(R u93 Z641 93),(R (R Z1839 u44 44) u164 164),(R u60 (R u57 Z3000 57) 60),(R u93 Z641 93)⟩,⟨(R Z942 u3 3),Z2219,Z3321,(R Z942 u3 3)⟩,⟨Z1225,(R u57 Z2490 57),Z3668,Z1225⟩⟩,⟨⟨(R u71 Z368 71),Z1589,(R u120 Z2793 120),Z4106⟩,⟨Z764,(R u37 Z1907 37),(R Z3050 u124 124),Z764⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z2313 101),Z3413,(R (R Z996 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z3814,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z499,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2841 120),Z4161⟩,⟨Z804,(R u120 Z2051 120),(R (R (R Z3207 u94 94) u122 122) u125 125),Z804⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z2380 u78 78) u106 106),Z3500,(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z2620 u179 179),Z3953,(R (R Z1366 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1391,Z2644,(R (R Z3962 u14 14) u78 78)⟩,⟨(R Z514 u3 3),(R Z1656 u94 94),(R u120 Z2894 120),(R Z514 u3 3)⟩,⟨(R u1 Z821 1),(R u120 Z2057 120),Z3227,(R u1 Z821 1)⟩,⟨(R u7 Z1146 7),Z2389,Z3545,(R u7 Z1146 7)⟩⟩,⟨⟨(R u66 Z179 66),(R Z1445 u124 124),Z2677,Z3993⟩,⟨Z575,Z1799,(R u57 Z2927 57),Z575⟩,⟨Z905,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u120 Z3299 120),Z905⟩,⟨(R (R Z1206 u22 22) u56 56),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633,(R (R Z1206 u22 22) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z1572,(R Z2748 u125 125),Z4044⟩,⟨(R u7 Z714 7),Z1866,(R u57 Z3011 57),(R u7 Z714 7)⟩,⟨(R (R Z966 u67 67) u81 81),Z2256,Z3327,(R (R Z966 u67 67) u81 81)⟩,⟨(R u57 Z1245 57),(R u57 Z2506 57),Z3742,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z410 u137 137),(R u93 Z1595 93),Z2806,Z4140⟩,⟨Z777,(R u101 Z1932 101),(R u57 Z3117 57),Z777⟩,⟨Z1021,(R u42 Z2330 42),Z3425,Z1021⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z2589 u122 122),Z3824,(R (R Z1337 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1422,(R u60 Z2649 60),(R (R Z3972 u14 14) u78 78)⟩,⟨Z529,(R u42 Z1726 42),(R u120 Z2908 120),Z529⟩,⟨Z864,(R u57 (R u42 Z2070 42) 57),(R (R Z3234 u64 64) u191 191),Z864⟩,⟨(R u71 Z1161 71),(R Z2404 u39 39),Z3551,(R u71 Z1161 71)⟩⟩,⟨⟨Z184,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u120 Z2685 120),Z4019⟩,⟨Z592,Z1818,(R u121 Z2937 121),Z592⟩,⟨Z917,Z2188,Z3306,Z917⟩,⟨Z1213,Z2474,Z3645,Z1213⟩⟩,⟨⟨(R u7 Z339 7),(R u93 Z1581 93),(R (R Z2776 u22 22) u56 56),Z4067⟩,⟨(R u71 Z733 71),Z1870,(R u57 Z3015 57),(R u71 Z733 71)⟩,⟨Z976,(R (R Z2272 u106 106) u124 124),Z3359,Z976⟩,⟨(R u121 Z1265 121),(R u121 Z2525 121),Z3754,(R u121 Z1265 121)⟩⟩,⟨⟨(R u42 Z450 42),Z1608,(R (R Z2827 u39 39) u56 56),Z4147⟩,⟨(R Z782 u14 14),(R u101 Z1940 101),Z3178,(R Z782 u14 14)⟩,⟨(R (R (R Z1048 u5 5) u22 22) u29 29),Z2343,Z3470,(R (R (R Z1048 u5 5) u22 22) u29 29)⟩,⟨Z1341,Z2594,Z3868,Z1341⟩⟩⟩,⟨⟨⟨Z141,Z1428,(R u60 Z2656 60),(R (R Z3978 u14 14) u78 78)⟩,⟨Z547,(R u66 Z1754 66),(R u57 Z2919 57),Z547⟩,⟨Z879,(R u121 Z2102 121),(R Z3259 u125 125),Z879⟩,⟨(R u71 Z1171 71),Z2414,Z3601,(R u71 Z1171 71)⟩⟩,⟨⟨(R u86 (R u66 Z285 66) 86),(R (R (R Z1525 u14 14) u22 22) u29 29),(R Z2697 u124 124),Z4028⟩,⟨Z597,Z1828,(R u121 Z2944 121),Z597⟩,⟨Z926,(R (R Z2195 u44 44) u171 171),Z3318,Z926⟩,⟨(R u120 (R u86 Z1221 86) 120),Z2486,Z3663,(R u120 (R u86 Z1221 86) 120)⟩⟩,⟨⟨(R u7 Z343 7),Z1585,(R u86 Z2788 86),Z4074⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),(R u121 Z3039 121),(R u71 Z746 71)⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z2278 37),Z3386,(R (R Z992 u28 28) u148 148)⟩,⟨Z1294,Z2551,Z3810,Z1294⟩⟩,⟨⟨Z493,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2834 120),Z4156⟩,⟨Z801,Z2026,(R (R (R Z3184 u58 58) u64 64) u190 190),Z801⟩,⟨(R (R u86 Z1123 86) u94 94),Z2369,Z3489,(R (R u86 Z1123 86) u94 94)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z2616 u179 179),Z3943,(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z161,Z1437,Z2663,Z3984⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1773,(R u57 Z2923 57),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u86 Z901 86),(R u42 Z2126 42),(R u120 Z3292 120),(R u86 Z901 86)⟩,⟨Z1182,Z2427,Z3608,Z1182⟩⟩,⟨⟨(R u7 Z305 7),Z1560,(R u37 Z2710 37),Z4035⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R (R Z1842 u44 44) u164 164),(R u60 (R u57 Z3001 57) 60),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,⟨(R Z943 u3 3),Z2220,Z3322,(R Z943 u3 3)⟩,⟨(R u120 Z1226 120),(R u57 Z2493 57),Z3670,(R u120 Z1226 120)⟩⟩,⟨⟨(R u71 Z370 71),(R u93 Z1590 93),(R u120 (R u86 Z2794 86) 120),Z4107⟩,⟨Z765,(R u37 Z1908 37),(R u57 Z3106 57),Z765⟩,⟨Z1017,(R u101 Z2317 101),Z3415,Z1017⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z3816,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z500,Z1638,Z2843,Z4167⟩,⟨(R Z808 u78 78),(R u120 Z2053 120),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z808 u78 78)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z2381 u78 78) u106 106),Z3501,(R (R u86 Z1128 86) u94 94)⟩,⟨Z1372,Z2633,Z3954,Z1372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1756603 ok1756603)
