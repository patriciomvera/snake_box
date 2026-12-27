import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2261710 : Store4 := (node (node (node (node (node (lf 286725) (lf 32438613270563) (lf 6107586587) (lf 3195211)) (node (lf 1695903) (lf 3959840803) (lf 1612349146651181094) (lf 3506557)) (node (lf 47832446984211) (lf 106115691372703) (lf 2056315) (lf 116558702215196)) (node (lf 35736342749209) (lf 6241787981) (lf 3244303) (lf 139650862661696))) (node (node (lf 2483200005) (lf 130303739076749) (lf 123709890977949) (lf 3359067)) (node (lf 1812127763) (lf 12148162724) (lf 9224444023324234498218) (lf 12214255623)) (node (lf 88520954912905) (lf 1441187619047604256) (lf 17114816699) (lf 11543560236)) (node (lf 106113677861009) (lf 778319) (lf 3490077) (lf 17047249022))) (node (node (lf 1368199) (lf 7449600047) (lf 69825364451415) (lf 3506533)) (node (lf 46732801122323) (lf 104465886920854) (lf 139104127639725) (lf 1106020)) (node (lf 10477894764999764770828) (lf 1630403) (lf 69827243663455) (lf 139650057355316)) (node (lf 8338730055520019054755) (lf 14295916691) (lf 3375413) (lf 14227898452))) (node (node (lf 95118293049477) (lf 11215908654132681342992) (lf 15101206689) (lf 3539313)) (node (lf 86321931657349) (lf 69823350956091) (lf 202317522370640) (lf 116558433779736)) (node (lf 4228112411) (lf 180325276221448) (lf 3285391) (lf 116560715481146)) (node (lf 11611185285) (lf 1540282755446259734) (lf 3277119) (lf 16912449638)))) (node (node (node (lf 1597573) (lf 10994736881380318601250) (lf 14832853147) (lf 3375445)) (node (lf 1140957193) (lf 12148170899) (lf 7315742763) (lf 3408255)) (node (lf 118209782210711) (lf 105015911309487) (lf 8389615675) (lf 10469818396)) (node (lf 10625473221738958618640) (lf 6241755149) (lf 3358995) (lf 14227767363))) (node (node (lf 10000343173) (lf 1062946280693907596) (lf 139103322218709) (lf 3162463)) (node (lf 10134659219) (lf 12148048020) (lf 7315742765) (lf 1105987)) (node (lf 32437539397651) (lf 1441187619047604256) (lf 68727732019293) (lf 102266661453876)) (node (lf 2617548835) (lf 1827023) (lf 3227941) (lf 14362992726))) (node (node (lf 1677860873) (lf 11745452199) (lf 12913288357382309134366) (lf 3424615)) (node (lf 29138736029701) (lf 11585104749883086422042) (lf 1957999) (lf 17046683655)) (node (lf 121506572230805) (lf 6778691653) (lf 1720444884831944766) (lf 13087719478)) (node (lf 55528894275619) (lf 8043744303020015894674) (lf 3506485) (lf 15034138710))) (node (node (lf 385041) (lf 12953460909) (lf 6778806307) (lf 3473779)) (node (lf 99516339626117) (lf 69823350956079) (lf 202317387923504) (lf 10201382936)) (node (lf 6375858207) (lf 876623) (lf 3449251) (lf 12483084346)) (node (lf 56628540137507) (lf 1843415) (lf 3375425) (lf 56628540137507)))) (node (node (node (lf 1597587) (lf 1053937981860438178) (lf 1810525) (lf 3490133)) (node (lf 3288604689) (lf 12550824099) (lf 109412288176133265261609002) (lf 3539327)) (node (lf 13745439023113) (lf 140200551866527) (lf 8255266875) (lf 100067101294636)) (node (lf 106113677910169) (lf 14832738501) (lf 3424537) (lf 1835075))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 139103053717709) (lf 3293535)) (node (lf 14161207443) (lf 1396149973036711974) (lf 7315693645) (lf 1695879)) (node (lf 102815008792731) (lf 12953567392) (lf 1711436586065690716) (lf 12080242740)) (node (lf 3422871587) (lf 663569) (lf 3309863) (lf 1695844))) (node (node (lf 684626317392527492) (lf 16040452263) (lf 140202699612375) (lf 3359083)) (node (lf 46731190509573) (lf 1126004372998078618) (lf 7449927727) (lf 98966247473176)) (node (lf 990879889489084556) (lf 116561924366530) (lf 140204511576254) (lf 117659958689846)) (node (lf 55528894275589) (lf 1531270608053633044) (lf 3424567) (lf 139652339056726))) (node (node (lf 9961593105864873607174) (lf 1466419) (lf 15772442787) (lf 3449251)) (node (lf 7822122132367603810436) (lf 69823216705583) (lf 811091) (lf 98966515908636)) (node (lf 14966595743) (lf 1925325) (lf 3547567) (lf 13087801408)) (node (lf 12282290339) (lf 1745049) (lf 3522881) (lf 12282290339)))) (node (node (node (lf 872488965) (lf 11068532859376786292748) (lf 51132995575837) (lf 3424599)) (node (lf 11879587985) (lf 169328347856916) (lf 16040943843) (lf 10470088732)) (node (lf 1261021641035644936) (lf 9371810785588751483038) (lf 16980599003) (lf 116559775957036)) (node (lf 123705863938201) (lf 15906480269) (lf 3195163) (lf 835651))) (node (node (lf 319495) (lf 4228243499) (lf 9298167940976811344076) (lf 3375461)) (node (lf 29138736029715) (lf 855784546461073558) (lf 68726792429645) (lf 14362402902)) (node (lf 981871590655615122) (lf 581699) (lf 16980590812) (lf 15033860148)) (node (lf 11476967587) (lf 6107603027) (lf 3391789) (lf 17046683727))) (node (node (lf 9887797112474236461060) (lf 4362477615) (lf 15101321437) (lf 3375473)) (node (lf 99516071190675) (lf 1564735) (lf 131407344681134) (lf 10201096216)) (node (lf 2214846491) (lf 5436399625) (lf 3187075) (lf 138550679928886)) (node (lf 11611185315) (lf 1761367) (lf 3359035) (lf 17047486590))) (node (node (lf 1695889) (lf 3557187603) (lf 1603336999258325028) (lf 3391869)) (node (lf 47830433718291) (lf 106115691405487) (lf 2056403) (lf 10469531676)) (node (lf 12819095703) (lf 1925315) (lf 3244301) (lf 15033958464)) (node (lf 1450149) (lf 6376104027) (lf 3424585) (lf 1450149))))) (node (node (node (node (lf 9518817198302440767492) (lf 58827831877675) (lf 104576584825608357357961242) (lf 3244363)) (node (lf 1695919) (lf 12282405043) (lf 1612345298024710182) (lf 3539325)) (node (lf 47832447049751) (lf 140200686117047) (lf 8523849851) (lf 117658213859356)) (node (lf 35736342732825) (lf 5436448781) (lf 3260687) (lf 1695811))) (node (node (lf 4630814725) (lf 792728653582860428) (lf 139103053766869) (lf 3490139)) (node (lf 5570224147) (lf 12148162708) (lf 1941613) (lf 12214919222)) (node (lf 720660063086346376) (lf 175926223028272) (lf 16846250171) (lf 138550008840236)) (node (lf 123708011454617) (lf 909391) (lf 3522845) (lf 14227767375))) (node (node (lf 1630343) (lf 11879702699) (lf 69825364418591) (lf 3539301)) (node (lf 15944596496389) (lf 1531963) (lf 139104127393965) (lf 835591)) (node (lf 10478164982626875818004) (lf 1728707) (lf 69826438225983) (lf 102266795671606)) (node (lf 1351717) (lf 14698602707) (lf 3391797) (lf 14227914836))) (node (node (lf 112711552966797) (lf 11879702701) (lf 1013431976714698912) (lf 3359091)) (node (lf 99516339658901) (lf 35738356211759) (lf 202317522370608) (lf 117657945423896)) (node (lf 6375596059) (lf 647245) (lf 3293443) (lf 117660227125306)) (node (lf 12148056197) (lf 14967038103) (lf 3309887) (lf 17046683750)))) (node (node (node (lf 1204359) (lf 102816082665643) (lf 14967070875) (lf 3391829)) (node (lf 5435957261) (lf 12550856883) (lf 8255299691) (lf 3441023)) (node (lf 7895918115861830975622) (lf 105015911309471) (lf 8523833451) (lf 138548935098396)) (node (lf 88521357631641) (lf 7315496973) (lf 3277079) (lf 14228676692))) (node (node (lf 10000375941) (lf 1062944631225090188) (lf 139103322218701) (lf 3211615)) (node (lf 10403094675) (lf 1499191) (lf 68726792478821) (lf 1597575)) (node (lf 50031738724379) (lf 175926222913568) (lf 1711436586065690716) (lf 105565196386356)) (node (lf 2885984291) (lf 1958095) (lf 3309861) (lf 1835087))) (node (node (lf 9731907717) (lf 12819226795) (lf 140202833862875) (lf 3457383)) (node (lf 46730922074117) (lf 105015911211163) (lf 7449960551) (lf 17046757502)) (node (lf 720662262378037388) (lf 5704818693) (lf 14093884496544365527102) (lf 12214460470)) (node (lf 29140078338053) (lf 1744981) (lf 3522869) (lf 14362116182))) (node (node (lf 647185) (lf 11879686289) (lf 7181492323) (lf 3506547)) (node (lf 117108525670533) (lf 69823350956063) (lf 1007715) (lf 138548666662936)) (node (lf 10805829787) (lf 876635) (lf 3482023) (lf 138550948364346)) (node (lf 56628540203047) (lf 1761433) (lf 3408193) (lf 56628540203047)))) (node (node (node (lf 1597603) (lf 1053944579064422562) (lf 68725718605909) (lf 3539285)) (node (lf 5436219409) (lf 12550824083) (lf 16040960235) (lf 10200743943)) (node (lf 18143619768329) (lf 140200551833775) (lf 8255135803) (lf 105564659515436)) (node (lf 123708011454623) (lf 15906480325) (lf 3490073) (lf 1835203))) (node (node (lf 1105927) (lf 4228259887) (lf 121510330736797) (lf 3318163)) (node (lf 14161240211) (lf 1396149973036711958) (lf 7315693613) (lf 14227767303)) (node (lf 102814874558611) (lf 106115624206496) (lf 208915598770268) (lf 13893009460)) (node (lf 6644097059) (lf 114912791199888) (lf 3195179) (lf 835663))) (node (node (lf 1155085) (lf 16040583343) (lf 140202699579551) (lf 3391851)) (node (lf 46732801187861) (lf 1126004372998013082) (lf 8523735087) (lf 100065759117336)) (node (lf 990878240020267148) (lf 6912925767) (lf 140203706269886) (lf 15033876534)) (node (lf 10773132750418740527108) (lf 12544200348022960848916) (lf 3473719) (lf 1835108))) (node (node (lf 1187975) (lf 3691421747) (lf 128658095751330) (lf 3187075)) (node (lf 7822230218758660702340) (lf 69823216705567) (lf 811059) (lf 100066027552796)) (node (lf 10671579287) (lf 1794255) (lf 3383707) (lf 13893107776)) (node (lf 12282355879) (lf 1843353) (lf 3547567) (lf 12282355879)))) (node (node (node (lf 2483101701) (lf 11068532859376786243596) (lf 68725718556701) (lf 3473751)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 16846282987) (lf 11543830572)) (node (lf 1261025489527685128) (lf 9371810785588483047582) (lf 16980598971) (lf 117659287601196)) (node (lf 106113677893777) (lf 1695823) (lf 3244315) (lf 1597542))) (node (node (lf 581639) (lf 7449468971) (lf 8265136760400524181660) (lf 3391845)) (node (lf 46730922074131) (lf 104465887019174) (lf 68726792429613) (lf 1835015)) (node (lf 981886983952621714) (lf 680003) (lf 139105000063196) (lf 12080414772)) (node (lf 15235063971) (lf 5704933395) (lf 3457325) (lf 17047347326))) (node (node (lf 9887797121270329483268) (lf 4362477613) (lf 15101321425) (lf 3408241)) (node (lf 99516339626131) (lf 35738356244535) (lf 7449976913) (lf 13087473688)) (node (lf 2214846487) (lf 180325276237892) (lf 3195139) (lf 139650191573046)) (node (lf 12148056227) (lf 1540282755446358086) (lf 3391803) (lf 835684))) (node (node (lf 1302663) (lf 3959873587) (lf 1603340847750348836) (lf 3416479)) (node (lf 30238650343447) (lf 106115691405471) (lf 2056371) (lf 13087506460)) (node (lf 14966579351) (lf 1925339) (lf 3326221) (lf 12885721152)) (node (lf 96768164659336) (lf 8255152219) (lf 3457353) (lf 96768164659336))))) (node (node (node (node (lf 1106053) (lf 10994520702001000833058) (lf 14967087323) (lf 3260747)) (node (lf 927837191354318982) (lf 12550840499) (lf 1612349146650951718) (lf 3359103)) (node (lf 84023517546408279781031942) (lf 140200686117039) (lf 8389615723) (lf 15033663516)) (node (lf 35736342732817) (lf 6241755205) (lf 3293455) (lf 1597519))) (node (node (lf 78582687194285503361908741) (lf 1062946280693907620) (lf 121510733455517) (lf 3244381)) (node (lf 5570256915) (lf 99517749035156) (lf 7315742821) (lf 12483354682)) (node (lf 1269787) (lf 175926223028256) (lf 16846119099) (lf 139649520484396)) (node (lf 123708011454609) (lf 1712335) (lf 3178785) (lf 14228774996))) (node (node (lf 1122313) (lf 12819243183) (lf 12913148743045081579550) (lf 3359079)) (node (lf 29139004497941) (lf 11585104751532957909034) (lf 138554371817676) (lf 1106022)) (node (lf 10478164982626875768844) (lf 1859779) (lf 1720444884832075870) (lf 105565330604086)) (node (lf 29140078338083) (lf 14430134419) (lf 3424565) (lf 138552693194836))) (node (node (lf 918820095555379332) (lf 106114751783085) (lf 6913040483) (lf 3391859)) (node (lf 99516071190661) (lf 35738356211743) (lf 1657385143260282928) (lf 15033630744)) (node (lf 4228112407) (lf 745549) (lf 3350935) (lf 15033909306)) (node (lf 99517413499013) (lf 999917328870719638) (lf 3326271) (lf 139654889193596)))) (node (node (node (lf 1335431) (lf 102815948431523) (lf 14698569883) (lf 3424597)) (node (lf 2214731785) (lf 12282388643) (lf 7449960491) (lf 3473791)) (node (lf 1253401) (lf 140200551866551) (lf 8523833435) (lf 139648446742556)) (node (lf 106113677910173) (lf 14832771277) (lf 3375385) (lf 14362001475))) (node (node (lf 11074117765) (lf 1062946280693858444) (lf 123709890863261) (lf 3244383)) (node (lf 14161191059) (lf 30239992635415) (lf 68726792478765) (lf 1695751)) (node (lf 10404368998033204142098) (lf 106115624206496) (lf 208915598884972) (lf 12080144436)) (node (lf 6644080675) (lf 1712209) (lf 3211559) (lf 1835215))) (node (node (lf 10268778629) (lf 16040452267) (lf 140202833862871) (lf 3506535)) (node (lf 46732801155093) (lf 855786745484361882) (lf 8523735147) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 6778560517) (lf 140204511707358) (lf 13893025846)) (node (lf 55528894341157) (lf 1531274456545771588) (lf 3359031) (lf 14362132566))) (node (node (lf 647199) (lf 106114751766673) (lf 6913024035) (lf 3539315)) (node (lf 117110136348821) (lf 34638576148511) (lf 1007699) (lf 139648178307096)) (node (lf 10805829783) (lf 12175328519692063703106) (lf 3514795) (lf 139650460008506)) (node (lf 10846928735012479320070) (lf 1843413) (lf 3440961) (lf 10846928735012479320070)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 51133398294557) (lf 3359063)) (node (lf 10805715085) (lf 1482805) (lf 15906726115) (lf 10201653272)) (node (lf 18143619751945) (lf 140200551833759) (lf 17114833147) (lf 13087637548)) (node (lf 88521223381137) (lf 15906611405) (lf 3522841) (lf 819267))) (node (node (lf 73735) (lf 7449485359) (lf 139103053717661) (lf 3342687)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 8389501005) (lf 14228185172)) (node (lf 120409073885339) (lf 12953452704) (lf 139105000063196) (lf 116560312827956)) (node (lf 6644129827) (lf 1728595) (lf 3309867) (lf 1695846))) (node (node (lf 24740957921293) (lf 1450033) (lf 8265145767599913156766) (lf 3441003)) (node (lf 46732801122309) (lf 1126002723126591642) (lf 69826438324327) (lf 102264782405656)) (node (lf 990879889489035404) (lf 113263053914246) (lf 1148555359906676926) (lf 12214632502)) (node (lf 10773348923200854310916) (lf 1531274456545656852) (lf 3506487) (lf 1835110))) (node (node (lf 1302673) (lf 3959857203) (lf 1603340847750594628) (lf 3219847)) (node (lf 1237015) (lf 96114251522628260181950494) (lf 679987) (lf 102265050841116)) (node (lf 12819095707) (lf 1925327) (lf 3178765) (lf 116561118134336)) (node (lf 819750800901554310) (lf 123159665344664) (lf 3375433) (lf 819750800901554310)))) (node (node (node (lf 4630585349) (lf 97318390292645) (lf 12839492372788972978204) (lf 3490135)) (node (lf 1543675923) (lf 1387137825643986964) (lf 16040943787) (lf 12080021511)) (node (lf 1261025489527668744) (lf 1581121) (lf 17114816747) (lf 15033794604)) (node (lf 123705863938193) (lf 663631) (lf 3277083) (lf 16913031292))) (node (node (lf 1122439) (lf 4228243495) (lf 9298154428528259072156) (lf 3424613)) (node (lf 29139004465171) (lf 104465887019158) (lf 59930162339885) (lf 1835143)) (node (lf 1286173) (lf 811075) (lf 16980476124) (lf 12080431156)) (node (lf 11476983971) (lf 6107619411) (lf 3522861) (lf 117661971955796))) (node (node (lf 95118293082253) (lf 3288702993) (lf 15101321377) (lf 3457393)) (node (lf 117108525670547) (lf 35738356244527) (lf 7449747505) (lf 10201194520)) (node (lf 4228128799) (lf 180324605132808) (lf 3227907) (lf 13087752250)) (node (lf 99517413499043) (lf 1540282755446358038) (lf 3440955) (lf 16912449636))) (node (node (lf 1433735) (lf 3691405347) (lf 61029808365607) (lf 3441021)) (node (lf 47830836387863) (lf 140200686117051) (lf 1728691) (lf 10469629980)) (node (lf 1318945) (lf 1053962173398220994) (lf 3162383) (lf 12885737536)) (node (lf 1400875) (lf 6241869851) (lf 3490121) (lf 1400875))))) (node (node (node (node (lf 1335429) (lf 10994736874783114616866) (lf 16846135515) (lf 3342667)) (node (lf 1187857) (lf 12148170915) (lf 1925227) (lf 3383707)) (node (lf 118207768879251) (lf 140200686117023) (lf 8389615707) (lf 10469802012)) (node (lf 35736342700049) (lf 5167947789) (lf 3326223) (lf 1695939))) (node (node (lf 9463472261) (lf 8707655931444491223180) (lf 139103053766813) (lf 3277149)) (node (lf 82814444134824463330082835) (lf 99517749035156) (lf 8389501035) (lf 12886007872)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 2072701) (lf 100067638165556)) (node (lf 8265006124671624741008) (lf 1695943) (lf 3178789) (lf 14362001487))) (node (node (lf 1677795333) (lf 16040468655) (lf 12913288357382577569822) (lf 3408231)) (node (lf 46731190542357) (lf 11585104751532957909018) (lf 130307833036972) (lf 16912539772)) (node (lf 88521223397517) (lf 6778626117) (lf 1720444884832075838) (lf 12214362166)) (node (lf 55528357404707) (lf 14698569875) (lf 3473717) (lf 139652204838996))) (node (node (lf 253969) (lf 12953460911) (lf 7181475939) (lf 3424627)) (node (lf 117110136316053) (lf 69823350956087) (lf 1657385143260282928) (lf 10201366552)) (node (lf 6375596055) (lf 745551) (lf 3416479) (lf 12483067962)) (node (lf 1368103) (lf 1761493) (lf 3350935) (lf 1368103)))) (node (node (node (lf 1335443) (lf 129205167038635) (lf 9224371956933029675162) (lf 3473749)) (node (lf 3288473609) (lf 12282388627) (lf 7181459499) (lf 3506559)) (node (lf 18143619768341) (lf 140200551866543) (lf 8523833403) (lf 98967589650476)) (node (lf 123705863954589) (lf 15906513101) (lf 3408153) (lf 14362894422))) (node (node (lf 11074183301) (lf 1433647) (lf 139103322218653) (lf 3277151)) (node (lf 10403111059) (lf 34638307581975) (lf 8389501029) (lf 1105999)) (node (lf 10404369013426501148690) (lf 12953567408) (lf 208915598884956) (lf 13087703092)) (node (lf 2886000675) (lf 663629) (lf 3227943) (lf 819279))) (node (node (lf 10268844169) (lf 12819226791) (lf 140202833862815) (lf 3539303)) (node (lf 29139004465157) (lf 1126004372998078634) (lf 8523735143) (lf 94568200896536)) (node (lf 990879889489084564) (lf 55531042086981) (lf 140204511707326) (lf 116560447045686)) (node (lf 55528357404677) (lf 1531274456545771540) (lf 3408183) (lf 138552827412566))) (node (node (lf 647215) (lf 12953460881) (lf 7181459491) (lf 3252619)) (node (lf 117110136283269) (lf 69823216705591) (lf 1007667) (lf 94568469331996)) (node (lf 12819112095) (lf 1695949) (lf 3522821) (lf 12885450816)) (node (lf 10847144907794593103878) (lf 15101239449) (lf 3473729) (lf 10847144907794593103878)))) (node (node (node (lf 1089541) (lf 11068532859376786292772) (lf 68725718556749) (lf 3408215)) (node (lf 10805715081) (lf 169328347856932) (lf 15906726059) (lf 10469212167)) (node (lf 1261025489527685140) (lf 7084410014100092207262) (lf 16980599019) (lf 13892943916)) (node (lf 106113677893785) (lf 14832738445) (lf 3162395) (lf 1597540))) (node (node (lf 188423) (lf 3154468903) (lf 139103053652125) (lf 3514795)) (node (lf 1220629) (lf 11437260579116744491030) (lf 8389500973) (lf 14362001415)) (node (lf 120409073868947) (lf 565315) (lf 16980590828) (lf 117659824472116)) (node (lf 11208532131) (lf 5839167571) (lf 3326251) (lf 16913129596))) (node (node (lf 24740957888517) (lf 35737416622125) (lf 9371954918371161129118) (lf 3285391)) (node (lf 86321931657363) (lf 9224227823600260169882) (lf 140203773485231) (lf 105563317338136)) (node (lf 1302559) (lf 5436399685) (lf 3162371) (lf 12214648886)) (node (lf 10773348927598900822020) (lf 14832803989) (lf 3522871) (lf 16913268860))) (node (node (lf 1433745) (lf 3557187619) (lf 1603340847750594596) (lf 3375485)) (node (lf 30238247673875) (lf 106115691405495) (lf 1666398938913718322) (lf 105563585773596)) (node (lf 14966579355) (lf 1794243) (lf 3195149) (lf 117660629778496)) (node (lf 1368229) (lf 1794139) (lf 3408201) (lf 1368229)))) (node (node (node (lf 2483134469) (lf 130303739125901) (lf 139103322218715) (lf 3539287)) (node (lf 1812111379) (lf 169328347742228) (lf 15772442795) (lf 12080701492)) (node (lf 10805780631) (lf 35738356162593) (lf 17114816731) (lf 11543543852)) (node (lf 123708011454621) (lf 647239) (lf 3391773) (lf 17046683715))) (node (node (lf 1237127) (lf 7449468967) (lf 1826911) (lf 3457381)) (node (lf 46731190509587) (lf 100617260679318) (lf 68726792233005) (lf 819207)) (node (lf 18143888187405) (lf 1614019) (lf 2089087) (lf 138550545711156)) (node (lf 15235113123) (lf 5839151123) (lf 3178801) (lf 15034122324))) (node (node (lf 112711552868493) (lf 4362477585) (lf 15101304993) (lf 3482023)) (node (lf 117110136283283) (lf 35738356244511) (lf 7315529777) (lf 13892780056)) (node (lf 6375612447) (lf 180325276237832) (lf 3252619) (lf 13893058618)) (node (lf 12148121765) (lf 1540278906820018198) (lf 3522875) (lf 17046683748))) (node (node (lf 1433759) (lf 3691405331) (lf 1612349146651181126) (lf 3473789)) (node (lf 47832447000599) (lf 106115691372719) (lf 137454121795762) (lf 13892812828)) (node (lf 35736342749213) (lf 1679437) (lf 3211535) (lf 138551351017536)) (node (lf 32438747504683) (lf 6376087579) (lf 3162443) (lf 32438747504683))))))
set_option maxRecDepth 524288 in
private def p2261710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c22088588caf01c42be86730b49160e06988ca85a7195c2c142cd85a613ec1664945880e1024168494380ba052a4a0c1a5066924fe281852e927b0edc1e745c58a06171217fc30105fe021249dc26f10d9126e2a985510756126c26c487386260c54042443d86e210f2308c61110e614ca49cc3b707bd24de1bd84389197171414c46a58d4a02122e2c5c5119614ba49ac49d042124ce0ec820d044524c62818548925f01740ca81548aaf19cc2ab8002925b03d41ef492b8c2a17d2090c269065d025e04b802902420142494c6450ced249e1db89258532248e41983ce8c0f181c1b6492182362044195491b823a164e48d8592923f09cc48ec0cd0531246e31b85c9053113f627e82a692330a0c15249178c7e11da48ac3b706920f4443a8474922711ac23687f692230b6c13d8321102a2402487c4ed079d243607d80f7101d242e0f382be91330d2444c4909879e184431b86810a5d241e27a83ce920b14c445d83ce920714b442584e8920303fc15945bf86a6120a0f8c1f110ad099613682650109098613085bf00e1220629684750c7f220431f48ff90e6164a2cac4af0a59164633885908ae315c42ca48fd8a2a1f642b583ed0f8d23ee2f583248aff15fc038485581fe215247cc5e9064923ce1a988e988ca11fa3f8c0ed054504ee0bb813a8ae715cc07f87f08b9b060c06385cc906f130c474438d871e0e3429e456b8a2a15ac3ef46038c060db23fec1830649182e27d82a08adb20dc305456b8ada145427d87fd05460a8405b81c30ad5226623284748ffb14543dd87a10ffa1f622b5c349094611ec31f856b0c1e23e22b6c5150e821e843dd88990ada128c26188f30fbe1c942e381cd0ad618fc3f5c34908f515b628a85170f421eec3a0856d01a61c343f5853c8adb145428d876d0e8209d414c85c90ada18443ef88f98fb20fa43e888f78692219a47ac11701ea0af2479c51b0a2a1db413a87a10f76226426187df10521c92478c0cd07a123be0cb853d11db0e640aa48eb898614f2302c1f1057515861b685610c0923a6031822c91cf18dc2c948e5857e0aec07a82d9022e0c84408c8110b21238e107822a91c30a0c15f47fd8a7a14dc28b87fc91bf096c25b850905b614b440c832291bb00dc01c82b491b711dc275852c907713bc41d48d9819a0a7a30ac6870c29235e14582f705a104e605584090271178603882f50b06195c2f048d582e2234e04c808491a305f419248cf85ce0c8a41ac8350bb117fe04c8247010915662ac85ff06d92336281852c919719c433e48c9811e023419448c7876e0f72462c0cd053213d41e848c388ca1202460c50f058922fe2778548917b202c14b4199832e06643bc48bb8cfa1836338860c91730bbc15948b789de14ba45ac8ad010a22ce098830b05a122b610588ac91630ee420983d2915f133c27046018c020db2456c309059d16862b685a091570a0c15145678ace182c1e848a9861e0c4404248a7889a1542452c2ef0f01228e10682d48acb1594303487785f221da448c16b05a20b540b788909143098c042489f861a0af244ec1f306120ae244dc0db0545226628b851906f9225e4228676912b0c141838084912720cc1e8489184960212447c1dd0541167e33d859e911b0c5415e488b8a2a14d2426c29f0b8721342e142d78a420b5a426c5671099222628184bb0a59205e40b8482910f106c442c5090a5d220e40b84789103197c33f487f83e20a3415f487d84e60a6a437c86f0c7d21ee405847890f30a0c150487785f6021243ac63f0cbe183a439c6370d0121c6122816f010921be14e856b0b8d168e2b885a28b77197c2dd486d84ce0212435c65b0c7719ec31d486983b60a82433c3b707a1219620d85328b3319d42cc45b98cf616e2431c28901b20a8a40dc81b0c75218613481df03f5217e3f785ea8b6719d42d9485d850a0a823c5c78b0029216e35a87a5010918f6338863c8ebb1d74352801488fb11f42a3483b90760c8a2e6c2b3022e1734343858c90b301c41b6857f0cea180242bc2bb057e05e40854855864a20541594853886a14e2428c5150a6d213e40c832a909b17ac195484b8cf2196a424c8450cb1211e14480df054520ee2a3868590761a122ebc5710bad211634386848c931924338868a90870a0c15e48418a3613fa41fc68b0ba319c42e8483d8d161866338861890771a1c2f445cb8ae2172a41cc5c3106f19ec2c7466389ee14bc33188358d0e19da419c8210b9120c620d852e905f198c27b482d876e106c1e7482b80ba08b22c3c0710aca161a414c1cd052d209e0c981a50109209613a85310532208e2b4867c904315b4308481f84ea0a6240ec8190649206e33d85ea903317ac33cc67b0cf1205e31c86458d0e191240ac5e910271a1c2e641bb837611ca408c6710bd9203e00180710ab619d42bf455f800615762af855c901b11dc405c5c71013197c31f480784ea0a5a402c273052d200e13982989003184c19085f18ae217c23ffc67b0c151ff620f842b06f91fee03a8077062d1fe605b82a68fef000c1b6855d0cde180a21ec37b08791fd62f68273052e15a62b485c48fe7142429647f18b9a0aca3f7c67b0b8516fe2be86730b7d06760ef82a0831f06740c7808486f30de400a47ed81fe0f7a3f5c427086e0df23f4c1eb09a212023f3c25b0645) (ReplayFast.packedGroup 6 0x13824e3c3b90826271c29749d58c3a17524e9c7d507d21f324e8c6ef1022179a4e2c70901d227124e7c6f301d219aa4e6c5f90cf925761418879054600bc0ee895c93970bfc19849c98c1a18f423d8475038613c415480b707a1271e33e860d079926c63d589b0938b1c2406d865c938709b441549c187760f424dfc331066a09b444a415985be056419249bd81d2036c332415982b20b1a176c27b01f60bb24ddc4f1090526e606d80e9074d26de30184690abd26d6177854693670ee41e649b18d761e4442c49af830e0caa4d6c303057926ae38280db01d200524d4c417096a14aa4d3c2890cd5269646e86a0934725dc4c9885893431ebc3ca86bf10b112c60c38974894b061c2b142ed85da0aca1a7c4a5069e12c4300499f887e15222abc7a50aad1e5e28c85170dbe00243cb49418a2e14644a046738ce61c4a4cec6ab0c051e5e36f85170a321e5a4cdc3f9079e26661c28560868b0d0c1a284fe932f18041c2c3cf070a0f422b0c5610c4e10724cac55b0b59100e1dc812b082a0fe4201499386760cdc1e8499183020b7c192498f8302059c08b43f987720fe41e7498d819a207a4c5c15d02be15222a2c3a3074215124c4c33b067a16da4c3c50f05e2134c2a3434f894a11ec1a78600930b07941544979819a25e24c1c2e112b526060d782c892ff133c2a244a5894a119c23b497d9092138a2abc0090aad1ff617087fc92f70cd4198830104c9226e3b9889a92f3207c17089728f2700243c94977806e00d408c49758b86207a4b9c85f064925c617482eb0ac525be31d85f692db183c404847892d7190c23c49418e6625024b4c2bb057e05e44b3c0a9021525960c1870492c71d340098009002219aa4b0c6150b19257e43584e292bb036c33440b1816213fa4adc50f12ad20f62a2883d07b5256612384568d0b143c17083230d0a255e267854692a31194241475d80121d724a4c3bb01ee029a3c7c7a50f3a1e3a3cdc0090f35250600980110012199a44dc0130022002433446738a72146429e84c309821dcc3ce80130ce5224625987ea90230a2444d448d891a1e8600185b5040d1e7629c853d0a2e146426180088f37004400985e68f2f004c008866c8ebb004c008875c8f27004c00886548f1f14e429e85170a32130c2abc0130aad1e2e480895305b210fc2a8478783fe203a3c2c81102391dc602e82228e931f4c0e4872f8f221eac35d880e8c6b096425388588b0f161c31a42b984d6098c15c471584d20cb237dc20d0aca004a36dc29312920042363c2730cea0a6435ac7ef0b9d1ac6292840e85af0a2c18682d686ef0a4c14883768d5709dc13c855e8d33148416746878096026a09bc1370cf70a4416a467584e60aca09bc52506ee04dc14982d4826f04dc1bb45a78f4a083410780090aaf004433241d58aae157c2d3860309720752339c0110cd119c603d8890802b1af400a466f8d8e19ba336c6950cd919ae351866a8cd31a9c33446678d3e199a332c6b50f15197e35c86648cbb1b1432f46558d32197231bc6c10ca918ce36586368bcf1a6c319437d8d620df21d3c6af0bcd0d061d383408c631ac4318437d8d560df2009c01306f90026004837c802300441be40158f260052337c79d002919b636d80148cd71d2400a46698ee20052333c72f002919963c780148cbf1e6c00a465d8df6005232ac797002918de3d080148c671c5400a46318f0e00522f3c78500290dde1bb801486870d0c00a4345868a00522f2c5e70bc915ee2f3857a80e318cc03840038c66000a314c6330c6116be33785ae8b5319bc2d446018cea18022adc6750ab515de33a85768adf19cc2b745978ce6165a2f9c6730c5100962f980248b7b17cc2de46218ce218822fcc6710bf1162633d85888b0319ec2c045db8cf6176a2bec6370af9187631b861c8bfb18dc2fe46538cbe1972325c65f0c9517ee32f85fa8b0b1a1c2c244038d0e100a053c687014d13de33484f68ca319ac27b46238cda13da310c66709ed162633284f68923195424845858ca212422c0c6530921100e31084028afb188c20140a78b12029a038c58500e115be2be80708ac7160403840258ade0092001c5630005243601b890c916b0a2c45a493584da2502489c33d122522460408890911b0c5444648ef886e23ba471c28b0579235626088e2915b0a2c456489d8516227245cc27b117107b601c81ec83df00e40f7444587421112223c3a1088d11261d08448820b00dc082488f861a25422ffc3ab0bfd13661d488d488e70a1c4474051807a01421d9c3a50765042e01f810a88af0eac26c41f5808207d21e4c3a908ad0d461a183c8867f0cfc1a841bb868a06ea22ac34508e50d561d4845486830d041aa4149849a24d204bc03d012d04e60a4813892ab133c4614953876e03fc1ee42d385a601c22c1c41b0b05254629085548ab7156c00148a18cfa0b1429681fd09460892438c885024a1a0c16385df8be6177a2ecc6870bb1026604c8870905f09ac45045b78d0e20ba2cdc20d059d159629182ce8abb04b4001855d0b350db61b685650b6d042608482bc911b113c44684fb0aa1101e20384050aa1241e4838298929f14bc411829e929b126c2a881f309f60aea15cc6a5010a0a2c15c46a58ebe1a924a5c28b1293148c10782ce857300fc02082b8928f148c249854e9197)) (q (ReplayFast.packedGroup 6 0xd024e3c25f1469266e1d0899a937b0cdc554494986f627f2465c3a3146103f601b80fc907b0e8446544038a26100a286c50d1079003e00789f6901f0cec40746fb85221bea0f8c00d03e11e6e28389c684ff09fc4a4467180ea19c2076c0ed13791d7638b879a86831d7c3ae404380860d02564c155029e0184099863295771eec0048aba958f24042eb86229403106c5004ac588ca0edc1a98349090628ee51d83d0943309cc2e0829886b70d4c31c86410c2a28642fe83df09960d6c1d7880e9587083c16a4ac185b61b1a55fc4c10a6d1fb627687ec957b0d340e8847895771eec00980110c652ae6408886914f218ca55bc2f905aa06e41084a1986a618543228a1907bd2ad60668a548f1f1e3c38c4ab385ee146c55948579526215a184c28b03e60c2415d4ab38516235c05782bc956310dc29e4aaf839a12cc23b4aad865e0cc4133818c912f225c4ad41f1801e07c2555c13302a516fe23285be95530d1c1a687f6954f11941a48a45153211e20bcc2bf02f20aea552c70701d229ea54aca95123119461ef861d0ca11246265820309212a8e19a832f060a0632550c3b70836031c4824a9f8a2a15442a6825308ae124c29b4a9d88ba116c04d4a9b893605ec4b34a998c3a1902437c4b3039a21bc23b4a97818e136a514c35301fe28a423f44fd851e042a14ec1cd05390f061e084fd03b6078c1a14a9583860a32549c03f00820afa548c28901b60a92547c1f306260aea546c9f507bd193625784650906191c32686790c3a14b427683de851b12bc4ec8a6683e30a340f84605851a18124ddc9bb07bd05ce25b88cc815f02bc0b94a8b85761914544c1e711852a1e28184af12f92a062678a80950b204453c886900292a0e4088a790cbe21a6143886894f303a453c4a81895e277a308c0c7083618441e74a7f838611dc3e94a7d818e106c4844a7b8c6e036c3834a778a36267a4e7c6f3102229dc143866b139e29e60f182a894ef1bcc40882a10546076c4e74a758eee096c38d4a738eea096c38c4a718efa096c3904a6f8ef6096c38f463f895e18fc5334a6d927a1f22535c615118d29a617b832e94cf12bc23bc46508ed29961d583a90a990ade13d82ef056d24a626789291185298e169859d10b204b428882c682e705cc0854a618192011c08e444b8896147c2a84a5f81a60314370499f850a0b423c9c6ff0f25234e0b588d2881f0ed4276899f081d0706125824f03812976487852a89571414255852c94b70f442788474936f119c4db4a59839a12ec14b8a5789de14b211ac2350462120252ac34907a102f60e481d10d56156c05e829894a707242af418d8336063404249fd880a101c4fe854c94a309a44df81df05420aa41978287012e0c140fa81fa92e704440898973053112b628284ad0a5913661378267112a0cc426c849a949f12bc466463f8c7e2332526c677119918d612f84b50c69292e1a983e0949303fc2b885d70236057448045d381fe0d4c52483df09ea13c415a85d30905292630f861b0bae192c15a84f30905291e27a83de948b03fc1a9893894871a2431d8474948302ec065855a947f104c42c497d92ae133c4be496f88ea25bc1ad4a3d896a14ca51dc64b0c1d28e632289dd887e27724e5c29f052e032435547638afe158c2ad86ab01720a6236ac6d50ec20fb43b246d58ece28e44e5876b095e1d8c36a87649247033449186830cfa172c30689069247033445b852f123a13b44914a3987d21d9241ec3bd0882133c1a9883c946f0ba417588589467129c5194a3584b218d442c8a338a0a14b2518c4d3099a2162517c677108a255a481c4af120528b64ab84af112e2332494c929119928ae1a9835e91d3133c47448f3899e23ca514c9f507c1289e4ab84eb08fd28962b7857500b1288e12f832a943717c4191490b84e2242a285c50b143528861db83da943f0d6c23f85f58c8a17d250ec2e904b20ca250dc50d10b12866278847e942f03142c9c593022d205640a8674942b12cc2714a138c86172c14f49fd860a115a4e5c9fd0ec921b650889cb05fe0634436832e9423066c507c26f066928361db83cf14170f6c504c7ff0c2d281e30e85c8940b033436349fd93fa128c1f4876307da1d843b386d58daa1da2501c87507991b561a983b708ca0d2448a84750c72190430a85fd07be0d7408883f30da928060c183cf0adb15b408b49ff8b6e17024fec75f0a6e14f428c851708561d724fdc5190a7127e61ee8961022d1fa63f4890c93ef0a1c0f849f58c3a19324f9c4290a7127764ee854c93e3188433e495d90660a623c2c25b096e0c9c40c852c84a325743894249849e09442a7401b81922134195801b0f0906f612481bc803b032400e811d0b1e1fbc3ff829b0aef008c478401d803600742bb49ef93da19bc2cdc2910b3527b6149813305a1275648089d512a5279606989e4837b06f410849eb818e1f5c4f4c7e10fba136c4f3c3e90f9d279617386c68bf709cc17382b289b70d242328353122a219c304860f0c8a17ec23f84db06b5278e0ef885c91271fbc3ff88c48aef224c14d4161828605140b0805b0aee15fa2e9c64b0ba5203e1de83bf0fed03f607e80f9101d278613e827f0ab5213e427853293bf2334425c84b09c52776264847e93b70a0c151887903ba26f24ecc8090cfe14b24ebc52d1096) (ReplayFast.packedGroup 6 0xc9c10d813f07a12a2e092817d0295298e0aa8031086e0cfa0bbc17702e2052a528c0df01de0d124f9c1330169245e004801313e50eae1be83aa8873245c2964391872210e2517c4c30f2d286e228837493e7004433649e785c616aa4dfc195010925ee0048011002618da49dc71d098222a2469c5150a9d04260428717021122ee425852c886314542a641f3886222a20d3c1f3010905b60e1880682a7053c0a9816d012a069a45ac0090022004c32f48a9802200240098014913f004400980090cb92256145889e90ef236c14b43ad8a2a27ca1afc3ad06bd21ce290828b09fd21b601f8041058121ae44c88751569217e47e8852904f1f4c44c87d4901b1efc21787008f771f64217870c8f6f079c16c82c08f6b02bc168420d94c608dc162400f801e0832003c00f000d1ec6007893a8f5b003c56e47a9801e2a8a3d2c00f11a51e760078aac8f07003c4364773801e294226cc00f09b10636007818c8ebf003c4df474d801e25ea004c00f0011004600780108e67003c3ce46db801e1b6a132c00f04c90ae600782b88027003c00942ff801e0bfa38bc00f10e51c5600788a88dff003c44a46df801e209a358c00f11691ab60078876810b003c042418f801e063a2e2c80d052d16ae12c83228787003c4a2801100120df41a243ab801e252c36d800906890ea64198ab4874b096c2e1891c8737171414b437587861ac21b9c83312390dbe16386d48683279c3eb422785160afa007c7ad001e0fb43d2400f8f6a0dcc00787ac832f291430f861b0bae192c48084f308fd003e1f986df001e1edc3d88a9709b61bfc066842f11761cca052c89910d61382051c63b155d02062d7897080f3065c38a405183c62992007c7b5001e1ec2013c0ff1409003e007877306821ccc1cd87bb15c21d3405282d90102142413a837506de149c26284af00f20a3429680a3038619dc33e87171026176431e826905620b1444c81e703fa1e940fd822707e2009c028439b88ca12bc00786ad0736140c46684cf0c7e2a0433b89d7039a19144228093046a25fc4ab816904c10d061a087b503861ec400787730c7e0204284828c86830d0415043738f520fa43d640a384f6119428484af0d5a0e6c296828d0cee19f40e388130bb216dc31e82b3058e0b1423a80a30802080c4de43418f6a21743af87b107520eac27d82830e9a217c28484af119a0bbc51740a587520eac2a9408186821eea007c00f014a140c04040a5814a1c5c12d800f0e9a1ec4257852d0d0617c41b940a58f6a003c3a683a513c61d7c16d850904f61ec4257852d0cee176416282c70cfa18f410a82950f061ab42328a6708ea16dc01181ab014a074e00185ab03a50dce46783730f75234626789de8c63096c25b89de801f003c3d840e780a207ea007cae3095e14b433e863d074a23443da846508ea003c1a487a4801f0f9c07380df01de003c31848d18f6a2b8c54a83a5874a1ec2447c35307b514761fe8634874b1ccc28e875f0a1212bc29686830be2223c1d483ab0f5a154c1d282d911a1223e28e875f0f760b84447451d8a3a1eec50d82d905ce1d3414587bb0f6a133c3d884af119a2a2c33b4a1b8a3a223e3dd888f0a06233433b884512ae1ed2447c4af0f610e961d283a908c60fcc1f684110dbe248c3d2451d87560ea4447853f01030c74040437394360c8a1a0c37506e60dbc1a083a90756147417e85548f4306ac3d04aed896e14b255bcab705a1033e067829e95d3146c29d4a6581ca0aa245dc37506de14e427d88110a7a0a8457484c681070d2425783cd117614aa040c7bb010602041d483ab0aa62994290831695d703d41f04a1b87520dbc1d58a1a95530784554493784f624da574c1dd03ca18c2573c6790a592b861d483ab15c12b9631d8898902f11941a9881711312b8e1b9837507520dbc1d585090a060d0444787ba95c30c0c2a94adf84e60b9c1584a1b85b20b6c28e8554942306a44de495f83062442499c8cf10322332405c80b100d22f6217853890bf15343dd46fb84e619ee55781cd117911c650d864286ef12cc4af8aae841b284443b8aac8383059408b40998f8203343734007800e003410681c106ee24cc04c81d908e208ac09886fa8943217c4014377841a070425082cc800f00340038377041a070400984a10cf5236e2e38569101219f446d48398d12151a417c839022d1bee1ca815083830034003837700c6070437d44a1826211c6006882f12650a4628d8852844309cc48041c1841a003400383770522018c02e801310ee22a4238867b0a4605d445a831b0382094c11084a095bb130c260801295b712bc23d4ad9818a060c4264ad78a2a2b5629b83950a7124de17782b0916f0dc449b48a38fde19e445b8298819f033c3554377826a14941bb88a2879f03341e7469985fa1a62569c2f905992b4621783e58ad614e21dac3b5079d010e02183e4959f072c35549fb93f6258a566c13502a12b2e12781fa9553018411649a7850e269a33dc5230cf528d610582228b17149409a82d08acb125c2b2410585a6162c0824a318fbe0b9c3aa46578cae06224c9c4cd13252806408886914f219ba4fec2d905b6154429086d493ef04d40a946b1826a1ac24cdc8fd084614d24c9c993133525260638a008a3f147c4a4400f801a003a13fc0bb04fd1476290851d0a3e))) (q (q (ReplayFast.packedGroup 6 0x18ec43c8a7f09661f4a285c2d905ce0b843a9849f8daa0a0c28d8a77093e0b3a26ac41d150a1c12266c28310d226ac15144b59332243a24fc8ab015621e418c802f03720d1223ec86905520a8c0f181df0512179a21dc7ff121d10de00c8a2488470a0c0ce411b9192046a20ec1370e710dd62138374881f013c3724137826e1de21fbc4b511950f4611e8480876b130c44d43ab8a3614e209bc1370f7d0de6382896504c7106c40e4137826e013c13186d50a1e0b843728979131a061c0c085c10ad21eac3c886bb0fae211433e8885130e26a42098a3a84c704dc13182d905ce1f5c3a9828b0fa60aec3ea84af03ce24a219dc7ef11460a64209899c8617140c06688d9109a15a40c3867d127e26a45198a3e84c704dc3eb85030fa628b43ea4137826e1efa118c3b9077604b20dec53915aa098a0c2c38507fa107209bc04f0dca04dc16c82e705c21d4c36a828b0a360b44167812503fa06f40c2870512ca033435d87910f5608c42c788f4846303342cf87ef120e050448e88d90822105420c801f09de13cc13b82790a76157c2518230837b1c7412d82e10daa146c16c82e70ea60a2c38e82cf019a1aec3c887ab061617ac195818712e20cdc2e48821037a146c1678565093e2ba427f841107690cde48e8acf11b10c2e3f783c911b104de02786e5061604dc3b2898d0b8221144ad87d48617259419285e90bd621143f7891d09de087e4ab87d4826f04f428d852706161c740bf8137027a033435d87910a4e1fbc3ff8907123a236427a827704f2070c4788385043e008c1fb855f0c4a1072185c0cd04b61f9c2f485eb108a1fbc3ff891d09ea22fc4c9883a826f17ac2e786470b1e1a24382851b02fe1af418587530bf603dc07d837902fa0cec2138135066e04dc29d437984e6146c06686bb0f221eac50e832904be0cec1fb8427026a103c51d8385003a1d2430985cb10f90cee28d80070d7a0cea185c7050a3605fc00380cd0d7a0a2c358805d061605f419b833b9152280c10f81e106f1087e28d80070d7a22a450188d500c20de209bc061043e04da19bc42715990c2e08b80f5057e079c3ea84cf11861f4a118c2310c05098e4a2843a846313342c041bd837a0aea0c2c51b02fe001c145894b05a204d41d5417f886e130c29d417184f220da0adc33b066e1e2447886d88203038c154404f809e1f6206bc0c112ba098a048c87b1009013e1f88101009e1d4c3bc80d70fae1efc35d87910f5604341f587c9076e1f5428182730b060b9c26a815b0b8217a433b880510060244466893f00420304209841703aa244c0d486230bae2b7a0adc27305ce204c42285b708fa2b7a048c2e7064a02440ad898b107e17ea06bc3f101ad02f60bf80bc82b3133c3228845144d040e28789830d0a1a4412f82590be2172c2ef8325053205640b840d781ae040639c80e190d20144431801481af013c07080d70ec90386287875304e61efc1f587c9076e1f4c18587d481af013c3a9877904e61efc1f587c9076e0b9c35d87910f56035c38280d313ca108c49282990202040c0c284190b8217242b48813104217b456f83d1064608c41a5872f0a1606cc2db40d7809e1de43a98aa301ae001c070801495470b9c38e87e70bd61fbc40283c9839a1f4a0b8c0d30cad033e0b883c8817b15fc2b180bd019d1026434805110c619aa091c73710d20144431865e823f09cc2c140e181c2102408f812293e712cc4be412381c2048a4e0c1a903dd102602681e1081120de06089f2867f21a443186650f6e2992091c1e1009a0184018800502461022131c0c11381048e091833f04c620da51ac2631469298e38289ab10222a8c1544a3b9196142c2a3431b837219aa06bc51b01ae0a4c09989ed05aa083c105831b0296053c03184270021280e1498133158600424f9c3bb1249108e06984a106490a9e0f282a6820f035c08341f3884607ca471c0d31005207640e893e820f0a4c08343c5850a0a8a083c1070789238628189a911950c6e0b7831a913b070c23c4841850a2102204c06114c50e460308155029600c4204839091070b9c1708742878b0f144f9487f816e23da30dc67911090c6601f804100f601f443682270631171627784eb0b89062e30a8aeb0315103620683508beb241c2f5404f809e1f6227bc5f506b903965578724809f0fac1f887d50f921efc30d887f009e23840f384f701ca246227bc1c30fa611941a488830b7d013e3ea83eb0f920fc43df8739009e02dc27b404f87e21efc3ea861b07d61f24027870501a613da2b3c3b7069228ec47944f7876e13dc3e986470692159a30dc3eb0f920d4c1f887bf01ea24e430d864b09ef23cc3e9404f87e21efc1f587c9076e1f5402787650a1e09d43e9830b88ca23cc32584f6809f013c145889d11c60c2c549808484af076c0f1801481cb0364072801481230c94191809104ae195a4dfc0e1137d048e0278122831721140c549bf81ae00523dbc1db03c619920cac1e70b7d062e30a864507b613b427885490f6e120a091c18b0109013e0278195024520e60c589be834f21b40d382c08b1311941a48a0308f1135623584d50b1220e2556c51b0a6d241e3f787ff120d250e005813312860212551c1e500292a560bf81850ac50c9e01b803b12721ada067c0cf052d04fe25988910c8619042f885bd1042) (ReplayFast.packedGroup 6 0x3420c5c49508a903460c5815301a2102418580ff148a2a9c30f81c30bae217445c86d48617273c063856681a31cdc26785410e36067423988c309f60a2429b85390cbe1304068418b8616062c204c353076e0d2427b88f30ace0444546418b86a60814287818b0daa182443f83c4840b0edc1a48465040a062405b8639113a24621b0c28305b20b8415d86d503ee2172185c737099e108c1b0412382a60fa4091815306160d4c20482e7069211942678159143e17a431c88cf09be2262204c6d308121c9a091c1230dc50d862a0871a86170fcc36884cf084615043674205876e23dc304818986a61854496866e82bf0d2452d84750176032c4db40bf817e081436a850f05c2057c3ee86bf0f2a1cec13a818912f226340c081870b8215a42ec88450cfa0b1c2a3893107fe23820c4c7af0d7e040c3ed415f82be0d8439f898d0b8221144c187e082bf054c0af83f30dd5057e170850f095e015c29686770d06176442285f10b9624c4191832502be097c39e881f04ea030406982c703120ffc09685970b49081605f82c3088a1f7435f87950f5e1cec269830b0fb6033428184cf12ae1a4434485f10cf2228c191820506490c2e3d787950d7e0c2c3ed44d382a60fcc3734445888a134c39f87e1019a136c1a040b5830202d2269c44506c3015c1b044858c1213cc2b94361895e140c46686770d0619f442285f10b9617e42a2836105d70ba417586c30f321cf446c891d03a207243558763094a288a222c445090a1baa05ec5f10b960c8c192825f04b202f2242c3f302a5111602b815304c70fcc3744057899e12bc28188cd0c7e2a044eb867704be09641ce8645108a25542a3803903520b9c02b41738b5e07b205fc0bf02e61b5422287dd0fb60b8413187af0f2a1afc18e89830d0a1a443448a6f0be219e429788410ea9111622287e10daa0b8428785950cee1a0c33e88450be217e41b0c54706460c9426e834907a604541b044458daa143c26789830d221a2434685f10cf2194c3fe84850b2a1c8c0ef850a82e70c744f18285088a1f7438f8a6f02e612dc49986830eaa17c4191832b05b2060c3028aa50545111622287e1050a2072222c9e3099e192c09e8a010c6229e422240bf82a61a3c36a86230fb6054c1f982e10a1e0a5437586930db21b74464867709a621144c380be8c47260c344867911961f743738173110e188a465c1530a1e260c344867907e623262ca86ea8d1f0a14464464b8c961c2c383868f0ddd192e267864b0fba18c438f464b899e15043918503106212bc32548c987e61bac373881d8a06189640e86248c93255c32488f2917f14e445f85368f27145c28c8792918710ac47544f78e6e23cc1a984f6917f130420f8792916321f436648898de221f621783aa90f70b2c0a548378306031c41b8830894b0604252441d8e16036c20e4657858a06bc0f7452f90f222ac0f281dd14f5134e28186770d0621142f8854712620c8c19284d302be097c32b4421826610840a742059352104c12c818104090c2e267850305c20ba4175830b04be25c4297887b040b18d412f857f0b66096c4e386010cee1a0c23585850b96081413b891c8a5f0334209852f129d0c2e185887b882e248a185c0cd0616061c00dc32b0bd6006c19d430b85d60ba418584cf0a0625c42978a37094e277a297c0cd082614bc341867d0b96183448e88b1109b008c35548418a0626a417388cf13ce0c942978a3304be060451f4421884210b441fca030a46004241dc923082e0334449834b067520de47f81169033061c0248920867719e4519833a84c7060c1314785903220c2081c27505c2040a040c009085a055202bc08103d9009602b81cf008e00944b54625854a02dc1e943c7857603d40f383c687a712bc1a4852d0cfa183431e8a5a83a7136c3ee40d1883e002205fc4af069220c420d867d0c4a183431e847509e211a41e980d1017e074c2af8a950f0920760e186248807100c3fb468f911212ec325c67d0c7a22622a0c48509662b9432d448584b628520c5c4eb0c8a15040c5436f899e255c348868f0d1a177c30e864b127211fc24280f509e6244c0f380a1044e0dba337c64508ca254448585b68c5320244484625869212bc4ec8ada8a83150423f46238e0e1c7c080c1df0201179e20b86008b070edc4474581882614ba1a1c02f015203c2056c84110ba0f14056802f06850f1e26783c6881f12bc44c43c786a624e44fa848486f3078c32a421f88020eec09741538a7e0c741e581370e72054c10f87d7081e070c42e86d504b61a143ea421f843e14fc18e83cb026e1ce402786e5150a0de210fc53f063a0f2c09b873905b20b8417387650ea60a1429d41538a7e0c741e581370e721c740ef804f0dca21a44f1887914c6220c10f40b5830e15fa031c13302a62aac05a806309f20f1c501453b90f2210c45582bb005e02a40db80148a171c2c54882a910d2107620e870a89ab0b9c3ac4105806e0412222c9e310d2274220ec0e90cdd103e207841d09aa142c10f825b030614ec3a98183064a17ac2dc85e9108a176440985810eca143c13d893705da23044af8983130e0b1c2a48201025607bc22286290b61160628d8285078a0a8412b80ab0fa60b5425981fd042d087e38e89e30eca143c3fe85e9108a087a29dc4230e3a1f5412d83210bd6)) (q (ReplayFast.packedGroup 6 0x180201ac091006912fe3c8850b0f3d00d619585eb0b720a1416c82cf03fa086410b801f058600d418584bf0c0e019e2bd85e500ce016225fc3e90f1900d619585eb0b720b642f6859105c60b9414282cf03fa086410b803503861fe408e4069882e12fc427406780d2019c17a453b90861d1a185c30b0ea506ce0d982b48a5f096c00cc2d909ee14bc2f5801904660caa297c0c70a5d006600c84f68a5f106c2cf8679028620c40928501133d0e2e38e88a70e35006620d80c70032058619585eb0ffe19e448788308033143401b841b018e0e2c341867d0ae2168c306811d028a0f540478019070e05821c5c50d006e106c06388310a66243c30985710b4604740a2808f00320e2c0b0450d906e13b44a444ab828212ac42c8417097214ca285c8a70f1902262838413011113de4f1886913a229e437744df8282087c4e344dd8d921aec35b8521114d087e20b8a3c8283141c2c0412f909a2362050c419070a087c0a1405b8ade15d4169859d02c2016c20a8141014204ba140c28104022302242c51900210b5629182d487b709d44ff881e8753104c4d942b18016001433641e985620acc0f581e912190dbe0e6848485d70edc30840d18cea204c2f480d10b9e1fbc19286c7100a279c0c080b901921d22091c28302450a66175810a81fb0edc1d4898c80af0a641f38056817b1f543a9835307b5015e1b7829901fa015c26e80bd0daa143c3e487d30c921f5205ec0bd05221c1205ec7d30f921aec3c887ab0e721f5405e864f11e513761f6829886df0a641f3836e893f0f14221c3d70a710dbe14c80fd06de1b541f6850f0fa6110c0ef8473108e0aa4077865f0c921972221c50f0fa61c7412d89f30fa90dbe1f6885d05cf211c12b429986de0b9c1b780fd00ae0c7404882990e6a1ef43e084430e0221f436a850f0c921f0a221c7890f461acc05e864f11e61f0a1b7c36f0885111653c881110d21992221c0910f7d0dbe07e805707d202443de87c10f860b8436a850f0c910b8628d828510ba0f1429c8ad50a6e1edc20f80ab00220b5624b82d4853314fc09b873481fb015c22182e10daa0a6407e83e705cd0c6e12d81cd15b10b9e29f831d088a0fa409b40fd85b20b9c07e83ed0a3604343a9828b0f6a0af2174c3ed0e7103f629f829901220c743de87350f821acc3d18789026e21f43e1870108ca0d4c07e818305d10a66293836f063503f6062818306a6011c02480fd04ee11b414c85c10c8a127a25ac41307722422248c05d10f61dc21a3c34709720d744e6852c81bf03bc06f801488ab11ac23f43db81fe204c30a84b480af015c1ed87d685d3031417443db87da1152174c11d1236163427a86150c8a12441ed40fd85d203f44b886ab0b2503ae12f83b11205037606e80eb0029015e02b845509ab0fb43e944d38c2a223a25aca471201015e22a805709530fb43ea428783be03b615482a1050e03b222ac0910f82024422a87c4893f133c23f44918a8611fa242c7f50fcd110e221831d0a7e0fcc027445580ae1f0a222c0910e69110e048843780761b82212c425107d0c6e18d84d480770fb43724039807600e4241440d897211d2079c133059603cc01787708813245424288f6878f21a44e2436f8a7e0c7416c82e1093d0c6e16c82e7110629dc142851b10ba0f14167802f01560c6a059c0b308190d8600480130689030e13d850f0cae24da044c3b90af900960618024806b00d40444279895209e2012c34d00490226044843686b30cf44db4329800e2b2213cc5110921035e13c80d686170a0c29d42eb851622ca0f9c42903e5065e14189a682b3030413c829882a7049416841239022215a08dc183018e045a081c98f07f2268a068c18704be0ca205fc95708ca290a058c4ed0969026621f8582812302443ed809101621cec04c87550a7e28c40a980bf004e0fa43e540bf8a7e024404c8a310eaa054c05f80b10e761ebc35f81030daa0fa443e87cb0e0e0d4c0698159143102660a9809101621cec1e587af0d7e0fcc1f486e701321f2c28683b706a603440ac85c10c12247446c88c5070a13bc011836e81a30b6417086d505160f1c15e40b1899e02440a9853f07d21f2c1a983f30dce02c43aa8a31032d02c618e8423024629bc34286d4814b20cc47b409181a202fc048815306920a541f983e90dd21ecc36187990f9a033444988f70bd6184c2e5898d0daa21f417580bd0e1102460a980bf01a20d2408d88930bd6173c32386170162029452283e9012102961a488930d12163c32389830daa21f406686f3099e23a40c1811d155a0d6425180a4812311943d3878d0ea2233c4aa80910bf6097c0f481d10fd102c6068834902a602fc08d88930d12191c08683e903e2260c4aa86d503ce2ab428d828b057e215c0c580b08237046c0a9426390fa1c0a08dc3f307d21a4c36e86e30206159c36a80d31161034605f80d1023504fe0c180c70ada23da08dc15304c61cf41a4815307d21ecc36187990f9a0edc1b0875705ce03fc09f86d50a1e09ec45c830b13aa173c2ea88130ba211a422187ff11ce17a434588f7130e290405a811b0afd04fe1f487cd076e0d2418e887d13c621743848a710e42070c09f4361863a108c1b08a710e4212cc19189c90bd9048e141885d054607dc4b440d1817e0344091430b84f62b1a068c15307d2) (q (ReplayFast.packedGroup 6 0x8c001822f05ba1b540868457093a0b5c057889480470ce4505815a800703340e083b706160f64048810303ae187c30b85cb0ffe056446c891d131a219c13b82f50046000c2f141c187b20c9c4b089768207248c20982d10381016625b810314660162185c16906150a5641d86170b05070604885e1021615a44c641b385b2229c01a81a70f9902ce24e849905ae02cc43941a7819a1f2c257816590d613b41e9416180ee2a3c27e81a682bb0a944c6410b8bda19f40d9408182ba0702034c8f71412160a01ac00100320b6401a84fb07d21cdc15d873b0e7a079c2578816806b0004396869d0e62006415582d9012200d40c18181030e0c7c03485050a0e142436a85e1045e020408184b7043e0162034c03505b2153c26480688103153c085870e80d30c7c000873b095e22ea01ac00105b2229c39b80190aa210fc2a780350a121b54040832b0bd2185403488c68103000416c8160806b000416c88a70e6e0edc00c854f099215440868a7d0de2059401a82330101059600082d9114e1cdc00c8551087e153c16f81650daa05841958a6b0bd1058612d870f115a042e4a58456806b113c01a8081865617ac33c85950e7500d612a825b04be1c3c30281610e7619dc3228035051e199c085845d08b6018434381a6806b0aec544873c8033000400c82dd05be0b6c393898d0ad219f406686a10e8e1d2c4428141082e28cc4e384b110b1006600c875305ca0b8c01a891f0f561e4435d85690bda19f4519821f0282271c4d789b0806b000400c8738803b247c2e488e70b82191413980cd022e0abc07b848109e211b400e872e80331b5429080190a0e13b4277800105b20204393874b0e8e1a84066891d114e15442e085c90b8e15a43a8843f0c2a239c41086530cfa24f410f830b0a520a544e380348103141c28284ef00020b6417182e50102247c2e085c90ad2204c30a88e7104219f44d2821f052905ee283850502f50a5614a83a1114e075a14ac10d0796056c06685070a0a0b444d140818e621a7439688a70e6e154407f843f118e020430f821f138e17c4300829480331b54290800105b2024400c87270e961d1c35080cd114e15442a78751087e13241db8923096a105c168830b0bc208e41b2860306d616543aa436b819a1a0c33e85cb0c1a2474097886686cb28cc25386770d0616142e584f31239006e4918417019a006a185c15d02ca27e2168c923082e03340c3825f0035006600082d905c60b9400c42a7923e0a962b481bf8bda19f40df42999466033449184b5082e05ea00cc521114e154421f80811466087c0a0852d0032254c30f85f10b96247c398869d0e5a180431a8295816a0caa00cc09109ba12fc39b87a7003218d448f81870b8500663d3801884ff03fc41741618e621a7439684ab0e75020634185cb0cee18544a9891f0e6d000604084fb0a0200040b0427d951e07f2000c08109f60b64000860505760af407a827d0a1a26ac0fb82a484fb0b64000808109f60af415d83e9151e04340fec49b03ee113c4b389188003000436a808105b6140427d86250ea9075e1cf8a210f4d06fe0a081b39466087c0bdc859138e26ba040c0010daa0b6c04080910eb60a0c36a850902c3024431287de8103000436a82db05b21b54040830a82bf0a0c15d88430aa2153c124817b06aa0dec22b413190860f8c2a84081821a229c2a8843f089e0204141884312ce0aec0fb8918810314243a887550eae165433b86150b05000616c80010f5602443dc852107420e7c1e588a70f4e020437e80c708362832040c5210a9e0a1403386af050a162c4f682d1059e04c4126849d010a063c2cd805d137202041d3408981d20a9a034c0f5112900663c686b710b1000600c8183000213da033c5210b1627b42a782cf06a205240df84fe8003006418f81870302060c16182d9012204340338001096e01a41ec80890bc2040c0a084ad043e016437c87470a7627b414c405984720162081c241096e212a044c067050a00cc34b86a113da181453c834480d30b6403384b7050a0b0c14a84dd097e17841688239024a01a40a084ad043e01662ac8575003e16e432d8034803f086410b801f00b101a611c8241096e19dc341867d0cfe1a042de860d0c7a194c10c821709ce007c1c180590af215d42d485f3089202240af855903ae141423785848003024400c818300ce0c7c0c38181050a0b641718001096e01a40a084ad043e14b428584ef0c3e185c16785710bae16f43ff81fd1346237410c80cb144901a607f83d905c6061c0c080910cee18544a9832712720b4c19c862f088e0d941b580ff076e0f6417181870cee1a0c33e88130c2a15c43068953064e142c08180b50a0e104c0658a4113c206cc33140018122060c03381870302137425280010169019e2908ab90e19000626e84b7050a12fc16882cf024a07f40338001028212b410f8600800309f400084b70cee1a0c33e88130b7a183410c8217144a06a420b8387056a043c1ea406780ce050425685e70a65019e33b868304fe16f42af8219003e085a01ac24109c5006600c841b018e14bc0b0401980320244086852f065617a42f586150b7219e40a084ad00d212dc2968501006a0f64285828505860b6416882cf015e07f429d8219042e181c00f80668a170244172895301fe111c49c862b0672) (ReplayFast.packedGroup 6 0x6e00180910e1a023c03a83b707b200043f2856b05b20f2c00d8741019a15ac29c8ad50822109c4928abb04e209d42b2876c80370b6445e853915aa006c213876d15760b6c24a875b050613fc4088350811f024400080030fca15ac29b40898306031c0a14075800602443ec800301220fa43e8401b850a29dc0de813515aa006c29b401d850a14e456a8537083e006e2b28aba800700741db83d901220b6400d856b0aa210fc4698003019a0f2c086807500be1b544c682750b82249430a8411118e222c07a849307ea223408140758122000c00d856b003a01d402c81830ea622f43794075821a0f2c001801d01220b6400d856b0aa210fc1db80cd07b227e407a8075112a1b5413a89250822222c1fa88d309260434227810280eb007400180cd076e024416c801b0ad6154421f89f901fe1d4c225807512c602cc3aa8711039a029446c4075887e234c24987570a6a10441a98a0c803b024416c801b0ad61544469810d003a01d40c1808f0f921c0c227842f0262222a03ac00300ea1b5416f82dd003a0b6400d86d5131a171c40485c911ce0aac46980910ad6154404787c90896113c35c87a7019a045c05088b501121c6c059c42b0986222a047c0910ad6234c453855108a2023a050c49309ae14d40428411010e05c4082408f95ae14dc24988a880eb024416c801b0ad6007402fc28b00e9007e22780b30205007600d809105b215ac00e86d505b61d444538018803b006c04882d90ad6007c00e805f0ea1007e0c1808f12ca1f2400f8ad70a6e251c454408f914e098a044c7cb00b70734448401d80b6000c48f85690bda0cac06682731236023c17282e305b2006c46984c9003a1f5202dc003123e15a42f6832b019a09cc48d808f0b92239c08b85c11026237441085a105ca0b8c16182d9003602442b5831d114e112c43e87a70e0615fc2cc80a1074a29d402d859b1186005c36d865e8037000c066800100361f3c0e987e080b3247c2e08615102609cc3c540198eca0b6c3a9400380320f641e5810d07ea0064001805901121c9c16c80910ad6154421f83b707b205043788183018e27e400c800300b20b641ec80890e4e050437880c701ea1cf416080b50e750506048856b0aa2113c469810d085e14d4098c4930207058422b40898032000c02c82d905b61ca439c80ff012215ac2a8843f12a6187c2b8811b111101d62a78539080e019e56a85370926019a02cc059021a0b641ec80910ad6042a02cc0910ad60b642a8854f00ea1b5416d87530896016203ac28514ee0b3c2058ad5093a019e1be810280b32b5402c400380021cfc00c800300020b641ec8283057604343eb802390860a0c13e400380021d6400082db0ed60a1400180ff07b20b641e58551087e254c30f857102361c2c033808913dd006600c82db05b2024408680230ad601d439b875102170a0c421815f057609240fe407585b20244011856b114e006439c82d905b601d2081c01106c101d6048856b026202442b5805f914e1d4a02cc5370926258a011c0010f9e006e00083e90fad006600080030032006c39b401f88a20dd200dc2d9114e1ce200cc6d5050a000400182d900321f3c16788d315ae14e424e89451169006600c82d90002000c142801a8033006400087d68033000400182d9003e0a143e78ad50a6e14e416784970031007e000800305b2229a00dc2cf0aa2153c56a853908a2127400983c28033107c45a40038a2a14843b540018122000400186c90f721d043cf801f0122000c0008741019a1e7c3dc86c90eda008c28085230a4a2aec1bf80190556006c3e883b70616040c25a824104720d94301836b0b2a1f7a011c09100060b6400087410eda1f64066879f0d961ee4364810d00460f641db830b00be1d6c14582d11246040c2088413082e106c117870d031e016439286b1065201d44b382bc80b308cc02c40b583ce2b1202fc0010122000c3a080cd076e0c2c3dc86c905c609cc48f80ff124a17042e484130c2a239c4a98117088e061c2c34023800602443e8801b8122000c1f487d88033024400180010e821e7c3dc86c90eb60b8c17282a68007000c00c8521004603343d587910d761d9440f82dd05be0a9200cc00300360edc01180cd0f561e4435d830b0032142416e898d0ad217b433e82988033000c00c801b07b20b643b2828b021a00d63da88948037000c01187ab0f221aec00d801f85ba0b7c0ae401b8006008c36a87c91246104420d8705003e006c50d88a88037000c011892308361c1420b86bb0f221eac16880190daa1f2435e80cd05560b6404880350aaa114c05a871d0d62001c4f68015002e0cec2c780810bc208cc00d817d00be0ae4554838f0d0d02d600186bb0f221eac16880190556024412d801b0302178412087d506ee1f4a00fc0030046248c20d841708261aec3c887ab05a2006436a82d9090e252c30186070c020e2c19b857b04b612dc2e3801b0b7602d411c801e806b000c491841b0e0a006436a86bd06e200d438e86b100ee115a01ac0030d761e443d582d100320aac048825b003606042f0822f08ad008e0008739000700d406680190556008c28085210daa0b7416f898d04ea17042b4898907d2042c0e080030742040a085c67d02821adc3d3810a804700d400c82ab05b20f2c08681b307b20edc2a8854f087e))))) (q (q (q (ReplayFast.packedGroup 6 0x171c2b488130b7619f415a8217095a06bc104411b900a072c3b14113902a1f9a082c36f0f95028e05180ed8daa03b41f687d70ea603e646f871c81db000418e874f0f7e29cc1f489110f79028e00080b501da1c44393825b065617ac3ab80a30ea903b607c83ed0fae1ce43c887ab0d761c7425b825b01d903f616c89fd0a9e10fc2648a2881f3000418e87a30d661e2438c87c50e6a29cc25b80ed8656213c2f585ef0fde19e43298803100a28cc29680b90192071428387f7070213a205ac285102203b43f887b681671ef4056c27f1005029640a8324806307445294027810a063c1358490803f07840308a35031e088c116820f098a0e3c216868708c6113c042401b8096078401840018122006c3ec801b01220fa43e880010fca2b4438687df152e1f8a000c01b01221e7c3dc86c900021f8c20787de800712bc48a84eb07a5000600086430c7a17c433e80028037006c01383cb021a0fd200dc0270faa009c048801b018e060c000801f13d615ac54f84510fa602b412d80a4815b14dc56a893a808f02d43e64027815a011c0138091003602cc4f5856b00be1b5406381830002024407c898d01fa07042e085c90ad21f6c3d7861511ce17b42c18321131e041207cc73d09b61cea059c0470036031c20d81310bea044a058c0c7105902b6023801b030600041f487cb0e6e0d2444988fa808f009c048801b015a02c44f5856b00be1b541418423018e060c000831d008e136c47b8a711001011e1db80c70306000418e86bf0f2a29bc3ed87af064223941a985e90bd617b40f386150c8a1ffc2c8848312720474236846b01f2011c1c284028163006c06381830002007a056c02707d2006c0c180010f9a0c7421187cb0e3629d4052c4b30642206c44c4027814a006c1f480c70002060c05980b5004e046a052c0b107d2006c06380a5015a1d5c08dc4db0ea902b6048856b01fe048c08d86d50b1a02b430a8a450d890296048856b0036031c0c180010ea21e9c35c878d0f9a1f2c1a480ad0daa09ec29c841107aa18240528612815b21a4056818b0a6d009e00080ff004e04fc39d40b3818e1d443d3878d0e6e1f3405988e28247000413d80ff0b9902c600d80c7030600044f5801f88360c9400f843b0bd502964098571014a047200fc7850649006e00f8705003e050c0918091003615ac293805f0daa02c438e817f0a6e14e40acc427127502c6000898d0ad217b435d87ab0f22172441085c10bb2033412d80b080bf0c3402f40b1864206040c3827501620b1416381ff05a616743138231030a2492058c5110a2602c20a1c123003600040a186f3004e02220a1c1590822050c0668753123e172441083d506921f4a0acc09107c90506453844d028205bc2188253062d054e13982750e850506453844d0281048e091873902461bc400d814381222b420a0c4630ff60e3c1d94123803e048c382412f880a2a7a091c01f150901d60b78316803f024400d856b00022b4400f825b0e0e01d4384401f8dde2b5c45f401b8036007c3eb873f019a27a200fc01b003e1ce406687910f561aec09185eb0fde1ffc33c88d9123a087c27a85770675048e35d87ab0f2200041928323030209640df84a50ad2183448e84f5025e23c2081c50907b5007e00d810302620f2c08681230bd61fbc4c686d50a420c34453854f003e1542091c01b0262044e1f48001064a0c8c4918413082e044c0c087990f661b0c3e682590246271a089c923082e104406683cb021a069c0e081130ffe224c0ad88f706961ebc19d411386a60edc0be86170bee160c1ef843f02260d7c23141318e7a04c42f581358c76103c39d41318e5a1a743988001064a0c8c0c084df0cfa1cec31e840e82470dac25241038036000408187530e721e443d586bb140a247c41d80fb0ad217ac0984103800202441f481030e4e1d1c350874b0eae1d44066883b052a248c2f5858f131e104c20b8323088e271c1b5862c820700040818123140a247c013803701f615a43d3878d0263279c0df412382060004398869d0e5a1cf439b8a45064a0c8c30b81810cf2137a082c353076e03342e085c90c2a191447388210b0624e4530811d070a0fe407c80491226111c11a8586820717ac3f785e90c2a247c39e8a450e6d02d639e80270ead02ce13985c11236204c052c049008e07a203ac4b308e2226200dc01b14021c2a00dc0750036022438482830e0e08142578509102e1b540f3830d0575006e03a800101221bcc052808f0dde278c36a85090035029603a80898e060fa4382407580ea02241ec810d0143007414188791156204409181c301d206dc1a286370a020a341e3408995060fa42664075811201d200dc3b707b203fc13d82b313aa2b1c2e785d507420cf42ed87ff0c3a0b1416383270035022600080a10daa14241db886914f20224408865d0cd618dc1388465158d02861428088811f096c25b83230bd217ac409867914ae2402044c86914f22044150865d0cd618dc0e18aa680eb2a0c1f48a84803b0a0c549401b87fe058c24781b5088e18ac520899680070c94191818109bd00060018091003a1d0400d80c700ea0edc00087e50ad60b6429c8411079e2494309827104ea168c3b681530111007600d813d0122000400187e50ad60b641e5810d0fb200743b682db0eb6210c43c83431155) (ReplayFast.packedGroup 6 0x6a00cc01b003a043400c83ed07ce07c439c80df004d006600d801d0002007c1f68739050e259400080a3003202f447c401f803600744f182e8803700043e2801f0046000405b810d003a009c39a8a5f019202e401a83150626216c04382d90e02006c36a811b0f7a09d428487890d661e8c10a809f0302043c08a87c30f8211941a98651068e0ef4085820d0c9900d60868001003a009c39a870100361b5408d81f10f7a1e2435987a3042a00d404f817d0f7e01fc3e1808f0f8209ac02e80a109f60a3c2a8866500962a72050c2bd057602bc0f3814d0b7e104430d8646806b043400086d50236142416e82df006a1efa047c16110b500d601a807f80fe113c24d403582c2216c3c486b30f46021c2bf855b0f861f040e4828c80371484145830d061200d40038a930b1604244f6801b0cc9009e0ef89188047007c05b80010f8a1e2435987a3003a0854086874f02361ef407f802314be032405c82730e02009c36a850905b608842e785d50fde176c30e8805058a0b1c0d580a10302023c2ae40a185b6027a013c001000e02cc0be87bf0142108418783110cca00140f080268167008c00087bd01fe02cc05240a18a4202842a840b3800e148416c89fd13da199403080a1016605dc1aa40b3880e27da050c0070a4227b433281e100c228d4225844f0036216a011c215000211f439a401b80c20784135882b00361dc41c985a6803f00043e2801f0002046c3de801d00461e2435987a3021a1f0c3e0835308ca02840c18181030e00d436a850904ea207c08185c10b8e0efc1de85d90c8a20242df847f157a08fc2bf85990ab604b44c040358a420a2c18680348143000408d87bd003a008c3c486b30f46085405986d50142027a059c521061a22542a880f5087e044c2c9401f803a00043e280230e9e046c3de80ff15821b5440185c11026088416c87bf13fa113c05985210002060c380800713da199400281e100c228d442d826b003d02ce00080b280470004086873513c61b54091874f13b61c040c1811b004604c625787c08247142400082db04f6056c3de89010b9e19e42ca87c0822713d44fc410b820a032413a85090bba17642b485e90cee201c191852d04b218d43b183bd035a1882082c2750a12207c07e85c10ad217642f6867d058e0c8c28e852c81430b7416f82750a12207c07e89750b8215a412f85d90cfa01c4519852d0b6a18d41de83fd02060b240da8206813f09d428483250bd217ac2ec87ef0cf20b14163881f100e221429681ab0912027c1fe80c903a9023e20083ff07b900760858105011e028408683ed03e2044c00e871d0e0a1f543e98739018a0f2408eca13155d007628a83ed0a7e0a0c00e8a5112320f040fb84ff02f2062c0dd899b09320d542a641138142041404783ed12ca042c382871d07da1f4c089831b0e71044e1418a8f04b60fb43eb87c90faa12dc1a9832b026217a4421849b0c2a044a085c3e7020b0004050808f02361ef43e1870103061c6408687c108ca041428a805f0daa096c0a183530506042c16c83210bd2185432285bf08fe079c26482bf0862044e07a843f07c10416000808f0f82046c05087c30e02060c38c810d0f8a04740118735018a073414f85c7101211da011c28307ea04c401140fd910a208c40f408f811e044c0c1815b02ba03f408287110e4e0c6c3aa410582b605040c183ed02461ce207ec3ed020a1d4c36a82db04f603f442a871a81fb000412d80fd014505760ad818300020c74086874f14e61ef407e815d02461cd20aec2e107e9056e1f3811b80020fa43df4113814200040ad41058a2a127a07ec9110da903b61398592811f0284000815b023600040898001020a060c047818304b60cac2f586790bd218541f687d307ce1f542ca87c906a61fb2047c0010f7e03b41f485210f861ef43e0846501fa023a0adc70107da1c12091c0ff04e6285a051c7bf07ce1f22050c0010146028428a81230a2a017c36a8001020a00040a183ed0fa61ce409f87d482871f0439a87c3027f07344058aae81430284000810482630b6418683250daa17ac2848ae68143028425b84b30fb904763e284bb0f81028605083ed0fae1f4c3c887ab0d76096c0988739039a236c08e413187da2a12050c0010f8a028c000810d0f7e1f043e180a1039a171414640a187d204f405087348047008c15d411d839a12ec52c89cb0d0617c42de832b0646085c11c84a48147000408280010226028c09882910daa04fc16d83e7028208842e787ef023a13520a0c3ed0f9104fe000851502460eb439c41318002028c28a812300021cd428a813d063a20343df85350756050436a87bd05b608842e787ef023a1f02091c539086a111208ec1cd100903e628a8538816b142457640a38146000405a86d50226047407c87d6823b000408e83ed0e31047600088df07da1f1205ac001016a046e3e283ed0fad02d600080b502271d3c1f68752816b000405a81058e320fb438e40b5800202d429082c3020a1ce408d81130fce043c250411b8d761eac3c8818703020b8c18f857f0b66046c2e385690b7617b433e84ad096e14cc296817b0712086410d81ab0411046e40281c50235041608e83e9011e041439b411d830e060400082d905c60c7c45383ed0f461acc39a87bd0afe09cc07f85b30f8212ec0e688290b82)) (q (ReplayFast.packedGroup 6 0x2cc1f587c90a72146428b88a9003e1c740e6801b016e034c477870481671f4c20881270e3a02bc36a83eb0f920edc1a483cd0c1202cc232800e824f0fac3e483b7039a0d241e686290c1d04763eb87d3001e04740f9801f0e3a0eac09f86d4803f007c399853d0a7200542618484823b145c55f871d10a61c141f886e5001e03143e981cd0239048e1f880190dc9046e1a9893915322262086c6150c8a26ea057c0df015e06440554005800a043206fc00501bd032600280c8806f001401b4119800a20e2057c005015d045e00287a8822b00143d24113800a1e72085c0050ee5042600284d8817b00140c640b9800a1d32055c00504c9021600282fe80fb001438b407b800a1c52038c0050dfd010600285fe807f0014356403d800a0212019c0050f610036069841b124d002e18e803d0cda14fc02783ef015500160068005001600cc00a403d80ae0064319403387d21ae41f6803f0d5e00cc0068005001619941f982b1007a1a7c066807111ee1b0201ec0010d4e00fc07f8041007a1aa4357803310c2003c360869b154e0d2425981cf038e0d6c44c407385fa14842a7403f8d460034002800b00e600fc319830310d900fe084803f0d2a0034002800b07e6005201fc6a3007e010405e869f0172003400580050cca0b0416c898d0b82211408540738d4601cc29f831880e70034002800b0c661a8c03e807b00e61af408983ed10b5044e020800d007e0fcc15880010d4e0c0c160410b92b6003a084c00d000a002c1f68014817b1a8c0028197152502e6351807d00f601cc020803f044e1a92055c0910cc90206009821280b302ac0404047882e0d62007c7d507e61ba405c873d008e1f84007870909521f0c20d80590c2618342e5867d123a13bc29884af0fb5003e37480bd0efa1f54362800f0ed2042c02387e10dd202e439e898d0b92171c41088090fb60d2455a84f10119016605c873d019a0f541a487da808f1ba408487d5021602e439e87d50dd2011c3f1856b02261d5c1f480590f99011e37480b90e7a03343ea87b30d860fa44e981130eae01c449e841107561da417780468227274c3ea83e90dd202e439e80cd15661f6c3b488f704ea0dca07dc2f705160b3a076c1e11469037e19a833104da1ab205cc0ed01be1df402b80b90fc503b61f987d481d70a1434c40df8fb6045408982d901f61d5c06f87210faa274c25983ed0f8603b438480c70811006e00d889081bf03ac3e180df02361f8420d8113022e085408a82d901f61d5c3d987990d8a1f5408c89d30fc624d407f83b701621ab4304860d0ed2204c2ec86150cfa09ec15b89530b6e0b14298844108d2119c11b820709720db208dc7d51186046c29c8537083e130444f411b8a32145c44f4119860a1b7c3af4105850a0f1442e82fb02720b5455b40eb908e03ac23981050551045e28485030ed20bf43f141158dd2218c43480510cb9044e19886c5065e1ec40c987d481bf037c38440ef81de0aa2076c81114f203b2087c21d04860842086c33506620c043d8410581de197207dc283054204343e181050efa000407d86e8820b043414182a1054600bc082810f027a03c405481f7057d043e36287830e11043614182a1054600bc42380ec82170fb43e14109817a1df2082c283054203ee1518863005e03b6434865c81d707940ee865c81bf204423989c5130a1972068c2c7106a14b2064c03702a102f602b80190fc502e600c86e8811b12bc23a4081881604ea038c0ff019a09cc3048613102618542e5857104420ad449c829b0232045c040823d011a01c41a985b1138102ce13a850f0b6d02be19a832f03421ab2056c50f058e230409381290f0d02761df83bd101e26f420640238046008417788b9126e23042a3809d03521232053c4bd04360e1c23d40a590ee171427984388147143c4da40a189820ed204fc96d11ed023e48f8a07148901fe1f9877880c70bcc16381630a91017e2658454809709d44144037831a082c569403591fa145409b402780ae1f1c00086ec80470bc4162823b0a8d007e29e85390a321eb200ec8fd0a71006e43a88f68033005c29f801d0032217c00f802307da0f9c01386d50f9209d44b287050fa61f54062801a804f145402f4023802e007400c853f10be007c1f38022803f0064174851503be110c15440198002006200dc027123600d42c940198a2a2b5c29b8539098204bc2ab4017803600641f68017003e1f5a01ac2d912e5009e13a881f0b26170407a8645032a0b0200fc3ed0daa142413a87910f561aec3e984af01d6165443b868303a207242f885cb13221d8c16e85aa802f006c00b810d0a420a2c186889507ce1ed200bc019003a085400f80170daa054c01b875305b61f5c2848035004e06040c380c90172043c3c887ab0d761f2433a810b0b9e204c16287ef0cf217a414b8a3313ce1e8201bc3ed003500d616d80a5006e03fc3d3878d013d009e16d8ac1006e03fc07d87cf0f4e1e3408240178032005c00f801b00470fb438280c512ca1d4c05687c8802f006400d801d000e0fb406e83ed00020c7408680a30fae1d4c3c887ab0d7603fc13987d30046005c03080d1095e21dc17182e50392009c3a4876301720efc2e080ed1516029a013c25f1031008e0038023002a10cc14980628047001c06e801505261094031401f87ce) (ReplayFast.packedGroup 6 0x1dd423980f70cca079443c874f01fa042c3e340fd93c61d842848a4f05de19dc4228957001d03de144819c81db03b402b87c681e7008c37040ed8046006437040eb8182031401e40e98a12209206fc24b0079017602e8550807f037c19780c5007d002605e804f0011008602780230f2d001e010800681230084048409d80420272073c0210fed038e01081e881bb00841ac40d580420982068c021069d004e0108602802300842b1400b818a0212004c89b0022004c004800a819f038c06880cf01b603a4239866881a3038c06780e3000203a406d84730cd9033e36780010e2501be060803c80db013c29e406b83f20a82010c00f06d20d9c1b1806f00da01ac01a87a300422682061c2ef0185018e28780628007118c00140c5834a000a060c193000502f620f8002815f117c00140878346000a03cc45d000501c622d800280c31184001405f889e000a02ec44d0005013e2158002809b10bc001404788b2000a021c429000500de1f48002806b0fb4001402f833e000a011c3f3000500861d1839f073a11941a48a1e803f00cc19940158c7e003a006c60f09d6010a003c46500be254423f8603047e05ca001c7d3006a1ce40018765000e1c1400f800d0f920f9c3df841b01a60d241ea8833103d00360018765006a1ce413a801f0fa6001c38287ab0d7600343df83f10dca003c062846506a6207c08185c10b8e0ef41df8645101216fc02f8a6714220232001c0dd0006278c39c4003802a000c3bc80dd04d229a200ac01f000e1c14001877901ba09a43a98273002a1b9406288030b82204c19782d905fa24043ec87c90a060f9c08f87be802b000c3bc80af01b9001e06e80030ef209a409e80210eca001c043832c800f037400380bd006e04cc0a380ed0029008600187790226000c3bc80dd04d2007c54287390042070c40387d30ad219f408b8a4f0fb1008601180030ef2037401082690446018402e8335017a093c073402380061de406e8269049602f419a402181ba000c3bc813d04d2007c0cc810100f21ce416c80870eca142413a8021016e26fc40f81d90b8215a42ec88a0804309d400f850905b2037410a87910d76008402e8071010a1f643a980230822053c092817501a20b1c01e84a30bba092c2b4816d0449008e13a8509110a03f41cd8677102617644228022804309d42848155029610444384003800600bc1f886e4800700d439c802f0dca007c3df80f300061c14069841b10ca19f430680ce800700bc372802101ba007c2938007137e000c3e48107002a078402640038fa61efc1db80f3006a1ce418e802f0dca013c00f80210f561aec001834901aa0304052879b038603ac33e860d0c7a0f34023808c81e7007c25787d281d71efc29080dd003e149c299886508221c1400389bf125e01ec4f68015009b01340308391146a0462010c021003e00d439c87650a12207c2b4867d01d61f4a010c02f0dca003c3b280350e7209d400f85090f561aec3e983eb01d60a3423287c90cee19f401081c906a619142db863d00be0272075c595003d038620d8a5c81bb037401a873881bb1c743e981cd003e12dc05240c988ee003a043c705007e066c17d82f9000e0174043814b12860b2c00a81e10ee1021e06484110e0a001c00f82fd0fb200fc04382f70ea60b6429389ab01ba1ce43df88b701c2270c1ca84c481c309cc05b801f0a061e4435d81c3053617042e4856910262114410867d056624c42a3852b02ce0fe41fb40c98e0a00fc02e80070336055406489ab137e03740794035806a038437240cf87d629b2054c85d05fa03ac29080a88167140428486d510ba0bf407580a9865e153c0dc821d029100d601a87d2808720240464035806a1efc00f84af0692209c3208821150a1c1420d80c707a900d643480b2805f015c00c87d8803f007c3bc80570fb2048c3e9802f0e3a12cc00f877900ae1f643eb87bf00021b941f587c9076e003c54f8827087e134c31c402f803e1de402b87d711fa1f6410a80f915ae14dc097893a803f00d439c80e1022a1c14372802f0f7e031c00f8411006a1ce43eb800f0fa611941a483d50c1e202444c84790946070c3058536805f007c1eb80f6803f045401a87390fae03e429c84fb09f2146415182a1003e0b9c01780f1015207e41fa8335019e010a00fc7d7006a1ce429c84fb05421f4c28b801f0e3a070c15180b707e20fac3df801b0f91045601a8a850e7103de01a873905460aa414482568167211c00a825701dd02b628d8a6905ee235c19882670229024614080ac810324dc45c81ef01ee2652034c4d107a100d608e87bf0fae020418e8091000200d43ec86e50166049c38280d307d6003c3e987c908ca0d4c47b806914721822093c71d02fe03e40ac8536816704743df808100021b943c887ab0fa607341f5800f0f9211941a984b304b61bec557801b06920edc4b787530c72034c0c4858906ee0ebc1fd848b0ac1020608e87bf0fae1de405987d911fa020409487d30e3a049c20880f882532afc07c8ad70a3e22a2040c7d7023a02043df40b38f7e1de405980818dca03343e987790692003c232812908220f543078809104e11e425181c3039a2ab438e8269024214dc11682250a32145c1cb824b010104a61d586d504ea14f429c84a30a2e226400f86430e3a172c14e40b38fa6))) (q (q (ReplayFast.packedGroup 6 0x1fec12983b306e20e3c1098108808b002402a80af00f2018407c8879054213ec142807500ee011204cc6e30d9a0edc04f841b09d612bc482409781321dea049c6eb13d61072004c00900ab025c23e40098196009c3c0806f00121dfc28180550e8a094401b80350dee1ddc08a801480ab009c065878100121dfc25785030ede01bc00780ef099e1b5405180bb04f61a4454380bf00aa175c049834d01c5032e06580d5012e0a8c154828901fe18da04bc0f901be042c19a80eb012e2b2a08ac4af1541027e1a4809e804f00d40118026801319cc00480a18a2e0452036c0a100d901f610a807c807f00fc0364117824201b2082c2150209045655f806c815702ac0364113898201b2087c215098d042e134806c821308ac0364107845201b2081c4c300d90406112806c81ff079403640f983be01b2077c9e300d902f6111806c81770b6c45240a190a214e405e80a0803702ec036801b0dae015c376885101f2130407740bb886e006c36b805711fa1bb437384b3006e1b8c007802188ca02ea00dc6e70042006c036853d145e14e200dc021006a1b8401b86e30a7213ec3cb80ff0da20a8c15080b70386006a07fc1cd003602dc06986cd156200bc4764021806a1b841a480370dc60edc2088021079a03dc3078809011502ee44c80bb0c7103be05e804f122d0356239806c81971f7c02b877a81330004373407f8dc600043de406f80fe1b5a019c06f00661542046c27b05de2302041c00f01321d0434e80230da21cec0418037006a1cdc39a88f3011a191a05cc0b900d902ee1a986150c8a27742c140998132008c368409981aa02ec3938303006e1cdc01a87350d3a1cec041808d0c2e003c04c894c81771cec0778082811b0d241db87ff0c7623dc1e683a9011a032c05d841701b903be01b8737006a1cd40078a45026a185a06ac0190e55020e041872b00ae1d0401180190da1020e39f8023006e00d436887370e6a020c02686f1018e0272041c0350e6a00dc39b80230da21cfc041809d89b6003a041c0b7018e1bc401781550a7214f41cc89408067017c019400d876e0d241e6800d0105004600881ec800f1be438380d5013a1c2c2578509006e003c381846506a600d43808817069222641db863912de046c04185b70c8a0ebc20982ad0362001a04ec86901de005404e853d0a6e013c3c9409d813a1b340078707094600dc00287030de603fc08d40d58e0e1bc406a800e81ef128c29b40d5806a008c01b87010d9a1c0c06684da80c7018c4c380d5099e003a05ac2ef016903be423837901de195203ec07d0fbd03ce1dc84150799039633d800e802316bc00840138a0a141c00940d589c6138404980d480db003c07b872301ca14dc07b872301ca145c28c806d0eb9039625180370e3600d438c83b701ca040438880f30e3d040625180350e3200dc38d80e501fe046c38f40f7806e1c6c01a871901ca1c7c25780f70e2203fc08d800e81ef00dc38d80350e320edc072800f01e7136c43580b711561c3a072c0230d9d01be072806f066503960628332816b225c05a40b38b92171c410880914b502a6259811a814f11942578509110101f6072874080f709d443740758a9a154403e807b04a601d204ec86310d219541bc8a64812b12ec0e680a48093012401186ed00020242024c7810092001600280de80930124048c0350f8d01263ef83490091022e44c800e8093012430b80230dda1d6c01b800f148a1f42024c0230dda1ffc55c870d018e0f54208841b07ca1f92022c55100ea000a00bc0bd012900560768775002a005c3b080f30109005e02480ed0eea0cfc3e08045002d01260768775002a1f143e380f9021202bc19a40178092095419782d9002e1c6412e84450e02003c25986b30f1200dc00287bd0e9e09ec045863908f60d3447980910bbe193a045c5730dc10156457884912b50126287800f099e005c38c84450e0212cc02484e50cb2198432d88450b7a18ec10b821b014e080c0ff80550139012600784cf002e1c6425980490cc2138a024c50f001e133c00b8719096616f410b821b040607fc1c1808b0092211404ec6b30f1200dc06f87bd05b220f42a54049896618e423b404581da1dd400a87c5088a1c043e0800f002e1c6425986b30f12070c0e782a104e213ec29c853715aa131c249803701be02bc02387bd05b20cd42a6835304aa1f1c47484cf0c9e19142ef865901220ec427240158f82005c38c84b3008a1f1c28180150ec202d433b867d0c8a18f40078465099e23a423a835713ad005602287c70f8221740e18014808b03b43ba804501521d82022c0ed0eea00dc3de80230dc202cc29f87c1002e1c64007828d0386073c0e380450e9e0a0c54789ad06062a6c48c404586a61194359878904f6174c07f81eb03ce19441de83bf0abe18b402280490022111c1d88a4b125628aa024c27b08ca0bb452485d10c8609e404e4045808a01240fd801102ae00ca079c0170f8a146c55681050a710216142832f066200cc338816b0a460b3442e8869021d001604280c50009037e1978331018200ca04ac04f0aad005e00b87c700ae1dd413480170f8e015c3ba80f7065e0cd40ef8094802f005c3ba84230215005e07b8851002e03ca04ac22d044a02540b780de81ef03dc3e284c30982155c07ec519017a14e207bc7c101da) (ReplayFast.packedGroup 5 0x45a010c0c5141d00760138009003a1f7425b800f11a201dc3bd802101be09bc01e402784aa008603b877b10d2009c0328637055200a4010832e804f01443738009003a1f7425b8289108e0a8c3e08073006e0bac3e5402190f2008200ec0770ef60074030804d0a7213ec035401d80ee1dec01b87cb006a005401186e701fa031c06f82d9008e003c0028755148a185c30c87ff0d16009c29c801d0a02255a013c411009e243c4bd89570a2e019c013404780ee1dec06f82d901fa13ec14285390a6e2b543b380af094625ec19a849304aa009c287897d001d009e023802680ef0c74015c023006a00aa036c05d057901960f181db0c6d00b60838101005a0192030c02f066900f60368061007901be037803500b101be037877b00ee1cac0668037013a1dda03bc00f00de00243bd8075006e1dda03ac4b3113219042fe834906a6136c054811106b9019609e8064800f0544003404d809a001a039c0db000d009e2a6802680e3154c013405f80be009a036c307004d0186182802680bb0c34013405981da1dd2010c02103f5006602b8019004d01564f8852c80a3014402a82a903b6218c31b405580a203644348636809705540034049926e1ad447140438402080c07340178086005a01fc3530219009e0488059007e009c3f2856b0f7614e2013c0490e820334013891f0fbe12bc1a480b2807f1f7c0248741019a00fc2e485c70ad2202433e882100921d04066805500961f9202ac4af01c1012e2b580f7011500fe02487411006009e02480270b8e202401f807d001d009e3ef80550eb601243a0803f004e012c3c080ad0ed900fe02a875b004e23f401f878080ab015402cc0230dd901563f280490e8200d43ef87c7001e12bc0668164807f02e4057853880070164001402f805e001a010c24f03e9001e00386f700ae1c3400c80230d99001e0078707000e1bd40198021096600d438088990c72191447980888067042c01f40218e0e001c37a870d0a420bf4019800f00ba00d403982470e061c0401f84b30041011608583348057025c3e0400980aa00d406a8015006e008c01581c301fe025c00480450cda1bac1448811054602dc04c404580021ddc3bf8669095e1fac40886410dee208405840098012008c01a801500aa14fc2b58044805700240118035002a015415084fb0056011600d800100d900ae00482a109f60aa4011803500aa0054067828901e200ac03a8029050a1b5443c804501aa024c28480710a9a018421e821312b202f2038c01500e2017c18b803d0a9e026c2648255117612bc04b407580ea153c123824d017901d61258245017901862a8854d0006)) (q (ReplayFast.packedGroup 4 0xd400e800d0002015c037800f08ca008c0098037096600541a4889900ea18e432087cf0d6e1e342ec8821000603cc06f80c7004a00140138a5507aa1d4436a83bb0832001a006c01d001a0254041400d806a020c00e8019001a1f1402d800f0c72191400f400d800600dc0118a5f001e00740e6800100ae01bc259847700f618e436a86450a362ab400688f3092e03ec3a840198032020a00fc001003a23cc1a0401980320072001c00100ae01bc017804d00520eac29c8517021e0e34001401b803a00042598a4c80070e64001401984e60392003c0430119000e026804b0006001a006caad15aa043a000c001003200340388331065e0304020400d801a000200cc00100be003403c801e801b008401e4001804600040378019007500060378059003a00340118001002612ec007825b006e226403f86430036205c08d85f10da60abc191400d80de007401b8059004601fc006801b8002004c257800f06922264053863900561b52006c07f00b2000436986930db2004c00484af010609cc00680a48027006c375400d83a20d2425783b7001a035c3cd841701ba00c4009805480570a2c02e806d057603d40f3803e803b00ac01186e7001e007439d80370f9600d43e0808f000a1d52014c04d0a79009e28d83ab020a2ab2005c0b90016) (q (ReplayFast.packedGroup 3 0x34c25780e88017000c00440078002015c037800300260114001800100ae01bc003898d0b8e20242e485a1018e00740be80c101d6031405589eb00161044027814500a6003401680bd0946070c064400d8002015c03780030496045a005c00100ae01bc001800713d608bc29e84a3001a14f40898103001627ea006c98d0b8e202413a80010a1e00742e089890bb2204c1778049011a237416381af0256003406180810b5a0744068400d91320072003c0090105001604380448007000402b806f003a00340018503001e119400d8645108a00e44aa895712fe0b640348169010a1b541468a81016a071c12e80108007) (ReplayFast.packedGroup 2 0x3006a001400087c50f1e028400b4001800a00d400180090106000402b806f0d6604c4019876104ea1fcc33b867f0bb221143298062800b000c003800100ae001403740078006000402b806f000e00bc0224007800e000402b806f000600ca003c6d5003a001c20d800b0106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261710 : (runProg 6 (evenMask 217) (s2261710,get4 s2261710 0) p2261710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have good : Claims4 f s2261710 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1028,(R u37 Z2294 37),Z3663⟩,⟨(R u71 Z331 71),(R u57 Z1253 57),(R (R Z2616 u52 52) u59 59),Z3878⟩,⟨Z509,Z1585,Z3105,Z3971⟩,⟨Z764,(R u37 Z1907 37),Z3385,Z4078⟩⟩,⟨⟨(R u1 Z43 1),Z1121,Z2359,Z3733⟩,⟨(R u1 Z398 1),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2748,Z3905⟩,⟨Z583,(R (R Z1627 u28 28) u30 30),(R u121 Z3144 121),(R Z4012 u115 115)⟩,⟨Z801,(R u37 (R u7 Z1973 7) 37),Z3456,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1149 7),Z2394,Z3782⟩,⟨Z450,(R (R Z1392 u92 92) u123 123),Z2788,(R Z3928 u114 114)⟩,⟨(R Z673 u30 30),(R u101 (R u65 Z1698 65) 101),Z3225,Z4033⟩,⟨Z859,(R u121 Z2100 121),Z3563,(R Z4134 u114 114)⟩⟩,⟨⟨Z290,(R Z1203 u20 20),(R u108 Z2479 108),Z3832⟩,⟨Z477,Z1557,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3951⟩,⟨(R u7 Z719 7),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3324,Z4056⟩,⟨(R u84 Z902 84),(R (R Z2195 u44 44) u59 59),Z3610,(R Z4160 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1049 u5 5),(R u101 Z2311 101),Z3707⟩,⟨(R u7 Z335 7),(R u121 Z1271 121),(R u37 Z2710 37),Z3882⟩,⟨Z538,Z1590,(R u57 Z3112 57),(R Z3975 u115 115)⟩,⟨(R Z780 u48 48),(R u37 Z1914 37),Z3401,Z4085⟩⟩,⟨⟨(R u65 Z63 65),(R Z1126 u94 94),Z2367,Z3750⟩,⟨(R u65 Z415 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u56 Z2757 56),Z3913⟩,⟨Z605,(R (R Z1631 u28 28) u64 64),Z3166,Z4018⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),Z3491,Z4117⟩⟩,⟨⟨(R u36 Z159 36),(R u71 Z1167 71),(R Z2407 u48 48),Z3787⟩,⟨Z454,(R Z1472 u30 30),Z2806,Z3937⟩,⟨Z685,(R u36 Z1726 36),(R (R Z3234 u59 59) u64 64),Z4037⟩,⟨Z873,Z2112,Z3569,(R Z4140 u48 48)⟩⟩,⟨⟨(R u7 Z305 7),(R u84 Z1219 84),(R u57 Z2497 57),Z3839⟩,⟨Z483,Z1562,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3955 u115 115)⟩,⟨(R u7 Z725 7),(R u37 Z1880 37),Z3333,(R Z4060 u115 115)⟩,⟨Z932,(R u124 (R u108 Z2255 108) 124),Z3614,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1072 u69 69),Z2329,Z3713⟩,⟨(R u7 Z342 7),(R u121 Z1279 121),Z2722,Z3886⟩,⟨Z548,Z1595,(R u57 Z3123 57),Z4000⟩,⟨Z790,(R u101 Z1936 101),Z3434,(R Z4089 u48 48)⟩⟩,⟨⟨Z87,(R u7 Z1135 7),Z2372,Z3755⟩,⟨(R u65 Z428 65),(R (R Z1363 u28 28) u59 59),(R u56 Z2765 56),Z3920⟩,⟨Z628,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z3183 u30 30) u58 58),Z4023⟩,⟨(R u1 Z825 1),(R u56 (R u36 Z2030 36) 56),Z3505,(R Z4121 u114 114)⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1174 71),Z2420,Z3801⟩,⟨Z458,(R Z1496 u94 94),(R u56 Z2813 56),Z3942⟩,⟨(R Z702 u94 94),(R (R Z1759 u100 100) u114 114),(R (R Z3260 u123 123) u128 128),Z4042⟩,⟨Z884,(R (R Z2141 u44 44) u58 58),Z3575,Z4146⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1235,(R u121 Z2532 121),Z3861⟩,⟨Z488,Z1568,(R u57 Z2926 57),Z3962⟩,⟨(R u71 Z740 71),(R u101 Z1892 101),Z3339,Z4066⟩,⟨(R u84 Z945 84),(R u124 (R u108 Z2265 108) 124),Z3619,(R u84 Z945 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1100 u30 30),Z2347,Z3719⟩,⟨(R u71 Z368 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2738 101),Z3898⟩,⟨(R (R Z570 u28 28) u44 44),Z1603,(R u121 Z3137 121),Z4008⟩,⟨Z797,(R u101 Z1941 101),Z3443,(R Z4093 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1143 7),Z2376,Z3775⟩,⟨Z443,(R Z1388 u92 92),Z2770,Z3924⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4027 u48 48)⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),Z3528,Z4130⟩⟩,⟨⟨(R Z269 u5 5),(R u56 Z1191 56),(R u108 Z2462 108),Z3826⟩,⟨Z469,Z1553,(R (R Z2855 u115 115) u120 120),Z3946⟩,⟨(R u7 Z707 7),(R u36 Z1825 36),Z3318,Z4048⟩,⟨(R u84 Z891 84),Z2170,Z3589,(R Z4152 u48 48)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1245 57),(R (R Z2565 u52 52) u58 58),Z3874⟩,⟨Z497,Z1581,(R u121 Z2940 121),Z3966⟩,⟨(R u71 Z748 71),(R u101 Z1899 101),Z3375,(R Z4072 u48 48)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u37 Z2278 37),Z3654,(R u116 (R u84 Z1009 84) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1032,Z2299,Z3665⟩,⟨(R u71 Z332 71),(R u121 Z1265 121),(R (R Z2618 u52 52) u59 59),Z3879⟩,⟨Z512,Z1586,(R u57 Z3106 57),Z3972⟩,⟨Z770,(R u37 Z1909 37),Z3386,Z4082⟩⟩,⟨⟨(R u1 Z45 1),(R Z1123 u94 94),Z2361,Z3739⟩,⟨(R u1 Z402 1),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2753,Z3906⟩,⟨(R Z593 u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3149 121),Z4015⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),Z3458,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1158 71),Z2401,Z3783⟩,⟨Z451,Z1447,Z2799,(R Z3929 u115 115)⟩,⟨(R Z675 u30 30),(R u101 (R u65 Z1703 65) 101),Z3231,Z4034⟩,⟨Z864,(R u121 Z2102 121),Z3564,(R Z4135 u115 115)⟩⟩,⟨⟨Z293,(R u84 Z1209 84),(R Z2485 u128 128),Z3833⟩,⟨Z478,Z1558,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3952⟩,⟨(R u7 Z720 7),(R u37 Z1873 37),Z3325,Z4057⟩,⟨(R u84 Z904 84),(R u108 Z2203 108),Z3611,(R Z4161 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1051,(R u101 Z2317 101),Z3708⟩,⟨(R u7 Z338 7),(R u121 Z1274 121),(R u37 Z2714 37),Z3883⟩,⟨Z541,Z1591,(R u57 Z3116 57),Z3978⟩,⟨Z785,(R u37 Z1915 37),Z3427,Z4086⟩⟩,⟨⟨(R u65 Z66 65),(R Z1127 u94 94),Z2369,Z3752⟩,⟨(R u65 Z418 65),Z1341,Z2758,Z3914⟩,⟨Z609,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3179 u58 58) u64 64),Z4019⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),Z3495,(R Z4118 u48 48)⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1169 71),Z2411,Z3789⟩,⟨Z455,Z1487,(R u56 Z2807 56),Z3938⟩,⟨(R Z699 u94 94),(R u36 Z1727 36),(R Z3237 u59 59),Z4039⟩,⟨Z881,Z2117,Z3570,(R Z4141 u114 114)⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1220 84),(R u57 Z2499 57),Z3840⟩,⟨Z484,Z1563,(R u57 Z2923 57),Z3958⟩,⟨(R u71 Z733 71),(R u37 Z1885 37),Z3335,Z4063⟩,⟨Z935,(R u124 (R u108 Z2259 108) 124),Z3615,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1075 u69 69),Z2335,Z3715⟩,⟨(R u7 Z344 7),(R u121 Z1280 121),(R u101 Z2729 101),Z3895⟩,⟨Z551,Z1597,(R u57 Z3124 57),Z4002⟩,⟨Z794,(R u101 Z1937 101),Z3437,(R Z4090 u48 48)⟩⟩,⟨⟨Z88,(R u7 Z1137 7),Z2373,Z3756⟩,⟨(R u65 Z431 65),(R (R Z1364 u28 28) u59 59),(R u56 Z2766 56),Z3921⟩,⟨Z631,(R (R Z1657 u92 92) u128 128),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4024⟩,⟨(R u1 Z827 1),(R (R Z2060 u100 100) u120 120),Z3519,(R Z4122 u115 115)⟩⟩,⟨⟨Z247,(R u71 Z1175 71),Z2427,Z3803⟩,⟨Z459,(R Z1497 u94 94),(R u56 Z2815 56),Z3943⟩,⟨(R Z703 u94 94),(R u36 Z1773 36),(R (R Z3262 u123 123) u128 128),(R Z4043 u48 48)⟩,⟨(R Z885 u20 20),(R Z2142 u58 58),Z3577,(R (R Z4147 u48 48) u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1239 57),(R (R Z2537 u114 114) u115 115),Z3866⟩,⟨Z490,Z1569,(R u57 Z2927 57),Z3963⟩,⟨(R u71 Z742 71),(R u101 Z1895 101),Z3341,Z4069⟩,⟨(R u84 Z948 84),(R u124 (R u108 Z2268 108) 124),Z3620,(R u84 Z948 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1102 u30 30),Z2348,Z3721⟩,⟨Z386,(R (R Z1312 u28 28) u58 58),(R u101 Z2740 101),Z3902⟩,⟨(R (R Z571 u28 28) u44 44),Z1604,(R u121 Z3138 121),Z4009⟩,⟨Z798,Z1958,Z3445,(R Z4094 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1145 7),Z2377,Z3776⟩,⟨Z444,(R (R Z1389 u92 92) u123 123),Z2771,(R Z3925 u48 48)⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1677 1) 37),(R (R Z3209 u94 94) u122 122),(R Z4028 u114 114)⟩,⟨(R u65 Z847 65),(R u57 Z2074 57),Z3531,Z4131⟩⟩,⟨⟨(R Z270 u5 5),(R u56 Z1197 56),(R u108 Z2466 108),Z3827⟩,⟨Z472,Z1554,(R u56 Z2862 56),Z3947⟩,⟨(R u7 Z710 7),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3319,Z4049⟩,⟨(R u84 Z892 84),(R (R Z2191 u44 44) u59 59),Z3591,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1248 57),(R (R Z2567 u52 52) u58 58),Z3875⟩,⟨Z499,Z1582,(R u121 Z2941 121),Z3967⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z3380,(R Z4073 u114 114)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z2284 37),Z3656,(R (R u84 Z1017 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1044 u5 5),(R u101 Z2304 101),Z3666⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1268 121),(R (R Z2619 u52 52) u59 59),Z3880⟩,⟨Z519,Z1588,(R u57 Z3110 57),(R Z3973 u48 48)⟩,⟨Z772,(R u37 Z1910 37),Z3388,Z4083⟩⟩,⟨⟨Z61,(R Z1124 u94 94),Z2362,Z3745⟩,⟨(R u1 Z405 1),(R (R Z1338 u92 92) u122 122),(R u56 Z2754 56),Z3908⟩,⟨Z599,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3150 121),Z4016⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),Z3469,Z4115⟩⟩,⟨⟨Z141,(R u71 Z1163 71),(R Z2404 u48 48),Z3784⟩,⟨Z452,(R Z1469 u30 30),(R (R Z2800 u114 114) u120 120),(R Z3930 u115 115)⟩,⟨(R Z678 u30 30),(R u101 (R u65 Z1704 65) 101),(R (R Z3232 u59 59) u64 64),Z4035⟩,⟨Z869,(R u121 Z2106 121),Z3566,Z4138⟩⟩,⟨⟨(R Z295 u69 69),Z1210,(R u57 Z2490 57),Z3835⟩,⟨Z480,Z1559,(R u56 (R Z2882 u52 52) 56),(R Z3953 u48 48)⟩,⟨(R u7 Z722 7),(R u37 Z1875 37),Z3328,(R Z4058 u48 48)⟩,⟨Z907,(R Z2222 u123 123),Z3612,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1054,(R u101 Z2320 101),Z3710⟩,⟨(R u7 Z339 7),(R u121 Z1276 121),(R u37 Z2716 37),Z3884⟩,⟨Z546,Z1592,(R u57 Z3117 57),Z3979⟩,⟨Z787,(R u101 Z1933 101),Z3432,Z4087⟩⟩,⟨⟨(R u65 Z67 65),(R Z1128 u94 94),Z2370,Z3753⟩,⟨(R u65 Z422 65),Z1355,Z2762,Z3918⟩,⟨(R Z621 u5 5),(R (R Z1653 u92 92) u94 94),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4020⟩,⟨(R u1 Z821 1),Z2011,Z3500,(R Z4119 u48 48)⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1171 71),Z2414,Z3791⟩,⟨Z456,(R Z1494 u94 94),(R u56 Z2808 56),Z3939⟩,⟨Z700,(R u36 Z1728 36),(R (R Z3258 u123 123) u128 128),Z4040⟩,⟨Z882,(R (R Z2138 u44 44) u58 58),Z3572,(R Z4142 u115 115)⟩⟩,⟨⟨(R u7 Z315 7),Z1222,(R u57 Z2503 57),Z3841⟩,⟨Z485,Z1565,(R u57 Z2924 57),Z3959⟩,⟨(R u71 Z736 71),(R u37 (R Z1888 u5 5) 37),Z3337,Z4064⟩,⟨(R Z938 u20 20),(R u124 (R u108 Z2261 108) 124),Z3616,(R Z938 u20 20)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,Z2336,Z3716⟩,⟨(R u71 Z362 71),Z1288,(R u101 Z2732 101),Z3896⟩,⟨Z557,Z1598,(R u121 Z3132 121),Z4004⟩,⟨Z795,(R u101 Z1939 101),Z3439,(R Z4091 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1139 7),Z2374,Z3757⟩,⟨Z436,(R (R Z1365 u28 28) u59 59),(R u56 Z2767 56),Z3922⟩,⟨Z635,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z3205 u122 122) u128 128),Z4025⟩,⟨(R u1 Z830 1),Z2064,Z3524,(R Z4123 u115 115)⟩⟩,⟨⟨Z261,Z1182,Z2430,Z3805⟩,⟨Z460,(R Z1498 u94 94),Z2817,Z3944⟩,⟨(R Z704 u94 94),(R (R Z1814 u100 100) u115 115),(R Z3263 u123 123),(R Z4044 u114 114)⟩,⟨(R Z887 u20 20),(R (R Z2143 u44 44) u58 58),Z3578,(R (R Z4148 u48 48) u115 115)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1242 57),(R (R Z2562 u52 52) u58 58),Z3868⟩,⟨Z493,Z1579,(R u57 Z2928 57),Z3964⟩,⟨(R u71 Z745 71),(R u101 Z1896 101),Z3372,Z4070⟩,⟨(R Z969 u115 115),(R u108 (R Z2271 u100 100) 108),Z3652,(R Z969 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1103,(R Z2353 u48 48),Z3722⟩,⟨(R u1 Z389 1),(R (R Z1313 u30 30) u58 58),(R u101 Z2742 101),Z3903⟩,⟨(R (R Z572 u28 28) u44 44),Z1606,(R u121 Z3142 121),(R Z4010 u48 48)⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),Z3446,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1146 7),Z2380,Z3778⟩,⟨Z446,(R (R Z1390 u92 92) u123 123),Z2772,(R Z3926 u48 48)⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4029 u115 115)⟩,⟨(R u65 Z849 65),(R u57 Z2076 57),Z3534,Z4132⟩⟩,⟨⟨Z287,(R u56 Z1198 56),(R u108 Z2468 108),Z3829⟩,⟨Z473,Z1555,(R u56 Z2869 56),Z3949⟩,⟨(R u7 Z713 7),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3321,Z4052⟩,⟨Z895,(R (R Z2193 u44 44) u59 59),Z3593,(R Z4156 u114 114)⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1250 57),Z2607,Z3876⟩,⟨Z500,Z1583,(R u121 Z2944 121),Z3969⟩,⟨Z758,(R u101 (R Z1904 u69 69) 101),Z3382,(R Z4074 u115 115)⟩,⟨Z1023,(R u37 Z2285 37),Z3658,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1046 u5 5),(R u101 Z2310 101),Z3670⟩,⟨Z334,(R u121 Z1270 121),Z2700,Z3881⟩,⟨Z523,Z1589,(R u57 Z3111 57),(R Z3974 u114 114)⟩,⟨Z775,(R u37 Z1912 37),Z3390,Z4084⟩⟩,⟨⟨(R u65 Z62 65),Z1125,Z2365,Z3746⟩,⟨Z410,(R (R Z1339 u94 94) u122 122),(R u56 Z2755 56),Z3910⟩,⟨Z602,(R (R Z1630 u30 30) u64 64),Z3158,Z4017⟩,⟨Z809,(R u101 (R u71 Z1997 71) 101),Z3488,Z4116⟩⟩,⟨⟨(R u36 Z156 36),(R u71 Z1165 71),(R Z2406 u48 48),Z3786⟩,⟨Z453,(R Z1470 u30 30),(R (R Z2802 u114 114) u120 120),Z3936⟩,⟨Z680,(R u36 Z1724 36),(R (R Z3233 u59 59) u64 64),Z4036⟩,⟨Z871,(R u121 Z2109 121),Z3568,Z4139⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1213 84),(R u57 Z2493 57),Z3837⟩,⟨Z482,Z1560,(R (R u56 Z2883 56) u64 64),(R Z3954 u114 114)⟩,⟨(R u7 Z723 7),(R u37 Z1879 37),Z3331,(R Z4059 u114 114)⟩,⟨Z917,(R u124 (R u108 Z2252 108) 124),Z3613,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1058,Z2325,Z3712⟩,⟨(R u7 Z340 7),(R u121 Z1277 121),(R u37 Z2719 37),Z3885⟩,⟨Z547,Z1594,(R u57 Z3118 57),Z3999⟩,⟨Z788,(R u101 Z1934 101),Z3433,Z4088⟩⟩,⟨⟨(R u65 Z69 65),Z1129,Z2371,Z3754⟩,⟨(R u65 Z424 65),Z1358,(R u56 Z2764 56),Z3919⟩,⟨(R Z625 u5 5),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4021⟩,⟨(R u1 Z823 1),(R u56 (R u36 Z2023 36) 56),Z3501,(R Z4120 u114 114)⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1172 71),Z2418,Z3792⟩,⟨Z457,(R Z1495 u94 94),(R u56 Z2811 56),Z3941⟩,⟨(R Z701 u94 94),Z1729,(R (R Z3259 u123 123) u128 128),Z4041⟩,⟨Z883,(R (R Z2140 u44 44) u58 58),Z3574,Z4145⟩⟩,⟨⟨(R u7 Z316 7),(R u84 Z1225 84),(R u57 Z2506 57),Z3854⟩,⟨Z486,Z1566,(R u57 Z2925 57),Z3961⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),Z3338,Z4065⟩,⟨(R Z940 u20 20),(R u108 Z2262 108),Z3617,(R Z940 u20 20)⟩⟩⟩,⟨⟨⟨Z35,(R Z1098 u30 30),Z2346,Z3718⟩,⟨(R u71 Z365 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2736 101),Z3897⟩,⟨(R (R Z569 u28 28) u44 44),Z1600,(R u121 Z3136 121),Z4007⟩,⟨Z796,(R u101 Z1940 101),Z3441,(R Z4092 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1141 7),Z2375,Z3763⟩,⟨Z440,(R Z1367 u59 59),(R u56 Z2768 56),Z3923⟩,⟨Z644,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4026⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),Z3525,Z4129⟩⟩,⟨⟨Z264,Z1184,Z2432,Z3823⟩,⟨Z467,Z1499,Z2847,Z3945⟩,⟨Z705,(R u36 Z1819 36),Z3317,(R Z4045 u115 115)⟩,⟨(R Z888 u20 20),(R u108 Z2156 108),Z3579,(R Z4151 u48 48)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1244 57),(R (R Z2563 u52 52) u58 58),Z3873⟩,⟨Z496,Z1580,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3965⟩,⟨(R u71 Z746 71),(R u101 Z1898 101),Z3373,Z4071⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2276,Z3653,(R u116 (R u84 Z1000 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1112,Z2358,Z3724⟩,⟨(R u1 Z392 1),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2745 101),Z3904⟩,⟨(R u108 Z579 108),Z1614,(R u121 Z3143 121),(R Z4011 u114 114)⟩,⟨Z800,(R u37 (R u7 Z1971 7) 37),Z3452,Z4101⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1148 7),Z2382,Z3780⟩,⟨Z447,(R (R Z1391 u92 92) u123 123),Z2773,(R Z3927 u114 114)⟩,⟨Z663,(R u101 (R u65 Z1692 65) 101),Z3211,Z4032⟩,⟨(R u65 Z856 65),(R u57 Z2080 57),Z3545,(R Z4133 u48 48)⟩⟩,⟨⟨Z289,(R u56 Z1202 56),(R u108 Z2474 108),Z3830⟩,⟨Z476,Z1556,(R u56 Z2875 56),Z3950⟩,⟨(R u7 Z714 7),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3322,Z4055⟩,⟨(R u84 Z901 84),(R (R Z2194 u44 44) u59 59),Z3596,(R Z4157 u114 114)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1251 57),(R (R Z2615 u52 52) u59 59),Z3877⟩,⟨Z503,Z1584,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3970⟩,⟨Z761,Z1905,Z3384,Z4077⟩,⟨Z1025,(R u37 Z2291 37),Z3661,Z1025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261710 ok2261710)
