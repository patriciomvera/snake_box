import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136350985551916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 869299194305118384) (lf 13872528070709319761976)) (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 1712335) (lf 3162395)) (node (lf 100615985504407) (lf 105015777091735) (lf 1117015867454570696) (lf 3457383)) (node (lf 18143888220177) (lf 68723570860061) (lf 131407277777063) (lf 100065759117336))) (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 13758963909) (lf 2089198)) (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 62125695672361) (lf 14698569875) (lf 3375413)) (node (lf 88520954929301) (lf 31339772715033) (lf 53332555767837) (lf 3473785)) (node (lf 106113677893777) (lf 106115557138605) (lf 16712016103) (lf 94568469331996))) (node (node (node (lf 319495) (lf 17047142454) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 99135754527527676485877828) (lf 3227907)) (node (node (lf 14161207443) (lf 14362001492) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 972895731106496662) (lf 3522881)) (node (lf 102814874558611) (lf 101717107875993) (lf 53332690051153) (lf 10470088732)) (node (lf 11476983971) (lf 35738356211759) (lf 16980484301) (lf 138548935098396))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 97318390292645) (lf 1794243) (lf 3211535)) (node (node (lf 99516339658901) (lf 17047486560) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447589) (lf 48933972287513) (lf 3391829)) (node (lf 8117414157133615890572) (lf 1414164371881812010) (lf 15906709669) (lf 688135)) (node (lf 99517413531813) (lf 7084410014100092207262) (lf 111225898279995991999184944) (lf 136350717116456)))) (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 869298094524989600) (lf 16711876792)) (node (node (lf 9961593105864873607174) (lf 1597552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 62127843418185) (lf 3375401)) (node (lf 6715326495144419672198) (lf 855785096552530086) (lf 1794139) (lf 3309935)) (node (lf 53330676293661) (lf 35738221912093) (lf 1071984270166999238) (lf 13087473688))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (lf 57727112241161) (lf 918844288368394372) (lf 17114710206)) (node (node (lf 14026940553) (lf 17047289928) (lf 14026940553) (lf 14026940553)) (lf 62125695639569) (lf 12544200349672429617172) (lf 3408183)) (node (lf 119307817394325) (lf 35737953542169) (lf 123709890977949) (lf 3219847)) (node (lf 123708011454609) (lf 139101174472877) (lf 136904835915945) (lf 105563585773596))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 119310502125765) (lf 3416479)) (node (node (lf 29138736029715) (lf 16643981396) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 53332287348821) (lf 3211591)) (node (lf 981886983952621714) (lf 106115288703129) (lf 106390194929469984315408416) (lf 12080021511)) (node (lf 1351717) (lf 140200686117051) (lf 138554371571884) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 12885590080) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125901) (lf 7315496973) (lf 3326223)) (node (node (lf 810731505810817156) (lf 16643981424) (lf 810731505810817156) (lf 810731505810817156)) (lf 846777897163571364) (lf 66526963769369) (lf 3539287)) (node (lf 6375596059) (lf 105015911276699) (lf 127558517031076) (lf 917511)) (node (lf 12148088997) (lf 35738356260921) (lf 111225898279994892218925104) (lf 100067101294636)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1630403) (lf 14020102025498287898684)) (node (node (lf 1302663) (lf 16913031292) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 62127843385361) (lf 3506473)) (node (lf 1253401) (lf 855784546461073558) (lf 14832853147) (lf 3441009)) (node (lf 53330676293649) (lf 68723570745373) (lf 1908841) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 12214460470) (lf 11074117765) (lf 11074117765)) (lf 89464347826474012186542088) (lf 98531217821735768159698950) (lf 70926889394241)) (node (node (lf 7674638256168252833928) (lf 15435874383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 1540282755513507862) (lf 3522871)) (node (lf 7969822190145161576584) (lf 66524816023577) (lf 139103322218653) (lf 3441021)) (node (lf 8265006124671490523280) (lf 139100905971869) (lf 15638012073) (lf 10469629980))) (node (node (node (lf 40133852209157) (lf 117660227125306) (lf 40133852209157) (lf 40133852209157)) (lf 102816082665643) (lf 119310502125705) (lf 3522821)) (node (node (lf 46731190542357) (lf 14362214486) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 66526963769431) (lf 3424585)) (node (lf 85837127663781805736230924) (lf 136901614280857) (lf 123709823778976) (lf 12482723847)) (node (lf 24741763391493) (lf 140200686117039) (lf 62129856897071) (lf 13087604776))) (node (node (node (lf 7379454317793297612932) (lf 12885819456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709974640019669132) (lf 15906480325) (lf 3277079)) (node (node (lf 30238650343447) (lf 17047683192) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 123709622509721) (lf 3342687)) (node (lf 12819112095) (lf 1548349) (lf 1612349146718330950) (lf 16912449543)) (node (lf 11611185285) (lf 96718788228421268288241712) (lf 15168323762) (lf 13087637548)))) (node (node (node (node (lf 872488965) (lf 117659824472116) (lf 872488965) (lf 872488965)) (lf 6715398561535624495238) (lf 46734412161093) (lf 16980345020)) (node (node (lf 1187857) (lf 13893173320) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 1008921229322191048) (lf 3457325)) (node (lf 84628054252200188107210772) (lf 31339772813337) (lf 53332555817045) (lf 3539313)) (node (lf 106113677910169) (lf 139100906021045) (lf 57731273269289) (lf 136349643374616))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 70926084087873)) (node (node (lf 10403094675) (lf 16912449615) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 119311441748119) (lf 3408193)) (node (lf 32437539397651) (lf 101717107974297) (lf 53332690034775) (lf 3383707)) (node (lf 11208532131) (lf 1564735) (lf 1941613) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 136351925076026) (lf 40134926016521) (lf 40134926016521)) (lf 102266259726498) (lf 8560262142083443769480) (lf 3178765)) (node (node (lf 46731190509573) (lf 126458870415456) (lf 46731190509573) (lf 46731190509573)) (lf 103916265447603) (lf 66526426882073) (lf 3162443)) (node (lf 8117288054694580748428) (lf 7084382990303170461848) (lf 1859747) (lf 1597575)) (node (lf 11342749859) (lf 140200551866543) (lf 131407076245678) (lf 11274977320))) (node (node (node (lf 9887797112474236461060) (lf 13422362691) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243495) (lf 663631) (lf 3424537)) (node (lf 47832447049751) (lf 1396149973103861782) (lf 136904298930377) (lf 3490145)) (node (lf 1318945) (lf 68723839311931) (lf 131407277777123) (lf 85772107743256)) (node (lf 30239321546787) (lf 96718788228420168508112928) (lf 1024085) (lf 117659287601196))))) (node (node (node (node (node (lf 1106053) (lf 138550008840236) (lf 1106053) (lf 1106053)) (lf 30239724199971) (lf 869299194305118368) (lf 136904835801273)) (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 1695943) (lf 3391773)) (node (lf 118209782161559) (lf 105015642841255) (lf 1008925627905540248) (lf 3506535)) (node (lf 35736342732825) (lf 35738221977645) (lf 131407143526599) (lf 102264782405656))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 57727112241189) (lf 112713432342661) (lf 17114710206)) (node (node (lf 11879456909) (lf 13422690376) (lf 11879456909) (lf 11879456909)) (lf 62126769446957) (lf 981902380672499858) (lf 3391797)) (node (lf 84122774184073) (lf 66524279136297) (lf 53332555702301) (lf 3506553)) (node (lf 123705863938193) (lf 106115557138589) (lf 15638257865) (lf 98966515908636))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 1400875) (lf 99135754527523827993837576) (lf 3252619)) (node (node (lf 12013756563) (lf 15033172052) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 118761685827734) (lf 3547567)) (node (lf 120409073885339) (lf 136901614297257) (lf 53332689952801) (lf 11275395112)) (node (lf 12013854883) (lf 35738356211743) (lf 16980484269) (lf 17046929436))) (node (node (node (lf 110512261111941) (lf 109964048269376) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577771) (lf 119860593524930) (lf 3244303)) (node (node (lf 99516071190661) (lf 136354877866086) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447573) (lf 66526426865689) (lf 3539285)) (node (lf 2214846487) (lf 1414164371881811994) (lf 15906414757) (lf 1106004)) (node (lf 95119098552453) (lf 9371810785588751483038) (lf 111225344864161882050265136) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 565315) (lf 136904768684216)) (node (node (lf 1187975) (lf 16643981379) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 62128917192781) (lf 3408169)) (node (lf 7895918115861830975622) (lf 855785096552530070) (lf 6376104027) (lf 3342703)) (node (lf 35736342700049) (lf 68723839311917) (lf 1071984270166999206) (lf 109961363914776))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 57727112224777) (lf 1630279) (lf 70926889590897)) (node (node (lf 11879587985) (lf 688207) (lf 11879587985) (lf 11879587985)) (lf 62126769446929) (lf 1761367) (lf 3424567)) (node (lf 6789122479188201341064) (lf 31339638497305) (lf 139103053766813) (lf 3375485)) (node (lf 7084274890716363292816) (lf 139101174472861) (lf 128108608430249) (lf 10469531676))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 110514274869385) (lf 3449251)) (node (node (lf 46730922074131) (lf 16912449620) (lf 46730922074131) (lf 46730922074131)) (lf 12282388643) (lf 48934106603593) (lf 3227975)) (node (lf 1286173) (lf 136902151184565) (lf 123709823844560) (lf 12080701492)) (node (lf 24741763391523) (lf 106115691372719) (lf 1957999) (lf 102265856147496))) (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 130304812916909) (lf 14832771277) (lf 3490065)) (node (node (lf 1237015) (lf 16912449648) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 66526426767385) (lf 3211615)) (node (lf 6375596055) (lf 855787295844221098) (lf 129757540286628) (lf 1106032)) (node (lf 11342749829) (lf 35738356260897) (lf 1859795) (lf 102266124582956)))) (node (node (node (node (lf 1597603) (lf 12080242740) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 1728707) (lf 139104127525053)) (node (node (lf 1433735) (lf 2080835) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 62128917192721) (lf 3522857)) (node (lf 18143619768341) (lf 1515577) (lf 14698569883) (lf 3457393)) (node (lf 88521357631641) (lf 106115557187765) (lf 66528037642343) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 13893025846) (lf 13221601413) (lf 13221601413)) (lf 89464347826477860678582280) (lf 127008023060679) (lf 70926621089889)) (node (node (lf 1812127763) (lf 1695856) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 1540279456911376406) (lf 3359035)) (node (lf 7969822190145161560200) (lf 66524279021593) (lf 139103053652125) (lf 3473789)) (node (lf 1335331) (lf 139100905906333) (lf 136904835670185) (lf 13892812828))) (node (node (node (lf 40134925950981) (lf 123157785346106) (lf 40134925950981) (lf 40134925950981)) (lf 102815948431523) (lf 8560262142083443769540) (lf 3547567)) (node (node (lf 29138736029701) (lf 136353804124246) (lf 29138736029701) (lf 29138736029701)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3457353)) (node (lf 121506840682651) (lf 136902151184553) (lf 123709555343520) (lf 12483354682)) (node (lf 29139809902597) (lf 140200686117023) (lf 13503521126143666798638) (lf 109962437656616))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 13758931085) (lf 3326231)) (node (node (lf 47830836387863) (lf 17047715964) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 136903762043081) (lf 3408225)) (node (lf 10671579287) (lf 35738222026805) (lf 1612349146718330918) (lf 16912539772)) (node (lf 12148056197) (lf 96718788228421268288241696) (lf 1024121) (lf 109962706092076)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 46734143692805) (lf 139104060407996)) (node (node (lf 1140957193) (lf 13422461000) (lf 1140957193) (lf 1140957193)) (lf 62126769446959) (lf 941365585509941392) (lf 3522861)) (node (lf 84628054252196339615170568) (lf 35737953558569) (lf 53332555816989) (lf 3252619)) (node (lf 123705863954585) (lf 103916399599773) (lf 66528037642313) (lf 138548666662936))) (node (node (node (lf 7231862348606289805445) (lf 12214730806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 1646665) (lf 3162371)) (node (node (lf 12013707411) (lf 16913129596) (lf 12013707411) (lf 12013707411)) (lf 864788446912544912) (lf 119311441649815) (lf 3440961)) (node (lf 50031738724379) (lf 136901614297269) (lf 53332690001951) (lf 10200743943)) (node (lf 11476967587) (lf 35738356244535) (lf 62129722712109) (lf 126454307012636))) (node (node (node (lf 40134926082057) (lf 138550948364346) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 8560262142083443753096) (lf 3195149)) (node (node (lf 46732801187861) (lf 15033303136) (lf 46732801187861) (lf 46732801187861)) (lf 101716973740197) (lf 53332287332425) (lf 3195211)) (node (lf 8117414157133615939732) (lf 9150449853405433495704) (lf 15504007331) (lf 13422362631)) (node (lf 99517413499043) (lf 140200551866527) (lf 139654017433774) (lf 117659019165736))) (node (node (node (lf 9887797121270329483268) (lf 13423370312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 647239) (lf 3473689)) (node (lf 84023517546408279781031942) (lf 1396146674501730326) (lf 123709622395033) (lf 3514795)) (node (lf 18144022470681) (lf 33539064504365) (lf 128108608643271) (lf 92369177608216)) (node (lf 56627600613411) (lf 106115691421881) (lf 1024053) (lf 123156845821996))))) (node (node (node (node (node (lf 1204357) (lf 17047060524) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 869299194305052832) (lf 16712007896)) (node (node (lf 918820095555379332) (lf 15033983072) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 1958095) (lf 3522845)) (node (lf 118209782145171) (lf 105015642841239) (lf 1117015867454570648) (lf 3539303)) (node (lf 53328528777241) (lf 35738221977629) (lf 131407143526567) (lf 105563317338136))) (node (node (node (lf 4630814725) (lf 17047126068) (lf 4630814725) (lf 4630814725)) (lf 57727649128487) (lf 13490495621) (lf 2089150)) (node (node (lf 10805715081) (lf 136352864600136) (lf 10805715081) (lf 10805715081)) (lf 35737416572945) (lf 6241820741) (lf 3473717)) (node (lf 119307280507029) (lf 66524279136281) (lf 68725987057693) (lf 3539321)) (node (lf 106113677861009) (lf 139101174472885) (lf 15638257833) (lf 100066027552796))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 99135754527527676485877768) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 15435874388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 118211594469526) (lf 3178821)) (node (lf 120409073868947) (lf 136901614297241) (lf 106390194929471084095537184) (lf 11543085063)) (node (lf 15235113123) (lf 34638576148527) (lf 15906480301) (lf 94569274638376))) (node (node (node (lf 92919001391241) (lf 12885549120) (lf 92919001391241) (lf 92919001391241)) (lf 95119232770189) (lf 5436448837) (lf 3260687)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 101716973625493) (lf 66526963769417) (lf 3359063)) (node (lf 4228128799) (lf 105016045559979) (lf 129757943185604) (lf 14362402902)) (node (lf 11611218085) (lf 9371810785588483047582) (lf 111225898279995991998988336) (lf 17047027752)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 581699) (lf 136904768684216)) (node (node (lf 1302673) (lf 16644595832) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 62128917192777) (lf 3424553)) (node (lf 7896026202252887867526) (lf 828762948696850582) (lf 6376087579) (lf 3375473)) (node (lf 53328528744465) (lf 68723839311901) (lf 1044962122311188646) (lf 10201194520))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 89462576903014139050622984) (lf 56630687899719) (lf 70926889525345)) (node (node (lf 14027071633) (lf 1695828) (lf 14027071633) (lf 14027071633)) (lf 97318524526761) (lf 52232641372183) (lf 3473719)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 139103322218701) (lf 3391869)) (node (lf 8264866511433774596240) (lf 103915996946589) (lf 16712016073) (lf 13087506460))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 32438747488291) (lf 119311039013063) (lf 3482023)) (node (node (lf 15944596496389) (lf 2080852) (lf 15944596496389) (lf 15944596496389)) (lf 12282388627) (lf 48934106603545) (lf 3342663)) (node (lf 85837127537679366701088780) (lf 101716973658265) (lf 1013430876934635680) (lf 12214255623)) (node (lf 29139809902627) (lf 106115691372703) (lf 62129856929895) (lf 105564391079976))) (node (node (node (lf 7379382255801213173892) (lf 123158187999296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6936768500368374268044) (lf 15906513101) (lf 3358995)) (node (node (lf 30238247673875) (lf 2080880) (lf 30238247673875) (lf 30238247673875)) (lf 828761849185206420) (lf 123709622509769) (lf 3244383)) (node (lf 10805829787) (lf 855787295844221082) (lf 129757942939812) (lf 16643981319)) (node (lf 99517413499013) (lf 70922862583869) (lf 1859763) (lf 105564659515436)))) (node (node (node (node (lf 873787397950718084) (lf 13893009460) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 1859779) (lf 16980476124)) (node (node (lf 1433759) (lf 2080963) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 123709085556937) (lf 3391789)) (node (lf 13745439023113) (lf 35737953558581) (lf 120960977617050) (lf 3482023)) (node (lf 106113677910173) (lf 103916399665325) (lf 62129454243913) (lf 126454038577176))) (node (node (node (lf 11074183301) (lf 12214501430) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678565896) (lf 7896134315035445444742) (lf 70926621089857)) (node (node (lf 1234000593027235859) (lf 16643981391) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751766673) (lf 12617996333166656798742) (lf 3391803)) (node (lf 1269787) (lf 106115288719541) (lf 1135030266232520908) (lf 3506557)) (node (lf 2617548835) (lf 7084401006900703232156) (lf 1117020816129196200) (lf 10469670940))) (node (node (node (lf 22541666230281) (lf 126456320278586) (lf 22541666230281) (lf 22541666230281)) (lf 95669055742114) (lf 7969930299079227113608) (lf 3383707)) (node (node (lf 46730922074117) (lf 138552827412566) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 66526426882121) (lf 3490121)) (node (lf 121506572230805) (lf 136902151184537) (lf 1013430876934635680) (lf 12885426183)) (node (lf 95119098552483) (lf 105015911309487) (lf 13503516619794991923246) (lf 11274936360))) (node (node (node (lf 24740957921293) (lf 138551351017536) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 15906611405) (lf 3375385)) (node (lf 47832447000599) (lf 34638307581975) (lf 119311441666201) (lf 3440993)) (node (lf 12819095707) (lf 35738222026797) (lf 1612345848116068390) (lf 2080775)) (node (lf 6641602578041397330052) (lf 96718788228421268288176160) (lf 991317) (lf 13892943916)))) (node (node (node (node (lf 1409392645) (lf 126455917625396) (lf 1409392645) (lf 1409392645)) (lf 8486322024707362447494) (lf 11953832472922519257092) (lf 139104060407996)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 14698602707) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 35737953558553) (lf 53332555767885) (lf 3424633)) (node (lf 123708011454623) (lf 139100906021037) (lf 66528037642281) (lf 17046896664))) (node (node (node (lf 73735) (lf 136351656640566) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 57729796874309) (lf 3187075)) (node (node (lf 14161191059) (lf 2080847) (lf 14161191059) (lf 14161191059)) (lf 864788446912512144) (lf 118761685926086) (lf 3473729)) (node (lf 10404369013426501148690) (lf 106115288719513) (lf 12913148743045081579550) (lf 10201653272)) (node (lf 12013838499) (lf 35738356244527) (lf 68727060930605) (lf 10469900316))) (node (node (node (lf 79791760605864921497911300) (lf 17047175226) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651620) (lf 12175328519692063703106) (lf 3244301)) (node (node (lf 99516071190675) (lf 136354475212896) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740181) (lf 66526963769429) (lf 3244363)) (node (lf 8117414157133615939724) (lf 1531963) (lf 15906709731) (lf 13422878792)) (node (lf 11611185315) (lf 140200551833775) (lf 70926084202577) (lf 123156577386536))) (node (node (node (lf 95118293082253) (lf 688195) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 778319) (lf 3490073)) (node (lf 100615582834835) (lf 11437260579666835849238) (lf 136904298930329) (lf 3539297)) (node (lf 35736342749209) (lf 33539064504349) (lf 128108608643239) (lf 94568200896536)) (node (lf 30239724216359) (lf 106115557171377) (lf 696373) (lf 126455380754476))))) (node (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 869299194036617376) (lf 16712007864)) (node (node (lf 918828892453707908) (lf 15435874371) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 1712209) (lf 3506467)) (node (lf 118209782210711) (lf 100617327796375) (lf 1117015867454455960) (lf 3285391)) (node (lf 35736342732817) (lf 68723839311925) (lf 131407143297191) (lf 10201096216))) (node (node (node (lf 78582687194285503361908741) (lf 102266795671606) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57728185999399) (lf 13758931077) (lf 17114710206)) (node (node (lf 11879456905) (lf 138551887888456) (lf 11879456905) (lf 11879456905)) (lf 62126769446953) (lf 51132995510293) (lf 3359031)) (node (lf 88520954912905) (lf 35737953542185) (lf 139103322218715) (lf 3187075)) (node (lf 123705863905425) (lf 106115557073053) (lf 136904835915977) (lf 102265050841116))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 99135754527527676485861384) (lf 3391749)) (node (node (lf 1220629) (lf 917588) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 1777753) (lf 3227973)) (node (lf 837756402579759250) (lf 106115288703145) (lf 106390194929471083827036192) (lf 11543830572)) (node (lf 8338730055520019054755) (lf 34638576148511) (lf 139104127393965) (lf 98967321215016))) (node (node (node (lf 110511187435657) (lf 13893107776) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125925) (lf 5436448781) (lf 3293455)) (node (node (lf 702645114753925252) (lf 17047535718) (lf 702645114753925252) (lf 702645114753925252)) (lf 103915996881045) (lf 53332287234073) (lf 3490135)) (node (lf 2080595991) (lf 105016045559963) (lf 129757943185572) (lf 15033491552)) (node (lf 99517145063557) (lf 1581121) (lf 111225898279995991730552880) (lf 98967589650476)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1614019) (lf 2072701)) (node (node (lf 1433745) (lf 16912449603) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 53331750363153) (lf 3457321)) (node (lf 7896026205551422750854) (lf 855785096552431766) (lf 14832853203) (lf 3408241)) (node (lf 53330676293657) (lf 33538661785629) (lf 1071984270166769830) (lf 10201235480))) (node (node (node (lf 10000375941) (lf 109963377180726) (lf 10000375941) (lf 10000375941)) (lf 89464347826477860678582308) (lf 98531217785703672605851654) (lf 70926889525313)) (node (node (lf 14027202705) (lf 14362001487) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 1540282755513507910) (lf 3506487)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 123709890863261) (lf 3416479)) (node (lf 8265006124671624773784) (lf 139100905971885) (lf 16712016041) (lf 109961632350236))) (node (node (node (lf 22541666164741) (lf 12482936890) (lf 22541666164741) (lf 22541666164741)) (lf 58827831894059) (lf 128107668906183) (lf 3514795)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 12550824099) (lf 53332287348809) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 136901614280873) (lf 123709823844512) (lf 12214919222)) (node (lf 29140078370853) (lf 140200686117047) (lf 62129856929839) (lf 11274838056))) (node (node (node (lf 7379454313395251101828) (lf 126456722931776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488486564) (lf 14832738501) (lf 3162391)) (node (node (lf 47830433718291) (lf 138555109113976) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 136904298930391) (lf 3318163)) (node (lf 10805829783) (lf 846779546229620890) (lf 1892455) (lf 16644104312)) (node (lf 12148121765) (lf 96716463925156082222497824) (lf 1728691) (lf 11543273516)))) (node (node (node (node (lf 1089541) (lf 12080283700) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 1613893) (lf 16980476092)) (node (node (lf 927837191354318982) (lf 13422420040) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941189365801) (lf 123709085524113) (lf 3440941)) (node (lf 84628054144109948558278664) (lf 31339772813353) (lf 1810525) (lf 3506545)) (node (lf 123705863954589) (lf 103916399665309) (lf 62129454243881) (lf 10201464856))) (node (node (node (lf 13221666949) (lf 117659958689846) (lf 13221666949) (lf 13221666949)) (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 70926620958785)) (node (node (lf 10134659219) (lf 16644694136) (lf 10134659219) (lf 10134659219)) (lf 864788446912544936) (lf 119311441748167) (lf 3375425)) (node (lf 32437673631771) (lf 101717107974313) (lf 1008927827197264028) (lf 3539325)) (node (lf 1306066984232058915) (lf 9298023808194401632412) (lf 7449976939) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 12483166266) (lf 40133852274697) (lf 40133852274697)) (lf 102266259734699) (lf 8560226109437932765320) (lf 3178761)) (node (node (lf 46732801155093) (lf 17047404630) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608667668) (lf 48934106505241) (lf 3539273)) (node (lf 6936696433977169445004) (lf 136901614182553) (lf 1892579) (lf 12886007872)) (node (lf 99517145063587) (lf 140200551866551) (lf 140203773452463) (lf 13892911144))) (node (node (node (lf 24740957888517) (lf 17047224384) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 15906480269) (lf 3408153)) (node (lf 47832446984211) (lf 1396149973103861798) (lf 136903762043033) (lf 3473761)) (node (lf 12819095703) (lf 35738222026781) (lf 13208364209916567142438) (lf 2080903)) (node (lf 1368103) (lf 96718788228421268019740704) (lf 991285) (lf 11543412780)))) (node (node (node (node (lf 4630618117) (lf 12080513076) (lf 4630618117) (lf 4630618117)) (lf 8486322024707295297670) (lf 11953868503918561476612) (lf 139104060407996)) (node (node (lf 82209907429036952849055752) (lf 123158724870216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055115281) (lf 14430134419) (lf 3457327)) (node (lf 84628054252200188107194376) (lf 66524816023607) (lf 68725987057749) (lf 3449251)) (node (lf 88521223381137) (lf 139100906021021) (lf 62129453998121) (lf 92369446043676))) (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 44535120437257) (lf 3195139)) (node (node (lf 10403111059) (lf 2080975) (lf 10403111059) (lf 10403111059)) (lf 864788446778294416) (lf 118761685926038) (lf 3506497)) (node (lf 102815008792731) (lf 136902151184567) (lf 1843297) (lf 10469212167)) (node (lf 15235063971) (lf 35738356244511) (lf 62129722466349) (lf 136349911810076))) (node (node (node (lf 92918464454789) (lf 12885450816) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307602444) (lf 1794253) (lf 3162383)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 99517816152213) (lf 53332287332377) (lf 3342667)) (node (lf 8117414155484147122316) (lf 34638576050203) (lf 15638225061) (lf 1695879)) (node (lf 12148056227) (lf 140200551833759) (lf 70926084202545) (lf 11275206696))) (node (node (node (lf 112710479126669) (lf 1597524) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122169894) (lf 909391) (lf 3522841)) (node (lf 118207768879251) (lf 105015777091751) (lf 136903761928345) (lf 3359079)) (node (lf 53330676293663) (lf 33539064438813) (lf 131407277777095) (lf 98966247473176)) (node (lf 56628003282983) (lf 106115557171361) (lf 2039929) (lf 11543642156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d628d85390a89 0x148e24585230a91 0x23de07c853b0961 0x23e610385d10ae5) (w 0x23ee295853308c5 0x23f607a84d30965 0x128a47fc0dd0029 0x65c04b49018a1e)) (q (w 0x1cbc35141978346 0x240e1d286168347 0x1174320871b0db9 0x23c1f049058002) (w 0x14b42314907811a 0x1cbc37049098a4e 0xf3c1eb83b49217 0x1b0632986c0921b))) (q (q (w 0x1902487c49d0989 0x1974320c0010c86 0x1982321c07b0272 0x4044863f0e52) (w 0x1dc09c81370cbb 0x1aea488c151029e 0x245638e89138e3e 0x140c30485f51149)) (q (w 0x54186810501fa 0x7a40ef81f30436 0xb0444d875d10f6 0x246639c86a6922f) (w 0xfbc17b891b8d6e 0x247618d829d0402 0x181a37fc7390dfd 0xcec303491f869e)))) (q (q (q (w 0x248e1a384009243 0x1cb2492c8fb0f5d 0x24a635c89278e5e 0x19a604486450cd1) (w 0x1c9c32b46cd8d9a 0x176044805d0cbe 0x19da32bc3cf0c49 0x15a2351c6a30e5e)) (q (w 0x63c1fb492b8852 0x24be1008572925b 0x16842d788a10fa6 0x24ce2fc889a9263) (w 0xdc449ac5b90c2d 0x24e61f885e1126f 0x24aa498c5cb1261 0x8642e082e1000e))) (q (q (w 0x24ae2c686150c32 0x24bc45085571212 0x18e444f84ef086a 0x18143e982a71272) (w 0x21ec498891f0c0e 0x172c451875d1132 0x188431282930772 0x10d4495493185e6)) (q (w 0x226443d84ef1212 0x1814303891f0eba 0x18e4496492b8aae 0xa9c450892b113e) (w 0x164448f87d30b2e 0x1c0449988a71262 0x195432686b70e1a 0xee445186a70d5a))))) (q (q (q (q (w 0xbcc31086250526 0x186406889249257 0x17c433c82d9023e 0x163435d84b70c96) (w 0x17e42ab83f7114e 0x226c4508639031e 0x165c1538229113e 0x18143e984c709de)) (q (w 0x21ec2c8891f0c0e 0x159a492c1f71132 0x17842f885b905b6 0x19342c68713096e) (w 0x63c1fb86bd0aae 0x1814277889f0c72 0x80445085a10c0e 0x22740fb85cb054e))) (q (q (w 0x16bc48f492d81ea 0x249449687d31263 0xbe417b80f5113a 0xee431088a31256) (w 0x17d444d49258c4a 0x1aaa492c925114a 0x7cc00a46ab8e3e 0x60c1fc492b83be)) (q (w 0x5cc05f8108925b 0x24e638f871c9267 0xfda49dc2c10615 0x2f4495493d865a) (w 0x24fe2f782eb05d2 0xbac17882c71255 0x14840c485449257 0x1ac632986b09283)))) (q (q (q (w 0xebc1fc82a30fe5 0x249c387494386e2 0x1cb439786f28e1f 0x1cb637d86f88de7) (w 0x168430349278d7e 0x251e2af85f0928b 0x17c24a4c3b90c49 0x246c17c494b8ab2)) (q (w 0x1684302494d87e6 0x42a4a8c8a1129f 0x254e184830d02ee 0x117433087290db5) (w 0x17442e689558112 0x1a9c39c86748b9b 0xbe44acc11912af 0xba40df85f092b7))) (q (q (w 0xc4c49288a8837f 0xd2c431833b105e 0x1a22492c3510f16 0x63c48e495d9232) (w 0x24243f9889f06ea 0x16842e183bb1142 0x2124431878b0fa6 0x181430c8617105e)) (q (w 0xb0c1a58351069e 0x21ec17782f10582 0x226c2fc88a71132 0x185c2b0860492bf) (w 0x226c4af85f9114e 0xb742ae85f092bf 0xba216ec6090c0a 0x143c16e49618ac2)))))) (q (q (q (q (q (w 0x186430b847508c6 0x229c44c887b12be 0xbea16ec89b0bf2 0xc8426280eb12b2) (w 0x38c3c58503030a 0xb1441780150402 0x227c3d782c1058e 0x158448488fb05d2)) (q (w 0x229c44c86190c2e 0x226c49f84c70bf2 0x24ac063887b0eba 0x10dc45085af0fa6) (w 0x226443d89450c0e 0xb7649282dd0eba 0x17c407a849d1139 0x1a9c23882f908c6))) (q (q (w 0x155c32a85690ace 0x24741f788a10d6e 0x20bc0c1829d0776 0xb84301878b0fa6) (w 0xd441a7833b05b2 0xdc444c887b0626 0xe9443183af0fe6 0xe6442483b10f5e)) (q (w 0x226c2fc88a705ba 0x23ee1dd891c8cab 0x254147810b0615 0x254c07380070436) (w 0xbb42f8849d017a 0x60c47d882f0582 0x22843d7875d0f16 0x188445449258fa6)))) (q (q (q (w 0x5418682130bb2 0xbb407180dd024a 0x62447d882f0582 0x118c49284fd113e) (w 0x21ec2e085610aba 0x1fcc1b8875d1132 0x1ebc1d28863075e 0xb741cc88490762)) (q (w 0x251445085f9114e 0x195430385af0fa6 0x38c47f42139136 0x157e2ac855f05da) (w 0xc34185828f122d 0x240405e80fd05da 0x1d7427b855f0be2 0xb0432a8607128a))) (q (q (w 0x229c10986151212 0x21ec44c889b0bf2 0x1b14393866e8abf 0x4e403b841d01f6) (w 0x12a408c8523026e 0x19e437c814f02a2 0x192c32786830dc2 0x1ae435d86bf0c92)) (q (w 0x34419684ab1286 0x18e42af878b0a06 0x21e43ad8909113e 0x1fcc1b8889910f6) (w 0x1ebc1d28863075e 0xb741cc88490762 0x228c2d787d3098e 0x185428b86550c0e))))) (q (q (q (q (w 0x226c2fc88a70426 0x60c3c54213905e 0x218c417855f0426 0xb741d887af074a) (w 0x84e44d85f9114e 0x6243c584fd113d 0x23ec109455f8306 0x181c45085af0fa6)) (q (w 0x1fcc1b88655128a 0x157c1cc8849075e 0xe9443183b10f5e 0x226c2fc88a705ba) (w 0x157e2d7860c8427 0xd443044649869e 0x23ec0c1878b0c97 0x21241d887af06e2))) (q (q (w 0x218c32487d30732 0xb741d787f3074a 0x253c45085f9114e 0x182216ec89b0426) (w 0xb7441786498676 0xe9440c42138426 0x8f216ec61910d6 0x193e2d8834d03d2)) (q (w 0x19561a8834d0fc1 0x1832337c3a50c31 0x1d4c00a46e18b5a 0x22b404b46f9908e) (w 0x13fc464475b8ec6 0x21fe43f8014908f 0x183244cc4ff0c19 0x170c30e48a18b66)))) (q (q (q (w 0x1ae2480c3af11ff 0x185a48bc2d70346 0xea430f49258b86 0x374175461f8b86) (w 0x226249fc2c71257 0x1cbc34a49438b66 0x1b8627f86e08d2b 0x25662e183a90c2d)) (q (w 0xba24a1c34d1285 0x75c174495f858a 0x1a6638a869892c7 0xc32342c6530d09) (w 0x25a4b2c2090596 0x25a6142896782e2 0x9b413784770109 0x25ae1e78622810b))) (q (q (w 0x18a24b6c4f90c19 0x24541fc45878b0e 0x25be21984c0922b 0x23824b8c3bb07dd) (w 0xebc17449738c4a 0x11c4237861492eb 0x25e61ef830a92ef 0x1a0a4bdc5570ad1)) (q (w 0x76c4ba46838e5e 0x25fe2e1856692fb 0x76c177498183de 0x155c2b24983875e) (w 0x261e0ec823c930b 0x23224c4c28b012d 0x2636410898b8bfa 0x263e2fe85fb1195))))))) (q (q (q (q (q (q (w 0x15224c8c20d012d 0x25a4c9c62d0a3e 0x100c4cac3d107a6 0x26661d58618932f) (w 0x14c44cdc3b10c31 0x267e2988618933b 0x18624d0c3d70615 0x5c44c449a3873e)) (q (w 0x1b7a4c4c36d06de 0x1916339845d0c8a 0x8da339c25306dd 0x189443b46df83aa) (w 0xf6c04b49a58772 0x5c44b949a787b2 0x7a4176419b8336 0x26a61ba885a92e7))) (q (q (w 0xdaa48bc91707f1 0xe541b643d587aa 0x1b6e36d845c9357 0xf524d6c5590acd) (w 0x94c1b543d584a2 0x6bc04681b0935f 0x25bc2f5858c835f 0x5d40a341b18866)) (q (w 0x18f436c845c828f 0x26c608080968c7b 0x1ea24d9c49d0979 0x17d43da49b58cde) (w 0x26e60558096936f 0x16bc4ddc1eb0479 0x1b9639c86e4937b 0x1e436c87270cb1)))) (q (q (q (w 0x1b66245849308ba 0x26fe10085990461 0x6c24e0c20105ed 0x168c2c649c38b4e) (w 0x18024e2c5570866 0x40c18649c789d6 0x167c24684449393 0x11c401684289397)) (q (w 0x7ac11e85670ad2 0x273e27b894e939b 0xfbc4e8c9130cf1 0xc2407583b90232) (w 0x10942b449d3861a 0x275e484861493ab 0x1c8c33ec6fb0cf9 0xbda391c6010232))) (q (q (w 0x9ca4ecc1fd078a 0xdd41f849db8106 0x277e0e8823493bb 0x159a4f0c2090611) (w 0x13f430449e38b4a 0x279e02d811e93cb 0x16b430249e989c2 0x27b620b84a893d7)) (q (w 0x18224f3c18513cd 0x40c18549ef89ee 0x137c0c7811893e3 0x27d608184c093e7) (w 0x47c34787150cf5 0xa9c196805b046a 0x27e60c183f293ef 0x27e222ec6dd08b9))))) (q (q (q (q (w 0x41418646dd86ee 0x27ee246854893f3 0x111c1fb89130da1 0x1a324fec48d031e) (w 0x249c2a449139226 0x280606889e693ff 0xbba239c4730ad5 0xd1c1744a0383de)) (q (w 0x1c7c3464a0583d2 0x281e48982348d1b 0x1802504c34b0c0d 0x18dc0c48915922a) (w 0x283610883089417 0xfd2507c28104ad 0x18d448a4a118d82 0x1936326868e9427))) (q (q (w 0x2702347c5a70c09 0x282a355c6bb0d56 0x285627483310546 0x21da330c6610111) (w 0xcc45094a178652 0x194c33f4a138546 0x19e638f86788ca7 0xba233fc4e713cd)) (q (w 0xabc04b49e78742 0x16bc2b442af856a 0x286e07a82f89433 0x8ca50ec20912a5) (w 0x13bc3044a1f83ee 0x3c4076865c9443 0x287e0268a1e9447 0xfbc512c91b1435)))) (q (q (q (w 0xbc2513c31d0776 0x1bd42a44a298746 0xc2c14789669457 0x242430c4967861a) (w 0x2332484c895117e 0x1a9c17d4a2d8bea 0x2332353c6750e72 0x17f44124a2f8bfa)) (q (w 0x4744e883f89463 0x24ee19d893a9467 0x28d6161839505dd 0x233251bc34705e1) (w 0x28ee4798a398bf2 0x294014812700d9 0x28fe1a782f0947b 0x1c7638e871f0e21))) (q (q (w 0x2363c71b0d8d 0x12ba31dc7270c76 0xf5c3124a418a72 0x26ee03189ba9487) (w 0x162a522c211061d 0x17a2523c20f0bae 0x26543124a49891a 0xf741ef80969497)) (q (w 0x189c1dc89c0949b 0xf341e58096949f 0x294e28784bc94a3 0x21a52ac0fd0255) (w 0x4044c840318062 0x12fa4c8c30b0612 0x105c2b64a5781fe 0x296e21984bc94b3)))))) (q (q (q (q (q (w 0x1e4a52ec51106d9 0x199226ec4dd09c6 0x7dc17b46658e0e 0x1d643af84628e0f) (w 0x1d7e2e585e68eb3 0x17c252fc5cb0c51 0x189442e4a618386 0x299608184c294c7)) (q (w 0xc42533c6250f39 0x2012534c0470092 0x131c2a74a6b8cae 0x153624b854c94db) (w 0xdb2062c4a10189 0x161c1884a6f8282 0x29c62ac81c68b0f 0x1aca4b4c0ab12d1))) (q (q (w 0x80411846b38e72 0x17e02f823694e7 0x222000c63f0001 0x3d4258463f8cca) (w 0x29d621985888ccb 0x28f2499c0471265 0xa3412a4a3d808a 0x1c6022807094ef)) (q (w 0x10da086c0470219 0x104421a44378822 0x10e62088438886b 0x128a2edc4850bb5) (w 0x12410f44a38826 0x8660248218843f 0x86a2ecc4850bb1 0x12410e421b8092)))) (q (q (q (w 0x4260238108843b 0x42a087c047021d 0x120424c410b808e 0x1206240849a8933) (w 0x1ba036c04500d9 0x103c214406f808a 0x126e162897c8853 0x10ba07dc03f01f5)) (q (w 0x10c218442f8086 0x107e205841e8863 0x175229ec47d0a79 0x102c20e45d588fe) (w 0x174e23f85d2883b 0x260a327c06b0c9d 0xb241ea497d858a 0x260e27989c287ab))) (q (q (w 0x18924e1c41513ad 0x133433249d787be 0xf601e805c8ccb 0x285202ec37511f5) (w 0x136c50048fb8712 0x273600489cc9403 0x27da36cc4790db1 0xfc51149f78b3e)) (q (w 0x26461a08990942b 0x9a488c37f1221 0x194401346478c8e 0x19463318088804f) (w 0x22232fc65f0111 0x19ac04f40898cce 0x2d633680b4813f 0x9fa0dbc687036d))))) (q (q (q (q (w 0x1a7413f46638d3e 0x2d639c80b484ff 0x1b4a13fc73904fd 0x1c5438046678e2a) (w 0x19b638a87128cd7 0x1b52331c7150cc5 0x1bec37346878df6 0x27e37d809e8d3b)) (q (w 0x191a34fc72f0d69 0x1c7c36846478e5e 0x1a6e361869a8d6b 0x9a349c6c30d25) (w 0x1c9c34040278d86 0x197e393865e8d03 0x232dc7290cb5 0x1ca436d40018e52))) (q (q (w 0x1b2e38d86ca8d87 0x52044c6ef0111 0x103c00a4415882a 0x104e2098014881f) (w 0x52208c4110029 0x21ec00a446188c2 0x1b4e3f880148da3 0x5236ac7d10029)) (q (w 0x1eb400a46db912a 0x1bbe44180148dcf 0x5237dc80f0029 0x20b400a470190c2) (w 0x1c5644680148e27 0x5238dc7890029 0x221400a471f9122 0x5644480148e4f)))) (q (q (q (w 0x118a008c01108c5 0x4c23140098012 0x10be206842e8027 0x10ba218c40d0861) (w 0x11ec218442f88f6 0x10de24184368863 0x10e221ac4830869 0x12c20844398906)) (q (w 0x118e3ae86d08823 0x1b52241c7470da5 0x1ddc36d46d18e86 0x1b563a086e68da7) (w 0x21fa36dc7650ddd 0x1d2c37d46e78ec6 0x1bee3ab87008ddf 0x1c52380c74f0e25))) (q (q (w 0x1cf438d47138ede 0x1c6e3b9871e8e2b 0x5238fc7670e4d 0x4437340158ed6) (w 0x5160a284608e4f 0x11840a282d106dd 0x514167836e828b 0x99c01d41458a22)) (q (w 0xb3c230472984d2 0x19a4378472f85a2 0xe941a582ea8de3 0x1d060fe82f68e73) (w 0x1d1e0fc81cb0459 0x1d3e07581f71305 0x60c48e894f1189 0x21a23aec37f0776)))))))) (q (q (q (q (q (q (q (w 0x1e3c3ae87638cde 0x1d963fb87b50fb2 0x1d9e03a848f013d 0x3343b387471429) (w 0x230c02d867f023a 0x1d0427984ef1136 0x246433c868d1182 0x1adc35d86bf144e)) (q (w 0xeec36e8183053a 0xdfc19088ab10fa 0x1d943b180cd898e 0x232441a87b50fee) (w 0x205c3c787d91196 0x12343cb4763909e 0x1d9629081890a92 0x24644e0894f0f29))) (q (q (w 0x1d9e1dd83f10d6e 0x1dae3be8783053a 0x28543c4c1f905ed 0x21e444b87ad8e82) (w 0x47c027805b00aa 0x1aec48c86790232 0x47a3e8c3f30d6e 0xa7402d83f913a2)) (q (w 0x1f441dd87eb1092 0x1fc606881830fa3 0x203e3f8876b0f31 0x20b650a824506c1) (w 0x17c421b857b0c09 0x1b44163849f0982 0x14402b882d0366 0x46408f87db01d6)))) (q (q (q (w 0x246435986791436 0x3440c186b70d76 0x1dec3f083bb0dba 0x1f2c3ea87cf0fa6) (w 0x15ee40787c50f8e 0x1f3e1bb83890fd5 0x11c4214457b8af6 0x155c3eac5690ace)) (q (w 0x8d40e4880f8b42 0x27043dd87bd0b3e 0x1adc35d89190d1a 0xdd41dd805b07e2) (w 0x1de43cf87af053a 0x15ec3d087a70f7e 0x22c44438a148af7 0x1d043c486050b4e))) (q (q (w 0x46435b891900ba 0x19e408f8055009e 0x34414e83f90d76 0x1a3c42a47898306) (w 0x21863c48183123a 0x72c3028591045d 0xbd4422884b142a 0x1a3443083bb0782)) (q (w 0x46408f8055009e 0xa741fc86bb0cf2 0x1c4a430c0d10306 0x238c0d9896f093e) (w 0x234c1dd805d105a 0x218444588b510b2 0x13c02a80eb01ea 0x1acc33c811f0232))))) (q (q (q (q (w 0xa741fc86b70d76 0x1ff20d9c18301a2 0x1ff648c89c10d1e 0x1fac1dd86dd0d6e) (w 0x1e520d9c1b31002 0x1adc48c89c10d1e 0x1e6414e83bb07e2 0x6ce0d9877d0f06)) (q (w 0x6ce0d989eb0fc1 0x24644e0868f0f75 0xeec1f887958d6e 0x1e9c3df879f053a) (w 0x6ce2bd81b30f42 0x1f3c3d083750f4d 0xc6c18e877a8af7 0x21e64a888a48f9f))) (q (q (w 0x27ac43dc54f11b9 0x137c270805d10f2 0x27ac42448798306 0x21fe270887910b2) (w 0x21fc3c187670f31 0x1ff43f94767853a 0xeec36e84e10d6e 0x1d9c40087eb0efa)) (q (w 0x13844f587d28ecf 0x1f3c3b3877b0fc2 0xfc43ca87ae90ff 0x1e7c14e83bb09c2) (w 0x1e843d387bf0ef2 0x15ec3e781b310fe 0x1e564f5882e8367 0x19e4068811f00b6)))) (q (q (q (w 0xa740c183f90d76 0x13843ca4883865a 0x1e043d287959106 0x6cc3f4883d0f92) (w 0x10c20d9c7630af6 0x2042218c47b0d9a 0x21b2366c8630696 0x8c2441c81b0696)) (q (w 0x1902118c1f90396 0x8c429e86ed0ed2 0x102c20d81390276 0x12a40a7848d02d2) (w 0x220c29085490a8a 0x242c32686f50a9e 0x19dc33d86790d06 0x18142c880d1023e))) (q (q (w 0x1da630486cd00b6 0x221642f88651059 0xd2c40688131059 0x744013482d910a) (w 0x8c441680770836 0x10c422286d70d26 0x246435987411382 0x9e01f805b01a2)) (q (w 0x28540fe82970465 0x103423d841b0863 0x1b3c1188445088e 0x207a206c05b0d12) (w 0x1c42416c8710696 0xa8411985e90d1a 0xbd430a85b9105a 0x16c2c8840d004e)))))) (q (q (q (q (q (w 0xa842f44027890e 0x18542dc882d05eb 0x9c08d867b0cda 0x6044418555090e) (w 0x16c3b4818502f6 0x181430485910d9a 0x19e4515402781a2 0x21da206c48d02f7)) (q (w 0x189441287698696 0x246450d83b90c12 0x221633788109107 0x19d408d805b10c6) (w 0x34401380f51106 0x1abc34e84b2804f 0x221e1a586089107 0x222601388751046))) (q (q (w 0x210c42d866f1011 0x1ea433787c0911b 0x223444488918f46 0x23bc33788209113) (w 0x2226444889590e6 0x1eb244bc1f91429 0x1eb602a804f1232 0x5440fc80751221)) (q (w 0x1a0c17b87411163 0x254633a86771232 0x260e44489eb1129 0x22341bf86190f81) (w 0x19bc3c24a2386e2 0x29e63cd877f1457 0x1fb24c1ca231305 0x200c3f38a238cde)))) (q (q (q (w 0x1f3433787e294f7 0x27ac3664a7d8f8e 0x4438946cd8c12 0x1b3443d4a7f8026) (w 0xc844c184e109be 0x21ee33788288d9b 0x29f43668807107e 0x1d8c0d98a7914f6)) (q (w 0x151c28c853c8367 0x190424786ed0a92 0x3543a380f1142a 0x1f4408e85198196) (w 0x1edc27787b9031e 0x1a343968a1b0e82 0x1aec35f89190cf2 0xeec02d83f10d6e))) (q (q (w 0x1cfc3d887ab0f5e 0xc8426387f10f4e 0x1eb2366c29d0af6 0x214444088af0776) (w 0x19e408f811901ea 0x60c1fc86b70d76 0x1cfe14e832101a2 0x1ee43db818f144d)) (q (w 0x13e4279873f0f4e 0xa742bd84c70d9a 0x47c3d681188d9b 0xfc435b86bb0cf2) (w 0x1efc1dd80d10306 0x1b3444588b510b2 0xc84263857b053a 0x21b4337881a8e7f))))) (q (q (q (q (w 0x1eae4ec89108e8f 0x1d421ec43d0462 0x1bd40a884a90a92 0x2464341890b0c9a) (w 0x19d433b867b0cf2 0x2194431805b0cfe 0x344190875510be 0x10f23d6c1850a42)) (q (w 0x11f433788110e92 0x15142a480750816 0x193437a81510952 0x19e448c86831216) (w 0x47c33a86770cf6 0x61429080d10642 0x10f602d88848817 0x13bc3a387ad0816))) (q (q (w 0x286a205c4c705ba 0x19d448c87ad9292 0x16c08d88770f63 0x221607a832110c6) (w 0x286c4c1c9491049 0x19d430c8919074a 0x10f407a811b14f3 0x131c20588850642)) (q (w 0x1d43d5440b81a2 0x1a0c32681510462 0x19d433b867b1232 0xc8429081850cfe) (w 0xae221ec05b01a2 0x23942a885d7015e 0xee41008627080e 0x19d448c8a1b05f6)))) (q (q (q (w 0x235407a811b11e6 0x164421e88df09de 0x208c02d834b0c0e 0x1dc444788b910ea) (w 0xc84263840b114e 0x26d43d142b981a2 0x4644d289508817 0x21944368521030a)) (q (w 0x344190875510be 0x29e408c443d81ea 0x3d40688747030a 0x13e427982dd087a) (w 0xc84263840b0572 0x22c417d42dd911a 0x254448c8683078a 0x3d408c86750cee))) (q (q (w 0x237c46a8521030a 0x34415c84f909e6 0x1f043b8888f1172 0xb744468321098e) (w 0xae41bf88908573 0x7f444b42b9911a 0x1cfc15c889485bb 0x12443cb440b8ec6)) (q (w 0x27e02c8075013e 0x106c02981d10c8d 0x27a029c0d900ee 0x14c3208651030e) (w 0xbdc07c80f703f2 0x1e4c277879105f2 0x1e1c263878b0eca 0x1cb435c878d0e76))))))) (q (q (q (q (q (q (w 0x1adc48c87410d7e 0xeec1bf829d07e2 0x244406c864080a7 0x7e43cb84930ca2) (w 0x152417c82f701ee 0x1e44290818911ee 0x14c27c84f30f26 0x1e3439d8787098e)) (q (w 0x1cb435c86830dca 0x1adc48c87410d7e 0xeec1bf829d07e2 0x1e6451580538f9e) (w 0x1e6c3c1877f0ef2 0x27e0d987630816 0x197c31d824d06c1 0x107431286c50772))) (q (q (w 0x54425484671082 0x148407780f30a92 0x13e42798839106e 0x13c02d8055105e) (w 0x19e4396811f0232 0x1afc35986831216 0xfe435b86b90d76 0x131c196829d0306)) (q (w 0x344418874d1056 0x1e9443d818786fe 0x20f441f8781104e 0x6cc3b1809f100e) (w 0x19e407a89f2813f 0x13cc35d87fb0ff2 0xeec3f886dd09f2 0x3443f584c70af6)))) (q (q (q (w 0x288c126c3210f42 0x200c3f3877d0fd2 0x6cc3b1809f1002 0x152421f84a8813f) (w 0x13bc3e987dd0a42 0x286c08f87db09e6 0x246448586790e5a 0x1adc35c86bb0d7e)) (q (w 0x1f3c1dd81830dba 0x102e3bd80d1098e 0x1f84205866f0f99 0x1f2c3e4879f0fc6) (w 0x1d8c0d9809f0f8e 0x6ce0098726813f 0x10f602d84e71395 0x10fe00980110da9))) (q (q (w 0x119e00980110df1 0x2022313c43308a9 0x24043bf463b9202 0x204427988188c8f) (w 0x137c2068a008dab 0x2772206c1850a42 0x24644e04727853a 0x1d1e1ac86088e77)) (q (w 0x1d361f382f31336 0x15223aac07304bd 0x12344f48447094e 0x129e26f805b0b3e) (w 0xbdc17c874f10a1 0x266c3bf474f9436 0x4400984828ec7 0x1e1e0c784a68ecb))))) (q (q (q (q (w 0x206c0c784a7103d 0x206427984ef1022 0x19e435a872d1436 0x1adc35d86bf1232) (w 0xec43f388170e4e 0xeec3a687cf0c32 0x266c404474d8ec6 0x21e43f8474d8e9a)) (q (w 0x1d8e2bd88c30f72 0x1fc23aec75d0f69 0x15ec3b1875d09be 0x1ebc25387bc8f57) (w 0x1d8c0c787ab0eba 0x1cb435d86b50cf2 0x1d761dd87270d7e 0x1eec46c84df0f11))) (q (q (w 0x153c3ae85a7118a 0x24644e0857b0c0a 0x1d761dd87270d6e 0x1d7436680cd0f69) (w 0x1adc3fe87d0819b 0x1b7412680d10ece 0x3343d087f70306 0x1daa066c3bb0af6)) (q (w 0x1df43c7877900a6 0x14e2bd87cf019a 0x3443b388610fa1 0x213c3c181830e7e) (w 0x15ec02987a70fd6 0x1cb425340538f9e 0x1d3402940cd8d6a 0x18641d7874680a7)))) (q (q (q (w 0x93602983e705e6 0x19e450d89e90da9 0x1b7435b86bb1232 0x205c3d180d10306) (w 0x1f3c1268619075e 0x14c32383bb00a6 0xbaa126c0530c76 0x1862253c2c701be)) (q (w 0x14c126863b8766 0xb140ed82e880a7 0xfdc15388ea849b 0x153c46f4647831e) (w 0x1e6c48c86b70c8e 0x253c47246cd8776 0x1f3c36686d59382 0x191c3cd46cd8776))) (q (q (w 0x191e48c86b70776 0x58403e80830901 0x16c08d80c70aa2 0x13e446a88a701ea) (w 0x19f432388df09de 0x131c1d6879b0d5e 0x16840f7897a8c8f 0x167c4fe474d882e)) (q (w 0x23ac3aec05b054e 0x13bc45388df0e9a 0x270446a88e509e6 0x1b3426386471436) (w 0x191e1dd879b0f9e 0x169c366c4f30c09 0x1d8e47288a70e9b 0x286c4e089e911aa)))))) (q (q (q (q (q (w 0x1adc35d89190cf2 0x1f040c180d10dba 0x1e6c46587cf0c8e 0x246436a46478776) (w 0x1b561dd87270d6e 0x63c08e8519023d 0x13bc45388df00b6 0x232c36a84c709e6)) (q (w 0xa7445c888f0ee2 0x1cb435d868d0cf2 0x286c46a87410d7e 0xeec39386b71232) (w 0x208c32388030f36 0x14e3e7805310b6 0x231228cc5fd0f1d 0x1adc48c89c1128a))) (q (q (w 0x17f43da86dd0c8f 0xd643e785190c76 0xeec17983e705aa 0x1fdc32387268c77) (w 0x1f3c1dd863b0bfa 0xbcc1f382d506b2 0x191e1dc8a628c77 0x18ec36ac5fd109d)) (q (w 0x1c4a029c053131e 0x208231dc0e501be 0x1d9e02988ef1202 0x10cc3b5c0eb0985) (w 0x34443c87d10232 0x266c39f87bf0306 0x286c4e088d311c6 0x1adc35d89190cf2)))) (q (q (q (w 0x1d9c40083750e4e 0x232447787cf1042 0x14c42c83bb0f32 0x14e02988c90bfa) (w 0x19bc39fc5190efd 0x187c40547678f0a 0x1b5a3d5c9010f13 0x2437d47d18d26)) (q (w 0x22223e9c0130022 0xae44f5886309c2 0x202c30c83710762 0x1eac19088690fda) (w 0x4400486ee8fe3 0x138401347fb8026 0x1e8c15c89eb1022 0x1f9c30c83710756))) (q (q (w 0xc843f8866f102e 0x251443740278f56 0x1fc62fe88688f57 0x1ed23b2c0090ec9) (w 0x68c16b8999019e 0x187c3fb837b0ffb 0x20be277854e9057 0x20c614f807504bd)) (q (w 0x1dc1238a1505f1 0x1a6412f825d00ea 0x20de06782d70d4a 0x20dc430c2a1118d) (w 0x73c41586a90e82 0x21f445587f70f6a 0xea41d585b90bfa 0x1fc430c861506e2))))) (q (q (q (q (w 0x285405a43a98642 0x1dc1af82470c82 0xf14328825f04ba 0x1a644188861078e) (w 0x33c16b86a10d4a 0x1fdc1d581cf0f6a 0x21f445588690c3e 0xdc42dc85fd0ec2)) (q (w 0x9c1d486190c2a 0x9e02987670642 0x1de02d859f0469 0x265a05ac00914fd) (w 0x26321d4c409056a 0x9c4398619074a 0x169c2c5402780a6 0x119e0048466878b))) (q (q (w 0x9c42785fd1119 0x144c0df402780a6 0x37c38d8149058a 0xae40b0815d01ca) (w 0xf4c15a80a31006 0x22ec2048403132a 0xd2c47986090ee6 0x200a051c8751046)) (q (w 0x28c1d083a30572 0x21d4411834b0c12 0x6fe27989ea8147 0x10ba15ac6b50e21) (w 0x28a15cc6510d96 0x232c3cd88ef0bfa 0x182a013c053004e 0x1102029c4f30b4e)))) (q (q (q (w 0x15942c484170856 0x17a42f385b90b96 0x28e2ab86670cda 0xf4e15089010ef9) (w 0x62438b872d0a91 0x16e43bc85e90a42 0x131c30c86150762 0x1e2c2778793091a)) (q (w 0x181c2c8860909e6 0x258430d460b8676 0xf4c3058785074a 0x1e5c19d86070582) (w 0x121c2a843d38efe 0x188414986248c17 0x1c350c21b0d33 0xbb405e80e712a6))) (q (q (w 0xec42ae85610be2 0x25143ce86190c2a 0xcec16086070e7a 0xf4e3c0877f07a6) (w 0x1a962dc85cb0bc1 0xf4a365c2870bb1 0xa442ed43d38bfa 0x25d22edc5890b1a)) (q (w 0xb04174473d83de 0xcb43c347418676 0x1cb435d86b50cf2 0x1c07347678d7e) (w 0x1fc610d800f0f0f 0x20ae2ab85a10acd 0x1c5a418c28f0435 0x194c06648378e5a))))))))) (q (q (q (q (q (q (q (q (w 0x179c38c87110e2e 0x6e410d40cd891a 0x19d238bc30d051e 0x1d9c1fb48618dca) (w 0x21be19682a7031e 0x4c00480110e01 0x61c3ca48339066 0xebc1d887e90f4a)) (q (w 0x61e403861906e2 0x1e560c781830f71 0x27a243cc7670425 0x21e444f87b901a2) (w 0x1e541fc86bb0cf2 0xec430484ef09e6 0xdc419682a70676 0x22164c183f090f3))) (q (q (w 0x1784444c5cb0c41 0x13cc3028591111b 0x19b415387671022 0x20bc40d48918d7a) (w 0x209430a85b91122 0x18641b88879110a 0x42a43cc32d054e 0xc340bb8891816e)) (q (w 0xa442ec48958612 0xc243e186230b02 0xfc41fc83b90306 0x31c075811a912f) (w 0x7240fb82ed061a 0x22c616082350466 0x154446cc5ad0a05 0x18542dc85e9090e)))) (q (q (q (w 0x164444b86bd0cda 0xb041d886090c0e 0xdc419682a70676 0x1fea43cc8790c32) (w 0xa9c44247fb902a 0x1d52442c371065a 0x11442b480b10392 0xadc2c684870892)) (q (w 0xa4c17f8a4d0bca 0x155c31086250b96 0x1d563f388150e96 0x1d5440e85971119) (w 0xdc415383e70b86 0x18542d686070b72 0x1d9c40889eb104a 0x1af433686b90d2a))) (q (q (w 0x17043fd4755910a 0x18542dc888c902b 0x13e4408859f104a 0x19b43aa881b0a9e) (w 0x186443c88850d7a 0x61e1e982a7030e 0xec41fc81830f4d 0xcb4153861906e2)) (q (w 0x21e62d688488eab 0x19e434688b100b6 0x131c2c887550d76 0x202419d86090c0e) (w 0xa9c1968187104e 0x21ec403418787a6 0x3ec2db86448eab 0x2cc09b813b08d2))))) (q (q (q (q (w 0x54408b85e90bce 0x1a14329866d029e 0x12342a486fd0dee 0x4de0c2852100b6) (w 0x13bc279886d10c6 0x219442f84c70956 0x23c240446981a2 0x39c00385510436)) (q (w 0xbb42f880bd12a6 0xb042e085610aba 0x194c45846458762 0x182c22246f78d26) (w 0x10b438886b510bf 0x2514322861490f7 0x182427c87570c0e 0x181c46c83a50676))) (q (q (w 0x210a3abc33b0c12 0x1ea4150875708d2 0xdc41d283b10fda 0x182430385910c32) (w 0x1d541e9833b1202 0x4dc4084469830e 0x12ac27784f31036 0x3442638813101a)) (q (w 0x172c4b58824826f 0x17842dc86148eaf 0x20723abc87b0eae 0x204402d87570b42) (w 0x4dc40c88d909f2 0x18641b883ab0f46 0x181c15084c70b22 0x1e2419f87e70c12)))) (q (q (q (w 0x1d54234880b1012 0x4de01383d3030e 0x1a34458805b1145 0xcb41fc86bb0cf2) (w 0x1ffa0c3c5910676 0x1e540c38469853a 0x18641b883af0762 0x131c30384ef09e6)) (q (w 0x61a3aac33b0c12 0x1ffc3de829d0306 0xebc1d888d909f2 0x131c3aa861906e2) (w 0x20ec19d86090c0e 0xe94438418787a6 0x4dc40f81870c32 0x170c30a4187804e))) (q (q (w 0x10fe004843e87a7 0x181a3aac8670fa5 0x1fb43f48757867e 0x100c1e682ae8f13) (w 0x19621e6c33f0812 0x97403c824b0c7a 0x17f40c3407984be 0x16c2d6889a830f)) (q (w 0x1aec33c868d1162 0x1ed4196818307f2 0xe941d882a110d2 0x181c2c8861906e2) (w 0x1fdc19d8609098e 0x1966463878f1202 0x1f4e1dc86251199 0xcac32686bd07e2)))))) (q (q (q (q (q (w 0x25241b1486786e6 0x97c0398159026a 0x1ed446686150b72 0x31c06786b30d2a) (w 0xfe448b86b70d72 0x226c27c88c3031e 0x73c1b9886700ee 0xcac15383d30fee)) (q (w 0x17841dc8a5e82b3 0x1af438885b907e2 0x2334326868d0c2a 0x27ac2c8889b00ee) (w 0x73c1b981590c0a 0xcac15383d30fee 0x240d94159902e 0x1e3c0ac88c68367))) (q (q (w 0x1ff43454159909e 0xcac2d6889b00ee 0x187c3fb82a1039e 0x1fdc1bd88c7102e) (w 0x56443487570c3e 0x1e3c41a8659102e 0x5660138187109e 0x61e04a808d0579)) (q (w 0xdee21085a30ac9 0x121c12f80730161 0xadc2f085e50456 0x18841ee8a4d0b96) (w 0x47c02688f10c4a 0x17c424e88d3099a 0x20043b788b70aae 0x1af433686b90d2a)))) (q (q (q (w 0xa9c1fc86bb0cf2 0x23c21e9c873065a 0x238c2cb85e11112 0x22dc2e080b507a6) (w 0x19b406886150b72 0x60c19683f90d7a 0x21cc153861906e2 0xe941d783b10f7e)) (q (w 0x232441e82c10c32 0x23c21e9c8e90f32 0xf4c4c6461f8cae 0x18320acc02702b2) (w 0x23ca1e9c5ad09e6 0x13e44f546598cae 0x219e2fe88228ffb 0xe84401487b9196))) (q (q (w 0x76c06f871a910b 0xbac40187c103da 0xdc41ba83770e82 0x54244bc2c10676) (w 0x190e0a785230c86 0xa5415088850811 0x77c07382ec910b 0x251410d800f000e)) (q (w 0xc2420182830746 0xb0447983cf080e 0x1d9c1fc44078676 0x1d9e153832d031e) (w 0x13bc46a842d10bd 0x2514472876711be 0x229c02d86f70dae 0xcb415388970b5a))))) (q (q (q (q (w 0x1644263840710ea 0x21ec19d86070c12 0x20fc42d879b1196 0x9c0ac88ef11d6) (w 0x4c00886d0804f 0x17f43ec41598012 0x12743228502880f 0x17c405e80e70012)) (q (w 0x15842ae85c105da 0x16b44a286190c2a 0x1d0c30386091336 0x1f1c160833b0fae) (w 0x7b41784407880e 0x217e2fe87c68c8b 0x21ee3ec87cd0cde 0x1f620acc7d702b1))) (q (q (w 0x105c01d47d790be 0xee0a884a900e6 0xec290854f0fb9 0x242c33c811f009a) (w 0x1aec17082e30d06 0x1b7443f86090d72 0x1e7c205818301a2 0xb541d783b1013e)) (q (w 0xeec30c83710fae 0x101c3e4887b0f9e 0x1dec3ec87e30fc2 0x9e01387430f96) (w 0xee0be816b0231 0x27e14c83bd07e1 0xefe0be83bf07e5 0x101e20984150be1)))) (q (q (q (w 0x102e1d783b10f41 0x11e623c847f0bcd 0x1b76160833505d5 0x1d0e1d283b10f51) (w 0x11723ebc3b10ef1 0x432086610b9e 0x37c072871488bb 0x8bc00d823290f7)) (q (w 0x37c07286f88037 0xb0419a82e890ff 0xa8415387ec9147 0x2236336888c91b3) (w 0x1b0a47bc18f1229 0x17f440f49018b76 0x2546276854e922b 0x4c00480110029))) (q (q (w 0x22ce2e080159166 0x47a00ac5c70029 0x8d20c0c0550302 0x17d4013429f853e) (w 0x6ce45681b292c3 0x60c4618a6d1425 0x21a43fb87b511f6 0xdc41d283af0762)) (q (w 0x25ee2fb8816915b 0x1e3c30c88c7115a 0x22b42ce88c6915b 0x1c6a456c02712c2) (w 0x22ec00980090022 0x25861e7830a9177 0x8ca1e3c3c705f1 0x232a0dac235036a))))))) (q (q (q (q (q (q (w 0x22b601388ad0bea 0xb7617b82dd05f1 0x284a4c1c04f13bd 0x17d43ec49978306) (w 0x269624e85f09333 0x9e4568999004d 0x22b62ab85a30acd 0x47c254804f0839)) (q (w 0xe843d0499993d2 0xb1437349b58746 0x62c1fc49dd858e 0x16dc4aa49df854a) (w 0x279e0f789e68b6f 0x8ba1e3c0f1078d 0x1b9a13bc27b04ee 0x151213dc0e501be))) (q (q (w 0x17c20b1c16302d6 0x20720b5c4a1058e 0x17324fec8110b4e 0x17a42f084930916) (w 0x124c0c689928b9b 0xb14389418d89be 0xcb44144993858e 0xa9c4964a018642)) (q (w 0xcec16082ec925b 0xeb406f82ee9447 0x41424f896e9457 0x1e94072870094c7) (w 0x1e84253848294db 0xb044a3874094f3 0x7bc0f9848294f7 0xbac17882c7058a)))) (q (q (q (w 0x1e8c1d387e694fb 0x29fe34e86ae874f 0xea2441c88305f5 0x5dc20143a98742) (w 0x27a2540c4c50212 0x2a0e19680d10306 0x862542c4ef0c09 0x16342c48a878522)) (q (w 0x7dc0e4822c9513 0x3ac063830d1446 0xb0419d811d023e 0x1d040ed827a845b) (w 0xb0419d83ad05d6 0x2a362e585709517 0x3bc07981fb08b9 0x15c420d84190922))) (q (q (w 0x110c22284b30aea 0x16c36b86e90e0a 0x106e428842d09c2 0x1e9a1d4c34b0751) (w 0xdc37c445d8746 0x3cc077865c951f 0xb0419c830c9523 0xc2c10b89b09527)) (q (w 0xcf619e8a510612 0x27042bb866b0d59 0x5bc08449b18402 0x131454aca8114a3) (w 0x2a661e788f2952f 0x152431c865910e9 0x16b4453465991d6 0x1bf432989e91537))))) (q (q (q (q (w 0x19642468a9a953b 0x3ac54c830a953f 0x196437e8653022e 0x23ac26f805b091a) (w 0x208c43a82c11536 0x614068832b065a 0x86a08bc6030a42 0x24ec18681b90796)) (q (w 0x24ea301c2c11446 0x2a7454f46598e2e 0x3442d787e3022e 0x23ac290818509be) (w 0x177c497411791be 0x19ec37f864d0466 0x103402d867f0cea 0x239445385df8402))) (q (q (w 0x164419085a10b5a 0x1f8a38bc8eb01a2 0x20fc38b8a9b8b5e 0x182208bc8df022e) (w 0x177c3f147178626 0x16bc47288eb114e 0x164438b85a10b5a 0x177e08b88df01a2)) (q (w 0x18e4304833f10e9 0x23ac45387e3081a 0x45c46f85ad0b5e 0x18222efc5df107e) (w 0x45e2ef8313022e 0xbea2efc34b1441 0x23e41198055142a 0x19ec48c86ff0c9a)))) (q (q (q (w 0x1c5e15382010cea 0x20fa2efc5df1045 0x5e444280f51162 0x16c27089e90236) (w 0x23e654c893a910b 0x15d40fb8a990611 0x1644190883f0582 0x239446a842d0696)) (q (w 0x22142d688a70b42 0x229c47580d10b22 0xd2c34887030b5a 0x23e441f488591aa) (w 0x1b9425980eb01ea 0x235421688850cea 0x168447281170bbe 0x208c2d688a709c2))) (q (q (w 0x1d041b889d2910b 0x80441f82c10676 0x27dc11981c903ee 0x21d41968183054e) (w 0x3442c88823110a 0x13842d088e511d6 0x1a442d688a700b6 0xf2c3f848858bfa)) (q (w 0xb04301893b061a 0x12cc07580f5107e 0x177c1a588d5085a 0x2a0c43a85fd1046) (w 0x1384442867d0d3a 0x16842d688e5114e 0x88408b814b0222 0x15cc33586bc822f)))))) (q (q (q (q (q (w 0xc341dc81f707ee 0xba22efc2c11276 0x180e0f082c3072a 0x18941a181770211) (w 0x12f4261849f1442 0x45c54d466b89de 0x1fc619f8608822f 0x1992442c1c104a9)) (q (w 0x29ba332ca1b14fe 0xb3c4d742d185a2 0x22161448884859f 0x180a148c2910c45) (w 0xdcc4114603869e 0x19b435e4897912e 0xf0c0bf83f291f3 0x28de0f48a36935f))) (q (q (w 0x282a537c1f30df1 0x281c1fc4a9989ca 0x2a6e2ab858c940f 0x804441c42d1105) (w 0x21342e08466953b 0x1bfc546862088cf 0x1654220885d0d9e 0x21442168853091a)) (q (w 0xcb415380768d9f 0x1d76273875c951b 0x20de2a488370bd1 0x186430b852708cd) (w 0x2a8635d83ee953f 0x181a4f2c35113c9 0x191c50d4aa38b5e 0x3d408c86751232)))) (q (q (q (w 0x2a144138851099a 0x210c0c180d11242 0x2a7c1d887a7074a 0x17e442d85f510b2) (w 0x209a552c5fd1012 0x7440e58a230e2e 0x138454189f70392 0x16b442a88571092)) (q (w 0xcb455285910b42 0x211442580d10306 0xebc3f583a51086 0x1f2c54f83b10f4e) (w 0x20242fc885b1262 0x213c2fa88590bfa 0x7444f2878283a3 0x17f440485f510b2))) (q (q (w 0x2742db41d1909e 0x15242f485e70782 0x10644e082331482 0x1a74396870d094a) (w 0x1bfc36786b10d26 0x15d407c87050e06 0x212c428842d153a 0x12342c88751108a)) (q (w 0x18e42d6884909b6 0x215c15381d110a6 0x168442a82010636 0x27bc42785f510b2) (w 0x21642fe880906a2 0x24ea04ec84f0bea 0x1be407e8a931062 0x209c51181f303be))))) (q (q (q (q (w 0x8842fe8809013a 0x213c2fa88590b42 0xb1453782f0813b 0x106639c83a5058e) (w 0x216c1a8809d1086 0x20242fa88590bf2 0x106204ec84f0bfa 0x297c42e44198696)) (q (w 0xcb443780cd0772 0x33631c82a7031e 0x215c424809d0f06 0x74442985910b5a) (w 0x17f440484191086 0x17e442d85f510b2 0x165c066409d909e 0x270448d83f6819b))) (q (q (w 0x63c2dbc647094b 0x7444298639065a 0x202420c8843054e 0x216c2fa88590bfa) (w 0x1d3a34ec84f0bf2 0xfdc42486b71232 0x18e4196818f10de 0x210c15381d110a6)) (q (w 0x21642fe88090832 0x213c2fc885b0bea 0x209c323869d10aa 0x21642fe88091242) (w 0x1e0c04e884f0bea 0xd4430341d190ae 0x17f4404809d03a2 0x27642785f510b2)))) (q (q (q (w 0x202404e89310f95 0x213c2fa85fd10b2 0xb145478568813b 0x74604e85ed0176) (w 0x12ca20cc1850231 0x1b54404464790c2 0x16bc303834f0d3b 0xb1419b8a1c8d9f)) (q (w 0x1c0e1d28a048dab 0x216438bc5f5109d 0x1812367c6cf0e73 0x1d3e38b8859098e) (w 0x210a502c34b01d1 0x3a442989f30696 0x252417c4a1d909e 0x1eb63d688509483))) (q (q (w 0x16c42484f91439 0x1eb4357867d0236 0x3d442e86050c0e 0x1b3c3e5809d018e) (w 0x1d3c0888007001e 0x248407447ad90a2 0x209c003800f013a 0x181a3d6c1110f5a)) (q (w 0x281430348518626 0x19ea502c007001e 0x167c4f488550146 0x18e40c7848d019a) (w 0x13cc429884f1092 0x2740638605150a 0x1b3c3e582a710a2 0x21443d68a051086)))))))) (q (q (q (q (q (q (q (w 0x215c3a78111013a 0x1eb62bd89968e9f 0x10a23a7c74f0e71 0x15a42b384711132) (w 0x20241a8855903be 0x2164003884f0bfa 0x1d3e3a787830e2e 0x20da4cbc9770851)) (q (w 0x123426d86390312 0x279442948378a42 0x265c2b585b9106e 0x1e9c073884311b2) (w 0x2741d783b1074a 0x1c00786cf0f96 0x77c2ac88570b22 0x16b442485fd1012))) (q (q (w 0x210a4f2c74f109e 0xd441a58783019a 0x279454f82e910a6 0x16842d688551092) (w 0x17f440482c503be 0x1b3c3e58857109e 0x17e4427474f8e9e 0x1ce639c874f10b6)) (q (w 0x27407180dd0df1 0x21e23a7c69d0e72 0xb8c4218607019a 0x270c30b8853074a) (w 0x1b3c3e5809d109a 0x21643a7878310ae 0x21542fc885b0e2e 0x33634e884f0aae)))) (q (q (q (w 0xd2c42186390b6d 0x6144908607104e 0x214455282a110a6 0x3342e1855d0fd6) (w 0x1b3c3e5855710aa 0x21643a7878310ae 0x1ce443f87a70e2e 0x213c2fc885b013a)) (q (w 0xb7c0e840cd8d3a 0x143c42485f10b5a 0x6bc31c8137081a 0x1c5c42c885710a6) (w 0x1ce443f87a705aa 0x17e442d80cd013a 0xcb41f3869d109e 0x1d3c3c186cf0f96))) (q (q (w 0x2884329841a83a3 0x16841718a8310aa 0x2a9454f88490b22 0x212c19681d10ffa) (w 0x1b3c3e58751108a 0x21643a7878310ae 0x1ce443f87a70e2e 0x17e442d8509013a)) (q (w 0x2a5a0e8c69d109e 0x10dc2f885030176 0x251428785ad14f6 0x19bc54f86070c12) (w 0x74442183a50696 0x1c5c42c874f0ea6 0x17e442d80cd013a 0x119c05dc69d109e))))) (q (q (q (q (w 0x74642785f910b6 0x212423785ad0ac9 0x18e409b840d0a6e 0x1f2c42181af065a) (w 0x1e0c38b88590d9e 0x1e9c16a88570e9e 0x216c04e873910fe 0x33434e884f0bf2)) (q (w 0x240c05d885303a2 0x1a7442785f910b6 0xdc4cb40bb83a2 0x1ff454f82e70ad6) (w 0x216c06681d10176 0x216434e884f0bf2 0x181204ec09d0e2e 0xa4c2ec40bb89f2))) (q (q (w 0x181a066c6250c42 0x255c08d413786a6 0xf442ec41d185f6 0x176216fc6250c42) (w 0xb8e310862507ba 0x186217dc18f1279 0x167c2f3441b88ea 0x13fc4f54467891a)) (q (w 0x1a762d486068b6f 0x19fa01cc0390851 0x79441546cf819e 0xfdc47c85e48e2f) (w 0x1c5e2e187168e73 0x10da01cc0390ac9 0x25d23a7c43909e6 0x12342a3475183c2)))) (q (q (q (w 0x159c2e084288a8f 0x228a3a9c5590ad2 0x7b437c48278742 0x21261a88898908b) (w 0x11162ca842d0889 0x8f22cac4f31141 0x472425c029006a 0x12c2426c3f313a2)) (q (w 0xd0c34e485181e6 0x21561a18aa290a7 0x255242bc42d0965 0x183242cc53b0a72) (w 0xd5c551460d8b42 0x32c06a800090f3 0x8cc4ae82fc90ff 0x215e07a88569133))) (q (q (w 0x1be616282c70df1 0x127c08481770c49 0x220a450c4bd0986 0x15a2441c0f509ae) (w 0x169c28148f98392 0x12d637284b4927b 0x19760fe81f90cb9 0x1ac408e81651435)) (q (w 0x18120b2c0f50ca6 0xad42f449978b5e 0x16a42d98436856b 0x2796277866b0c0a) (w 0x28f41e8821f046d 0xba451f8401058a 0xac41d481e10742 0x27a630385b30d3a)))))) (q (q (q (q (q (w 0x29d2502c3d10c49 0x28762ab89c5150e 0x6560d08195012d 0x686099816f025d) (w 0xf462eb83d10c45 0x220a51ec4850c41 0x11c4874a6f8402 0x243e23086db0822)) (q (w 0x24ae16383491255 0x11ca4afc1df12bd 0xa3c0e3447388ee 0x5b44dc44778516) (w 0x22dc2e080b482db 0xa9c19383f09373 0x10fa547c38714f7 0xb0c4d5443f8f66))) (q (q (w 0x114622884348f67 0x7ac0ec84110b19 0xb344fc49ab8aae 0x2a5e19483f293f3) (w 0x36e06d80cf0f1d 0x2a7611c80a70479 0x2a7e318863911d5 0x20a2552c2cb0821)) (q (w 0x1f22553c327062e 0xc5655387cd062a 0x2aa6193832b0f09 0x2aa43e683290ef5) (w 0x4b401481309553 0x5ce0b9810a9557 0x1e3c3c984c90f21 0x137c26688ce955b)))) (q (q (q (w 0x230c26988c0955f 0xbc2556caad155e 0x285c4124ab1875a 0x2ace2fc8816942f) (w 0x2ad643b831d1081 0x1fda55bc3a30db9 0x28fa55cc8690546 0xe641b64abb83ce)) (q (w 0xe5c1754abd8586 0x2aee0728aba957f 0x1b4a4b1c2c512c5 0x902560c1d703ce) (w 0x2b160318ac383d6 0xc3205fc0bf02e5 0x109422b41738422 0xb2c4f0406380c6))) (q (q (w 0x8e4015823e93c3 0x8341ee8308958f 0x8e454e82ba9593 0x152437986108473) (w 0x2b2e0c285250de7 0x2b3616380df05d9 0x2b3e02380490619 0x1bce29281890de5)) (q (w 0x2b46189869d0199 0x10dc569c57f0c41 0x290c04e4ad58096 0x12343168aca95af) (w 0x1241874acb89ce 0x17643104ad9808e 0x185a56ecac915b7 0xe1c3c24adf875e))))) (q (q (q (q (w 0x10a2570c79b0efe 0x5dc1844ae3806e 0x123c2234ae5861a 0xe6c0a0815e891f) (w 0x127c08284c495cf 0xa0c2ab821e95d3 0x212c01b82410ad2 0x1722575c0070052)) (q (w 0x2b4455a426b84d6 0xc6419587c8956b 0x201c19087c695db 0x1b411e4aed95da) (w 0x12c21a406d953a 0x2a762ab85da886b 0x13124a9cacf12a5 0x2a6a183c5ef060e))) (q (q (w 0x16c44dd4aef8b4a 0x131422784be9377 0x17e0f1805e889f 0x2bba0f1c2c90611) (w 0xb343894af18422 0x24b6196892c95e7 0x129c4b18abb0da5 0x4c00886d295eb)) (q (w 0x43c0984af7917e 0x2be64e88118821f 0x106607a84d30831 0xbb257dc62d0c21) (w 0x2bfe0718afd83ce 0x26f41208283043d 0x9441b5421f80c2 0x165c153822e937b)))) (q (q (q (w 0x22fc0048af69603 0x10de025843695ef 0x1d3a21cc04b0871 0xb0c37c474f8096) (w 0x114602584508df3 0x1d9205ac8b70169 0x170c3ff47658fea 0x21ee070887a8feb)) (q (w 0x1ffa1d3c9b5074d 0xde444b4015802a 0xdee2ab837a912f 0x2b1245bc2c71455) (w 0x16c403149b58b62 0x17e159805e80c7 0x277a515c32114dd 0x168c50e49df865a))) (q (q (w 0x132e2658856943b 0x273242bc5a51355 0x2b3c4b349ab9376 0x1d9e31c876692cf) (w 0x1b52437c63910dd 0x1c3a946d5801e 0x1bce1c686f28ea7 0x12923aec6390eb9)) (q (w 0xfc54844a58636 0x1976020865c9377 0x256a23ec47d10b1 0xd1c4f448598632) (w 0x1eb60a587ac92b7 0xb724e6ca3d1495 0x11e42e642dd8642 0xadc04782be88f3))))))) (q (q (q (q (q (q (w 0xafe00686d4856f 0x1d722e6c6310de5 0x96c3d64631865a 0x1bce04785d88dab) (w 0x14522efc33b0bbd 0x7b438d475d8286 0x2aec38d47ad83b6 0xbe24f4c4a712c6)) (q (w 0xf4410c495792ae 0x163c2c4855b12d6 0x74c0e686408433 0x28f60708abe87a3) (w 0xc240e3828b07c5 0x19c407d4a4b95ca 0x127c52b40fb8c7e 0xdb60a1836c8c7f))) (q (q (w 0x572338c1df05dd 0xa4038415d8286 0xba41628a6c80e3 0xf241b54a5785e2) (w 0x50c397867294df 0x1a8c16b46738736 0x6c15385d28d47 0x198404480010e12)) (q (w 0x106c30b400188fe 0x2261a7869c8037 0x106e27b84ff0869 0x11fe0678183122d) (w 0x4a2e9c5c50025 0x20c00947098b8e 0x1cbe00680070ce6 0x1f1a48bc2a70e71)))) (q (q (q (w 0x9c2548c81f054e 0x19cc12981dd0ba6 0x1cbc1cd800d000e 0x174e279862683bb) (w 0x2a9c405831b100d 0x3a61aa80e88c4f 0x8ca339c5f711e1 0x17e4464472f8d26)) (q (w 0x2b1648c82fc954f 0x231a581c2830439 0x17e44344b058bf2 0x2c261a78962960f) (w 0x22fa585c01b15ed 0x4a242c4850c42 0xd1c4b148bf8a56 0x22fe29988be961b))) (q (q (w 0x972587c34b05d1 0xba2588c29d039e 0xc5c4e04b13866e 0x130c07582fc862f) (w 0x2c5608184c485fb 0x28d2334c1910cd1 0xe641754b1783de 0xb0419c82ea9633)) (q (w 0x2c760e782d69637 0x2c7e160833905d9 0xbc2590c49f0211 0x38458d4b2381c6) (w 0x2c9e1c6892c964b 0x57a594c2a707e1 0x12ba595c0e50102 0x24d42f04b2d885a))))) (q (q (q (q (w 0x2cbe1928a1a926b 0x284a598c41708ad 0xe7430b4b33831e 0x2cd61cc8616873b) (w 0x2cde18f83bb07e1 0x1862592c3b11649 0xdd459b4b398732 0xc3259dc6350546)) (q (w 0x27144524b3d8592 0x114a59fc8e311a6 0x2d2211c423092a 0x1864229c52d0a4e) (w 0xcc2398428892b 0x1d7624e875c88e7 0x2a605480af047d 0x155c42b89ab00d9))) (q (q (w 0x215e14a8240847f 0x156c05a84230e25 0x298c21989b30b1a 0x108e10885ab09da) (w 0x2bda11fc5a5047d 0x1f0c276c01b0a56 0x149c21f4a638c32 0x186400d899f1683)) (q (w 0x243ac84069687 0x2d162428a5d0022 0x55c0b085110291 0x13b627686188293) (w 0x2d1e3d0852b0ec9 0x2d263d4852b0ea9 0x14b457bc52715ed 0x65e24281969697)))) (q (q (q (w 0x262204bc485012d 0x12144e14989890a 0x259e24289669387 0x26524c8c4851321) (w 0x12144d34995890a 0x29362428a4c934f 0x4a4b4c48512d1 0x12141574013890a)) (q (w 0x462428010855f 0xcf2004c4850011 0x12141d4433d890a 0xf3624283cc8753) (w 0x256a0cac4850329 0x12140b6495b890a 0x77624281dc82db 0x22fa384c4850e11))) (q (q (w 0x18e44764485890a 0x2d3600986da917f 0xc0631283010985 0x1ed45a7c3b31249) (w 0x2d4e4658b518fee 0xfe25aac2ff0c49 0x16325abc18f0c72 0xa8c5ab4b5985fe)) (q (w 0x2d76295815896b7 0x6ca4fdc63913f5 0x6c30c8b5f8a56 0x1ed25b1c3b316c3) (w 0x25a5b2c8c30a62 0xdb405a46f38de6 0x2bce1658af296cf 0x2d25b4c0eb0239)))))) (q (w 0x1efc5b5c5330a56 0x2dbe10a895296db 0x18524d0c2c91341 0x4c38f4b718b82) (w 0x2d325b9c0110012 0x5a6c0090022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1814557790129873274083831637987498356094508185763088302086),(4,14631403653),(8,14631403667),(9,14631403683),(10,1139541012483276844),(13,16980222140),(19,66497783024292733092102268),(24,918828893057810573),(28,8707908162162964103333),(29,693275137234948523123475161108),(30,193140408490553001469529890820),(41,1121523315238314168),(46,31132238197548901095252000),(47,6789181034780523896965),(49,936859236700594309),(54,574464631308560197744541761668),(55,900812294115631236),(56,900812294652600457),(59,732894658104826098746225098777),(60,224496517633718386492145986908729745885438107503951876),(66,465518653890705178656339263620),(68,136904701288617),(75,95668115996806),(78,1523770),(79,792320313167218022068265541673),(81,70619943367068690881059044380163776560),(84,8560230603689764896913),(90,136354073247864),(93,136904768757961),(95,117658147291287),(98,8080475629690918437011),(102,2089190),(109,83566440718357),(116,75262753547488015122841732),(125,1744480360882367976155257424183302),(132,819742003801809042),(133,963857191877664914),(134,963870386017198226),(135,4381530368342877992108847482945672),(139,76171514163677233965932569),(155,136904768495785),(162,66801232054392092378579076),(163,860289793879400594),(164,465521675725584822268471689356),(172,119860459012136),(174,66499000599488434414002316),(177,106390194929469984315006999),(178,1072082673599156540547730186248),(181,124259512262803),(182,797232802361991302),(185,8523224525002509721750),(189,84931761631310316464373792),(192,693273020434064475570141560849),(195,105564995911839),(198,106390084321065884673318929),(202,869290396399935622),(203,1013405584475791494),(205,88521357598816),(208,7969822189595405746312),(209,3416373),(215,1008911880453062808),(216,70126220906306276448059542),(217,14631403604),(218,89464347826477860678557704),(219,1927563732809187363),(223,16711868617),(232,217894373905014531829954412552),(238,102815948365981),(241,855786745887121574),(265,136902620913736),(268,77077802695573816066187432),(269,1035923583082487970),(270,1035927981531660455),(271,41376927457341589106022591247286476933),(278,3300891447009417173950232739321571116539125768),(280,732891937394538162075562434568),(284,574462213456943489783199744164),(287,69822845609129569969963154),(294,846777897163530403),(309,1135037411917013169),(315,89464606297072073175277604),(317,815240603533221972),(319,124825649438156246720266278),(328,140200484659367),(335,732891937394493123879929782280),(343,869292046472691846),(346,99438871538752257765539888),(347,105564995944616),(348,252563344724350988826827685894),(351,7896030721796641939608),(359,855787295844180131),(360,855787295844049043),(366,6287740115727710018373574700695556),(367,17114644673),(369,17114644663),(378,911162558709718157057434427433),(381,792320314347832162432544219161),(382,767588114284186658922836713510),(384,9408812373322172407991),(387,968382783818195111),(394,864791195288018997),(395,11437445230550093045801),(414,69822587350213885338714246),(438,8080529691580627828893),(445,129757875904713),(462,139104060137645),(467,869298635421351964),(468,77078208348275562740187270),(479,792320313167218022068265410585),(482,9187550532427432140966),(483,11437247068867953680409),(486,75262753561000464883122310),(488,119988322805682997972582406),(489,136903627710648),(490,846779546565206189),(515,801729803912790148),(517,1139514621720625180),(518,2596428233035879711148225352409113),(519,887298196832829572),(520,109412279795844),(521,950348591616016516),(522,1022406185653944452),(524,693275741660924309344107044884),(525,136903761911961),(526,1459208065542299652),(527,1459212463857246212),(529,614088083253634578787188678776),(532,112163609419908),(535,179227241021511),(536,221502996771234556521846212443086355590612596992049156),(538,14362935495),(539,15436677319),(540,15436792007),(542,99136086609449551411879961),(543,119860458913820),(546,812122821726039217393512292360),(551,1049456924771819670),(552,119311374540937),(553,1139547060267884664),(558,7121294495048188510236),(560,986377388634980484),(561,900808995714924616),(563,911162558709727160407928733737),(564,774680712921358377),(569,1017923480170299533),(571,8338788606713825362083),(572,4103511359879034376757658085426249045511487494),(574,2150175607069896720337866078683142),(575,2596309379608474481973849086992409),(576,114912656949392),(577,774708206148550700),(578,139103053308061),(583,812120101421584147895967424520),(586,1139547060267614328),(588,123159329734856),(589,1139511872942612643),(593,119861130453138),(594,316943782295268410074354491424),(595,846777897163399315),(602,15237433991633413128214),(613,103366957998189880329822233),(622,1008889887535603797),(630,139654956810397),(652,10200981528),(657,871548477452536439868466921501),(670,1576312102422495262),(675,871548477452536443167740338208),(678,8302025743848065728657),(687,136903694680233),(701,837764099160416317),(707,77077544292515455434113174),(714,1121514518205628585),(731,16711753881),(742,37782916796574630708518941),(745,75264155635161002522738824),(746,1648378493627318318),(748,16040902830),(749,1144041864204927174),(751,2776691893986474791096620844653014395933556768),(769,1121499123700572329),(773,123709823385681),(774,136904701575352),(783,136352395354232),(787,864791196093325353),(792,279803768023152512159233417241),(797,9150400301163470823544),(798,14352044320389790793794),(799,118761685459091),(800,14647012050793696116740),(801,1186354490606642894207196082711900135815570682898588862988885260550148),(802,6936804533563640938629),(803,1265559879641776150),(804,136903694672053),(805,136903694655641),(806,3481897),(807,905323042246541465),(808,14610172612439680614406),(809,3547417),(810,833265447134494760),(811,17114341559),(812,5050889499344677236342639264309398),(813,3219725),(814,1582191373794258791636246970105860),(815,14351918195407746891782),(816,14462598659850004201478),(817,128452426897000134244384806),(818,28412966877252668013076505),(819,3481929),(820,1012664271464551554390421651462),(821,77078208492409444191510680),(822,3481969),(823,139102986444981),(824,846776247694680212),(825,17047683125),(828,3449113),(830,3514649),(831,693275741144415467583658205204),(832,3186971),(833,3416349),(834,3547421),(835,3514697),(838,3449129),(839,136904701575369),(841,3547433),(842,3416365),(844,2089135),(845,3547437),(846,136904701313193),(847,3416379),(848,1148544360092328098),(849,10367340416192292880404),(850,111229994015636605253779504),(851,1265542285307985942),(853,11843273600171770306601),(856,3547447),(857,3383611),(858,3449161),(864,3547457),(865,14499618272979467206722),(867,3252549),(869,16040902833),(870,136904768676041),(871,693275741144415474181533311001),(872,756693807639068712),(873,139648849559684),(874,3772827801924709484113824456089625),(876,2292174757820739162940198795452420),(877,963859390498111574),(878,869298094457921684),(879,55617081735402543207702664),(880,136902688047257),(882,3383639),(883,89070240825428),(887,810737003167514676),(888,12949965645805820968966),(889,1076486766456979590),(891,589399635463097594981436792041371045404680),(892,99517815881786),(893,864780198695960640),(895,3383655),(896,819744202422255670),(897,1139516820744978601),(899,1396207697866981431),(900,1139541012483776675),(903,3121521),(905,1116981777828708472),(906,729666712316706840),(907,1139547610425958569),(909,1134996176338190460),(910,3088753),(911,1008895386771816544),(913,2596448042192239065448278172811284),(915,792320313167227029267520266281),(916,71636086715060426458071173),(918,3514721),(919,130870057148278909912268808),(924,21269940117223319196903894327331520544),(925,15237474509734327803945),(926,1139511872942653613),(927,12080840728),(928,1121499673590669476),(929,1139514621720789020),(931,75263602129241704745992344),(934,136904701567177),(935,136904634474695),(936,9334881263146218397865),(937,1139538262496673955),(938,119860459208768),(939,136904768495799),(940,14631403655),(941,95668115996756),(942,990912328974688413),(943,111229993524735998929010736),(945,9298280527662651588680),(946,119860459044908),(947,279803768465896887926265290777),(948,1144051206966386752),(949,118761685827607),(963,734172511370125458),(964,9187523478383202058284),(970,1008892082800304153),(981,1121501872680386624),(982,9297974259800998035580),(984,10368218635162261839897),(985,855786745685713050),(999,756688304644497463),(1000,2695465),(1001,688191),(1002,1044959371787010180),(1003,9334903781142609231896),(1016,136903694753975),(1018,139104126631980),(1021,119860459110452),(1022,16711950537),(1031,1121523314231378052),(1034,1139541012483833908),(1043,869295345544568996),(1045,136905037242532),(1046,1121498019557539892),(1047,1121520017039089824),(1048,1035932928931324066),(1049,119860459126838),(1051,2292179711696774761222180664901661),(1058,56221729112648395598741562),(1059,977391630326628436),(1060,1121523864054440089),(1061,8560118005452541960325),(1062,21269432945554720984623190829835665416),(1064,12617996333166656479257),(1065,136904701305001),(1066,16711606441),(1067,8560118005452407636017),(1068,217896187293811511616619069460),(1071,98967321485352),(1072,2810137),(1075,138550545711189),(1079,279803768465896887926399508505),(1084,16711491737),(1085,815240603533221912),(1087,118780098020886115820675078),(1089,31133049917339089525587993),(1090,11544125607),(1091,136903694753973),(1092,2089071),(1094,128457776750054823642857520),(1096,963857191877664917),(1098,64684320575458385446764693),(1099,9298280510066505785403),(1100,2109524120271635943892842774183944),(1104,9408812373322172383384),(1105,869298094457921700),(1110,129757875871908),(1112,3300891436209439708202628155884250631785095176),(1113,139104127500400),(1115,815246651317002387),(1117,138553096503420),(1119,139646634565697),(1132,864785694038827049),(1146,871548476862213607912668135453),(1147,21270102361641543687986686456163074073),(1148,127558517030949),(1149,299615645498825792032363225113),(1150,12618009843414642122777),(1151,139102986404013),(1152,973055027054508584266096984109),(1153,139104060186805),(1154,2150158270771006118228631549427716),(1155,864796144299327633),(1156,139654957113532),(1157,3416405),(1158,77076068507949713904205980),(1159,986377388634964054),(1160,25942680003081725013854013281011702741382419578886),(1161,2629929),(1162,12080513109),(1163,21269940117223319196903894327331463200),(1164,3383607),(1165,2629943),(1166,255035295425023585710525194272),(1167,136904768397481),(1168,136904768413877),(1169,7121298999747328475305),(1170,16980082861),(1171,2892097),(1172,3121473),(1173,869298094323474579),(1174,792320314938127971691268382745),(1175,13208364209916567019561),(1176,16711590057),(1177,100065961246871),(1178,911200340408682802217940222000),(1179,16979435581),(1180,3449209),(1181,1121500773102297238),(1182,75264229494203688565784728),(1183,846777897163366547),(1184,871548476862227118711416299549),(1185,1121506820281933977),(1186,16711999672),(1187,128107198955685),(1188,2089023),(1189,14094319779),(1190,316932297389292600005908234262),(1191,16711999704),(1192,1013430876867469472),(1193,64684320575458385446764690),(1194,2150158270771006118235229424582662),(1195,1265545583910117398),(1196,16980123821),(1197,631424682789077917966160699526),(1198,2548009),(1199,103366442524835),(1200,9408708773487305965718),(1201,846777897163497635),(1202,828762948092846230),(1203,6789226075724264423568),(1204,105015240040582),(1205,140203706032311),(1206,1121523865665216696),(1207,8523368657784919367830),(1208,792301272401087145672706490400),(1209,828761849185247380),(1210,9334881263146218397860),(1211,16980222149),(1212,9408668240540568117398),(1213,12080586836),(1214,1139510223138218132),(1215,1139538264241578148),(1216,1139538264241643693),(1217,732891937394506636878170759173),(1218,129757943226564),(1219,8560118005452542075016),(1220,56826413405900393277423750),(1221,16643981365),(1222,16644472952),(1223,2064437),(1224,57430728741759516167766150),(1225,1116992225403764856),(1226,1148524020670529670),(1227,16711876777),(1228,3791567736222581522368451537204765861878112276),(1229,139102986346653),(1230,139103321890973),(1231,139103321948317),(1232,1148520721666203798),(1233,139102986395805),(1234,124259512541362),(1235,1148522920890466438),(1236,9297996750854388424749),(1237,8560307164883430195333),(1238,129757942677667),(1239,792320314347832161333569576991),(1240,272378244514438206083052265513),(1241,120411020517574),(1242,905324691983769733),(1243,10469974044),(1244,1139547061073166456),(1245,1764762774112797123438590556241924),(1246,7010609527555859275949),(1247,732891635790277066021579030536),(1248,11437445230550160171049),(1249,139104060465377),(1250,127008023060646),(1251,113643749955250746483474457),(1252,7932928714643804045465),(1253,812122821504678280811744927752),(1254,140200685731974),(1255,136904701567129),(1256,2629913),(1257,2051917674536093460082219793353554568872665108),(1258,1044959371854119045),(1259,17114259615),(1260,11437247068867953811497),(1261,71334187369106840803901597),(1262,99517815881812),(1263,96718788228420167501291537),(1264,855785096552456355),(1265,1062976520820433060),(1266,77078208492409442245214342),(1267,869295895300423853),(1268,623997042368907202778656645244),(1269,16711876809),(1270,12544673229832528240660),(1271,136903627571353),(1272,7932955736791659724953),(1273,693275741587177865995402526740),(1274,7969961829224420925593),(1275,2292130184724847454198364400459796),(1276,968375087236694163),(1277,871543943390394556651951104032),(1278,9187527986383426224180),(1279,97021019827456608211435552),(1280,864791187838803993),(1281,846776247694762132),(1282,17114341551),(1283,21269757464107774800830190233114116104),(1284,136904768495797),(1285,2454429082889721525773491677560861),(1286,8523251547150365376681),(1287,102266461061291),(1288,130870942632534542473625632),(1289,2454451367926048846944040179204121),(1290,1582191373794443236556237485244420),(1291,1144019870548434969),(1292,1121520565183914148),(1293,11437373172956122243097),(1294,8523364146486831284386),(1295,89466672481053505231388713),(1296,136904298913976),(1297,1121496924677243028),(1298,11843201542577732378649),(1299,215421214094099937019488895001),(1300,7121271974300132548756),(1301,3800421132487614603289),(1302,2080889),(1303,2080821),(1304,17047126101),(1305,21269432945554116374103402128552935432),(1306,842272647731773588),(1307,869298094323605652),(1308,2080893),(1309,2081020),(1310,6899911045416557453465),(1311,9187325324954447413396),(1312,1396256075975942166),(1313,17114292407),(1314,8523251547150365302934),(1315,9408884439714182324393),(1316,911162558709718157058575507504),(1317,42207573166166701167635867785179201699),(1318,1148522920622030982),(1319,93701159931524692832608297),(1320,819743653069250706),(1321,995415928669397190),(1322,55617339931263982684496008),(1323,465521072074435340836689854492),(1324,129757942677573),(1325,1040450275608510665),(1326,8154447273364238590130),(1327,17114316911),(1328,124258908168355),(1329,139654956810268),(1330,972895730301067417),(1331,12751929368),(1332,104465887019143),(1333,106115154411564),(1334,55012803243485373355442204),(1335,9408708775686597656746),(1336,801734203301724323),(1337,732891939128536614101445804040),(1338,8781695141208057897161),(1339,131403183644834),(1340,465521072037501319192173183004),(1341,792320314938127972792055275561),(1342,846777897163325484),(1343,2810167),(1344,35727262183018974099690372498061459602),(1345,84627943648315082530856985),(1346,136904768757975),(1347,1076460377775333538),(1348,70126220951332925597876386),(1349,9187302806956578938964),(1350,89464679944441726964629529),(1351,792320315381066004992599957545),(1352,810740296265924657),(1353,824258248752439446),(1354,35727262183018974099690372497524580498),(1355,792320313167227029817074647065),(1356,2454429082889168123451280391012381),(1357,127558852591782),(1358,139653547876550),(1359,138547122937921),(1360,126939609415521811590152224),(1361,16711614633),(1362,896316943174353028),(1363,16644022392),(1364,864783497632882741),(1365,7969822190145161576581),(1366,123159664853081),(1367,1008923970248548377),(1368,6789217065776431997076),(1369,12080619572),(1370,9187343339902711832601),(1371,869295345544437908),(1372,864785694039113777),(1373,9187325324954447356037),(1374,1139515171880214682),(1375,6899911045416557453460),(1376,1144013822497169554),(1377,8560118009301033877637),(1378,15237289858851003482134),(1379,8560118009301034123397),(1380,9408668240540568248489),(1381,309519165960682791220285775897),(1382,828761848245624979),(1383,101167352135815),(1384,140204444033081),(1385,140203370799303),(1386,140203370545351),(1387,17114259514),(1388,104465954168967),(1389,17114644654),(1390,9408875406673518674089),(1391,139104060088493),(1392,9298023803244316696600),(1393,112163609419925),(1394,828762948696850591),(1395,66497819940297229112336524),(1396,118210789040275),(1397,70124486759215669169004677),(1398,819754099502686233),(1399,127006881947814),(1400,127006882062505),(1401,1116993324915392632),(1402,76775976870855557114044573),(1403,1144053408674324684),(1404,97019543903250137147949076),(1405,114852565058374337016070204),(1406,6789217068525546537093),(1407,6789217068525546578053),(1408,732894659211671279963491057700),(1409,1035927981732987047),(1410,1024112),(1411,12885925952),(1412,1121499673456353443),(1413,139654957056188),(1414,869298094323605667),(1415,9187347846801680384164),(1416,742796666966704734627153920041),(1417,6936800029964349284516),(1418,968389381894627481),(1419,102816485318804),(1420,9334894775594569318548),(1421,846777347407552660),(1422,93089501971846010809688084),(1423,824258248618221716),(1424,7933050311282644942999),(1425,6936804533563036999813),(1426,1139511323186667673),(1427,792320315381066004991190474777),(1428,792320314938127972792055300137),(1429,66497856869822970247463045),(1430,12618036868861905264713),(1431,11437526309087750840345),(1432,8560226109437932273733),(1433,2454451367926380991922908166463513),(1434,139104060137653),(1435,792320315233275876871829381168),(1436,139102986395829),(1437,96718530190178667668627501),(1438,842274297670320278),(1439,9150332724075624579144),(1440,9335065932722917834780),(1441,139103321948188),(1442,66800678661077631243796642),(1443,9335047908976411115548),(1444,9335047908977753456668),(1445,139654957113565),(1446,119861130395734),(1447,16979959965),(1448,139093858418716),(1449,68175358427164),(1450,140200149180583),(1451,792315780876008606474164371481),(1452,70126220951332926201995447),(1453,792315780876008606474164346905),(1454,9335047908976143605800),(1455,1139532215451099220),(1456,139100838666324),(1457,139099832033364),(1458,1139532208202743836),(1459,614079921712958489993734758520),(1460,84630378686081858195890184),(1461,1139547059998924920),(1462,1139547059998621724),(1463,571992982470421145388640829586),(1464,16980345037),(1465,123159933714528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a925b8c52d16e1 0x127c2f84aa5859a 0x2dde295861896eb 0xc42106c20d012d) (w 0x2a925bcc3d70592 0x17b4108858d158e 0x210c1be87a8958f 0x14ac299883286fb)) (q (w 0x21a41b9884e96f7 0x21a41c388ca96fb 0xe141b987a696ff 0x113c21b437d86fa) (w 0x16a42d98436889f 0x25a401a82369703 0x2e0e0308aab025e 0x2b1c42589690255))) (q (q (w 0xd04108830f061a 0xa9c2334ac780c2 0x2e1e0338096970b 0xc2c10b8101012d) (w 0x2e265678a4d0612 0x133e46084cf1135 0x133c26484db1139 0x2e2e49383f8899f)) (q (w 0x2ea4f7c34513dd 0x8244c34b8d8b4e 0x2b3c5268990930f 0x2e3e10a858c9323) (w 0x17c15986df0e25 0x1b7e2d08a9a80bf 0x25a54dcb5d0f3d 0x4438a4b5d833e)))) (q (q (q (w 0x7960f2897e9723 0x25a4bfc8890bc9 0x15aa0ccc1a50332 0x85418441f183e2) (w 0x1c4a5c9caf30e26 0x2dac30c4b95806a 0x4060808978972f 0x2912305c60b0bc5)) (q (w 0x2a9418649798682 0xd041088ac715de 0x2b1e2998008948b 0x2e4600480131721) (w 0x1fe299807f02c1 0x2dba5ccc0370ad1 0x156c5c74b6f801e 0xbac5ca82e8971f))) (q (q (w 0x79c3894b9592c6 0x168454e4b9b83ae 0x2e762fc88f2953b 0x2a725cfca2f1049) (w 0x3743734ba18836 0x37407187129747 0x4ac015806e974b 0x23c2015c08d02e2)) (q (w 0x204373406f9742 0xae623d82b89743 0x2c6c06e80e3080d 0xce41608acf0732) (w 0xf8c01582ec88f7 0xce4160830b08f6 0x1be516806e8057 0x77c58dc1f30df5))))) (q (q (q (q (w 0xdac144821a974f 0xa741f842898622 0xdf44044ba98706 0xc440e0836a86fb) (w 0x1160228b868383 0x1eba588c3831621 0x2b1a5c3c7bb085a 0x14ac5b94ac78a56)) (q (w 0x2a4c0dc847a9757 0xe6417582e9024a 0xaa23dc3390582 0x3f449d8a93051e) (w 0x20c64188a928057 0x23345d6c5f511e1 0x77c0158406975f 0xae1608a2303e6))) (q (q (w 0x15d414e8a110e09 0x126c1dc81f7100a 0x494203893b1526 0xb0401580dd01c6) (w 0x1f942cc87770672 0x235c27f88a9085a 0x11ec04e837709ee 0x22fc59287c310ee)) (q (w 0x21dc59287c30312 0x239c5d788cd173a 0xae0378b9f11c2 0xc3a037c5f51319) (w 0x2d72106cad9041a 0x38c37341938326 0x7a44c382ed01ba 0xb041a085f50b62)))) (q (q (q (w 0x79c3734a1180d6 0x79c37d4b5d83ae 0x13dc5d74bb183ae 0xab415980969767) (w 0x1b4a0eac1d5046e 0x284428042ad92ca 0x2ecc4788673104a 0x7a451146738056)) (q (w 0xab2508ca2f104a 0x284406e80e3024a 0xd043398a2f104a 0x2a944fa402b8056) (w 0x2944b342ad8bde 0x4b6081812f025a 0x2c72339c39905d1 0xddc1be49678706))) (q (q (w 0x25ee2fa897a86fb 0x2502508c3450c11 0x2cf41f149418992 0x124048809315b2) (w 0x3f40974047808e 0xd940e343e381ba 0x8244f085591496 0x134426488c886cb)) (q (w 0xd14015860889a3 0xbba015c8cd175a 0x7cc3804a4b974e 0x7cc0ef86d0954b) (w 0xe762e1839c95b3 0x163400381b9101d 0x118a58ec5571512 0x17c259ec0110012)))))) (q (q (q (q (q (w 0x158430b4ba78586 0x16240dc8a869767 0x5c41f24a878b1a 0x2c661618b1887cb) (w 0x2ed618d832f1079 0x2ed4414832310e5 0x2c762d08b1c976b 0x19a2552c1df1549)) (q (w 0x155c4c0417f82fe 0x7b417746698b46 0x77c0f98712976f 0x2afe1618abe9773) (w 0x2afa1f2c28b07c9 0x23fa55fc0e106a2 0x2c72563c39f158e 0xecc3f34bbb886a))) (q (q (w 0x169c4244bbd8762 0x28f61618a3c9093 0x27ea322c0e30c89 0x10942b64bbf89b6) (w 0x200c1bc87ea8adb 0x9940a285348fd7 0x5160ab815b0106 0x1e941d884a714ad)) (q (w 0x75c0f3870084cb 0x1e9413283b1094e 0x14d6493894084cb 0x27ec380c92707e9) (w 0xb1c5cd4a578546 0x258c5d282f105d6 0x1b9c5ae8b229783 0x2f0e1a68963127e)))) (q (q (q (w 0x15a25e2c3891005 0xd5c10f4bc78b4a 0x24fc38f421f8b5e 0xb1c06e82ec9793) (w 0x87e003821e9797 0x186a5e6c5ed05d9 0x12d435b4bcf8b8e 0x3e64d780f90a76)) (q (w 0x1b4a25ac3570abd 0x13b24d7c0dd01c6 0x2c8c36944ed8762 0xd344b1893f1582) (w 0x2c8e0f982f09583 0x257c3698bd181c6 0x22a25e9c351127e 0x1cb44768bbf1092))) (q (q (w 0x1741f788e70d7e 0x624290829d0776 0xe643e1880510ba 0x2f4c1b883b1075e) (w 0x250c454405d8636 0xfd435f872d177e 0xa8c0c485210776 0x23b43e1880510ba)) (q (w 0xdc41d883af0732 0x1743f28ac1117e 0x28bc4128baf119a 0xac420887711c2) (w 0x384558402b9476 0x13a426e878e80bb 0x13a64bd898c89bb 0x2e4245fc533179d))))) (q (q (q (q (w 0x15224a1c5330a56 0x14da245c51d0916 0x14ac0ae451d94ba 0x186400d851c82bb) (w 0x13e027811e8a3b 0x1d524bdc5c10c39 0x9e42b9498d8b8e 0xb0419d82ea84f3)) (q (w 0x1d76295875c8ae7 0x1d4251dc92707e5 0x120a3a8c2c1066e 0xbac0f381e1058e) (w 0x2976584834f147e 0x1d043a8803514f1 0x2ac652e834f1612 0xaac24989ff07ed))) (q (q (w 0x37c07286d093ff 0x1e7c3e281dd175f 0xd40dd840697a7 0x2e419d8741008e) (w 0x2ac413240478ae6 0x126c5d785728173 0x2e43e287c90f3e 0x99655a87c88173)) (q (w 0x46a558caf907ed 0x25ea430c4b310c2 0x77443d497b8a66 0x2be6072871a90f7) (w 0x18ea5d7c6830ced 0x3540274bd583ba 0xfe01f80fa809f 0x3ee1ca81ef05d1)))) (q (q (q (w 0x129c01a81db0e35 0x2f5e1d682e905d6 0x1efa4f4c39713d1 0x19ca5eac80117aa) (w 0xcc447746738586 0xcdc3f14bd98f36 0x2be43e04bdb907e 0x2b34178896315f3)) (q (w 0x77c4d64acd8f82 0x2f760c58660935b 0x1f140f681db0da1 0x75c0f384828da3) (w 0x2b620ebc6d103c2 0xe5c3cf41e783d2 0x2e6c3f044838f96 0xd405b80e68da3))) (q (q (w 0x2b665d282ea8f97 0x79a5efc3af0936 0x2f861cc8673127e 0x76e0f681db0e25) (w 0x1f1a5dacbb50fc1 0x1b218ac3150c4e 0x39420346279096 0x14a429780109097)) (q (w 0x2f8e03e89888a53 0x56a5f2c05b0465 0x28d25f3c1410a52 0x22c25e9c7c517a6) (w 0x2be2458c6790d1a 0x4257cc7c101be 0x1fea041cae70106 0x14c44d14be98a4e))))))) (q (q (q (q (q (q (w 0x186400d8be897d7 0x2eec277894e97d3 0x10fc1c4876497db 0x2fbe30c801b0a4e) (w 0x2d0e1b883851685 0x2f3a5f4c37117d1 0x2d0430c4bcf8a5a 0x1fcc3848b3c9683)) (q (w 0xdc45f58bee8e13 0x2fbe2e08764967b 0x25b25eec17d17b9 0x344558496d8b66) (w 0x2f344d54bf18306 0xd3c0f4806d0c4e 0x17143fd406d8b5e 0x170c4e181e48b8b))) (q (q (w 0x286c53f84ca8c4f 0xa2405f87b29387 0x2f5458b40bf8582 0xe344108801013a) (w 0x62c15583f68513 0x60c06881188557 0x25d449f88448f67 0x7c03d48458936)) (q (w 0x208419c8bde80f7 0x19411b49759002 0x7962ab81e494ff 0x1372586c3a51619) (w 0xeb459544dd8a7e 0x2bfe1a68afe9657 0xf8a1bec14b06f9 0x10c15c43e38672)))) (q (q (q (w 0xae62ab8bc68087 0x572132ca0104c9 0xecc45f415d873e 0x2a3e3178a8e917f) (w 0x2e1223ac4751535 0xb2c5b74a9b8c72 0x26461a0899096df 0x2ea20eac00d03a9)) (q (w 0xd345e04b85864e 0x27a61a789e89753 0x2f9a1d9c3b3172d 0x7ac5754b978736) (w 0x11fe1c2847e95d7 0x2e0a522c5a51489 0xb2c0e04b838006 0x2e620580b88383))) (q (q (w 0x27fa59ec39d1679 0xb2c1b249ff8c72 0x295e31c8a5686cb 0xdf2023c2c1008d) (w 0xb0c07d437d87ce 0x11fe194847e81f7 0x27fa0f5c1eb043d 0x7641b2421f8322)) (q (w 0xce4160884486cb 0xdc41bb857b06fa 0x16940f2437d8296 0x1efc592882083cb) (w 0x1e645d48820908b 0x16e430e49ff8fc2 0x2f060eb82f09753 0x6241fa8927177d))))) (q (q (q (q (w 0x2f1e1bb89278a42 0xb0455e804706d5 0x2e643ea40478732 0x101a5e6c2ef1733) (w 0x2f725f3c0090026 0x129c5ca487f90fe 0x1b441784b958762 0x1f844b184a70c76)) (q (w 0xc744ab87b28da3 0x2f540f08a3492af 0xd420349639002 0x5ce19b817297bb) (w 0x1f1a506c3371419 0xfa5f9c32d0652 0xc4201fc1670166 0x7cc17641678422))) (q (q (w 0x2c5c3be4bf581c6 0x2fde1bc838b0f06 0x76e1d781db05dd 0x9ea5fccb8f0e25) (w 0xb1413d4bfb83ba 0x12ba5fec2f105d2 0x1eb4401450b8a16 0x2ffe0758a328f5b)) (q (w 0x9961f3831d04c9 0x28ce02d81831465 0x300602d82a70465 0xb261cd82c916cd) (w 0xde41c3838b0511 0x131449985148513 0x1e9451587ba9267 0x2d0c5f44b678f6e)))) (q (q (q (w 0x2d7429380109687 0xe6433986190036 0x129c58486e697d3 0x300e1a783b11576) (w 0x1e822d4c5a90c09 0x1f7a602c397072a 0x224449d4c078546 0xb0444a8095051e)) (q (w 0x196c03d428f8676 0xb04253895280f7 0x2ee42b687128cb7 0x824389456d935a) (w 0x26b60f0835a92a7 0xa8c3f087511001 0x81450a4c09854e 0x81617b82f9040e))) (q (q (w 0x1de43be887b0f05 0x2fdc1c6838b06f2 0x81e1f3879b15c2 0x26a201cc0390acd) (w 0x2e5a3f5c7eb0716 0x2c06f8ae717c6 0x75c5e9487b8586 0x75e602879f05a2)) (q (w 0x26a66028a5d12c5 0x2c2453c8abb0f41 0x26a45ea8603069e 0x20f20ebc1d7180a) (w 0x996198831d04ca 0x120c3e18ad10f7d 0xc221aec35d072e 0xc4c1ae836b110a)))))) (q (q (q (q (q (w 0x7cc177435d8586 0x18a24d4c0e50907 0x101a53cc36b051a 0x29a60728a6d14d2) (w 0x2882536c0e5176d 0x13bc4504abb8676 0x2b862fe88209143 0x2042573c5fd100d)) (q (w 0x2fca5cbc59f0ffa 0x14840a74bb795a2 0x1f0429788de97a7 0x2f560088be68a5f) (w 0x20fc4778abb11bd 0xbb25f1c82311aa 0x2f6c15f81e915f2 0xafe16082f30fc6))) (q (q (w 0x2f525edc3af1249 0x2ebc5e94bd58eb2 0x2ebe0c780d10f66 0x2d25f3cb6b1335) (w 0xa342ec4bf38036 0x14761cc851c97ef 0x266c00d852b17a9 0x6c5ea4c058762)) (q (w 0x303600d87fa9817 0x1824607c5b30a05 0x2d5a608c3430c0e 0x207c54886390a6a) (w 0x304e1dd883e8a6b 0x3012378c6f10a79 0x26b41754c058582 0x19a447149ad85de)))) (q (q (q (w 0x124c0bd48e38b2e 0x12e4188417b8302 0x11542bc85810be2 0x76c01b802908ae) (w 0x17642198ae9080e 0x14842a484870c52 0x76e5bb8c0c8053 0x237222ac4930a91)) (q (w 0x2dde1b88495892a 0x2f665ec8ad10fc5 0x153260acbb71041 0x16cc366454d89f2) (w 0x151c02b86f0982f 0x2274450889e8de3 0x18141ac85b31702 0x131c26f84e10c12))) (q (q (w 0x17044c2489d8222 0xe64484497792ee 0x17e44798a311213 0x252442083bb10ba) (w 0x14740a18b0a9833 0x14761618abd0732 0xeec42e8c191462 0x21041dc85f911e6)) (q (w 0x26c01f4b0b9292 0x1a143d9814f02a2 0xfe06881830ca6 0x252446b8abb1759) (w 0xfc08f409b9616 0x298a01fc0d10ca6 0x23b2342c37106ee 0x1f0c01f86fd177e))))) (q (q (q (q (w 0x185c30a83b10a2e 0x137c0c782f3117a 0x13cc45483bd11c2 0x17d44788b0b0c92) (w 0x26c28e885d0d0a 0x235c2fc88f30772 0x12e42f8855d1292 0x23c432489211276)) (q (w 0x2c2c16088d70bea 0x23c201fc9490772 0xcb419887e510aa 0xfe4a48b0b007e) (w 0x28c204dc9491759 0x53a01fc949007e 0x23820a7c18301a2 0x1bf61b8861d1696))) (q (q (w 0xc2425381b914d1 0xb0419d87410ae6 0x1345984a6385e6 0x23cc2768a3094d3) (w 0x13b64a487c30bf2 0x6dc42a81cb0fc9 0x5441af80751222 0x19dc33e8683029e)) (q (w 0xc2407581f70f66 0x2104160833b1276 0x217440283bd0776 0x1dd41dc8399075e) (w 0x224c2fc88f3117a 0x26c01f84cd1292 0x1d627680d10306 0x4d442080f5175d)))) (q (q (q (w 0xee41f38abd008e 0x13342fc894911e6 0x53e276809b007e 0x24ec3a087cb0ae5) (w 0x6de42e83bb1082 0x25241dc8111029e 0x53e276814b0136 0x53c4708909036d)) (q (w 0x252447983b90222 0x13b40a5809b0bf2 0x1f9460088ec829f 0x22a433d864d10aa) (w 0x13e42c881f70f66 0x1924490830901d6 0x2104160833b1276 0x148442e88e10776))) (q (q (w 0xee40a780750732 0x13342fc894911e6 0x28c4276809b007e 0x24c43f240759292) (w 0x26c03a832d142e 0x217203ac94907ce 0xee442083bb0a3a 0xee453188f3133e)) (q (w 0x17e44a48a310f86 0x53e04d807506e2 0x5ec0a6807b0cc1 0x1bf428b848b0952) (w 0xfb445e87750c3a 0x2af409a80d107d6 0x201447686030fca 0xf0c1e083710712)))))))) (q (q (q (q (q (q (q (w 0x1bd433b890b0d06 0x210407a87b30cf2 0x26c1bb885d008e 0x23cc1dc8385104a) (w 0x53c4a483e70bf2 0x1d41f4803f099a 0x171c5a28618807f 0x201416182cf007e)) (q (w 0xe141c4885d104a 0x23cc1dc814f06ee 0x1d41b885f91292 0x11e2fc88ee807f) (w 0x137c46e40758bea 0xcdc368407b89c6 0x784589409b8fc2 0x15fc379414d8582))) (q (q (w 0xf6c1ec86210096 0x53e3128a851142 0xc220bdc25b03ad 0x2fb421b41b787ae) (w 0x18bc59441d78ffa 0xa3e147821a86bf 0x1d042b981bb1095 0xf5c1cb836b05a2)) (q (w 0xef619d82c1159e 0x235445389c311c9 0xd3c4f2896d0d3a 0x23921edc7730222) (w 0x1f8c4538a2b17da 0x14a443d43e9907e 0x1ff41f443eb8282 0xf6c088814f11aa)))) (q (q (q (w 0x22820a7c03f107e 0x21fa1f4c11103ae 0x22640da811b03fa 0xa9c01f805b0b3e) (w 0xfb43fe88a687db 0x1ab4357864d0cfa 0x133407a8a271436 0x53c42d83e911aa)) (q (w 0xf6c3f188eb054e 0x223c45c8771007e 0x1c1c03643db907e 0x286c46a85950222) (w 0xfcc35b8919069e 0x20fc01f87e3153e 0x1d41ed88df031e 0xfc4e044e38bf2))) (q (q (w 0x286c36688d489db 0x13b428ec8e50b4e 0xfcc45386b71232 0x138c4758a9f10de) (w 0x20fc1ed88df031e 0xf6e2fc8075007e 0x1b4511820915f1 0x165415f406d83d2)) (q (w 0xcec08887e300da 0x1b62fc83db00ea 0xafe22285dd0ae1 0x168426688e5085a) (w 0x1aec36b87050e4e 0x16c45886f711d6 0x133427c8591114e 0x14fc5f186491242))))) (q (q (q (q (w 0xbcc2ff82d5007e 0x2412271c29d0676 0x7242dd8b0103f6 0x14e429d8a2308f2) (w 0x2ac425880c70196 0x137c0c7829d007e 0x91400045298b2e 0xd842ef824b048e)) (q (w 0x3cc077830d03ee 0xf4c46a852901d6 0x22e43b888e50b2e 0x1acc19d82c1111e) (w 0x1af433686b70dca 0x16c4538055009e 0x1aec3468679045a 0x1afc39684df0916))) (q (q (w 0xfc14e818f07de 0x1b2448080788003 0x12cc258842f0a72 0x26ea217c4df022a) (w 0x4641b08247048a 0x137c44788b9085e 0x2be451181c90ade 0x402988d516de)) (q (w 0x229c4758a9f0916 0x13c116805b00aa 0x1a5433c868d0e5a 0x1aec35f86b30dca) (w 0x137c1f786b70d72 0xa7427188df031e 0x2f5c42d880300da 0xf6c160833b077a)))) (q (q (q (w 0x44403a85f90f82 0x1441024001807e 0x132c40c405380ae 0x1b942fe8811103a) (w 0x17f440d40578d6e 0x18242d9835880db 0xd62102c4f90c0a 0xd621edca2113ca)) (q (w 0x10be51084ef0b52 0x4265c5f910cd 0x138e1618c0a8003 0x2fb43d788a116cd) (w 0x1e7c08887fd03ae 0x102c00d8b4083af 0x267449881d68a53 0x1eec5c382be83af))) (q (q (w 0x1c1435d894507e2 0x16c37b88b10dae 0x16443d789310f3e 0x24843db84c709f2) (w 0xa8c19d8abb0c92 0x1efc3de852903ae 0x401f899d0bea 0x118c0df8b4c83af)) (q (w 0x63c1518767144e 0x2400881590df2 0x2f545b980130eca 0x185c5a788b316f6) (w 0x266c29583b10036 0x22406641599262 0x118e44686bc857f 0x566000815917cd)))))) (q (q (q (q (q (w 0x2872294cb6b0c39 0x75c0ac453992be 0x5662fa8001180a 0x3343a68a1b0f6d) (w 0x186428b89fb0f5e 0x1ee426f8795007e 0x1ebc3a687ba8b2b 0x24c43cf876709da)) (q (w 0x1e9c1518a270f6e 0x1cb42ca83990816 0xfcc35b86bf1232 0x43d287bd0c72) (w 0x1ee43ca89b70f7e 0x169c0664595807e 0x24c43cf87670f5e 0x1efc2ca89210f7a))) (q (q (w 0x75c0ac87b9136e 0x241c236848082b3 0x5e431281d78aa2 0xf6c1028819144e) (w 0x201c3a583e70222 0x17d441043db9012 0x2ef440f82a307b6 0x2fac2988615133e)) (q (w 0xf6e0ac80010f46 0xf742e581970c15 0x2e5c29886250c42 0x1af433688550f8e) (w 0x14c430a85b90e96 0x267c5de881f0546 0x16842ab8b58832f 0x10d431085d9128a)))) (q (q (q (w 0x18941ee8a4d0a9a 0x65c1f78179105e 0xa8c298874b007e 0x13a44cf8bbd103e) (w 0x5643d1800107b6 0xf6e24e8932832f 0x1d1a236c159103d 0x25fa2a6c4f3182e)) (q (w 0x20642a68811091a 0x16e440482a3144e 0x186430a89a3177a 0x201c0c783e70222) (w 0x14ac3fd45958c72 0x19b42ca85a98a66 0x11b431c83f30d7a 0x401f85f51042))) (q (q (w 0x65c40d818f0f46 0x1d9c408459582b2 0x177642a81bf0f8e 0x165c23c853b10a1) (w 0x188c17f83c48bbf 0x916122827e85ff 0x72c111884d1376 0x178424980790456)) (q (w 0x155c17f85cb122e 0x142430385df103a 0x1d2440988150b5a 0x1a5435b86e5101a) (w 0xfcc35e866d0d72 0xa8c2dc818f0c72 0x1f1c3b3804f1022 0x20242ee88191822))))) (q (q (q (q (w 0x186430a89a3177a 0x19e43d180010222 0x13a435f872d0916 0x63c31c83f30d76) (w 0x137c2ca846d007e 0x16a40ac81971036 0x60ac87a30002 0x1e6312895103ad)) (q (w 0x18840acc29307c1 0x1e6312807902e2 0x2a5a000c5fd0001 0x1d620cbc18f0c72) (w 0x2c001800d121e 0x1efc1608b948397 0x1e7a0ebc8210fc2 0x75c5688bb7180a))) (q (q (w 0xc4c08885f917b2 0x9941988329065a 0x14c08f40018002 0xfbc4e88a8280a7) (w 0xf162fa88e88457 0x127428a83670c31 0x1e430a43678a4e 0x165607a895688db)) (q (w 0xd9c5f9839915c1 0xd9c229846c86cf 0x17d403a862507ce 0x234c266859486cf) (w 0x17d4236c03f107a 0x13121b3c00106ce 0xb041da444f889e 0x59e108816716f2)))) (q (q (q (w 0x59c48682c102e5 0xb8e171836682cf 0x13a21dacb7100e9 0x11245fc45a99812) (w 0x2ee42b4854b084a 0x229425085a3092e 0x1f842ab8a830be2 0x3ac16083af02ce)) (q (w 0x19e42fe87b31042 0x2d42d483ef0d76 0x18643128a4d076a 0x1d4171876f07ce) (w 0x52c0c18367078a 0x1d4229803f0002 0x152c29680b482cf 0x293421984971366))) (q (q (w 0x133431288a511a6 0xb8c0b384c709c2 0x17d41b380750ede 0x1bb4363841c80eb) (w 0x148c00c850d0a7a 0x47c4fd854502c6 0x2f4c0a884a90f66 0x1a0c48586790e5a)) (q (w 0xfcc35c86bb0d7e 0x11b425588e90c72 0x1ec0688183007e 0x403a88dd0a42) (w 0xebc47189348033 0x172c0b987e1056e 0x293431080cd0162 0x3ac02688a5090e))))))) (q (q (q (q (q (q (w 0x1cc1608c090c4a 0x1ecc08f89fb0a92 0x19b439681511042 0x1afc34185fd0cf2) (w 0xfcc35c86bb0d7a 0x11c00c88e90c72 0xfc3b788dd0a42 0x6bc03d80d10306)) (q (w 0x40a5811100ea 0x2b7200cc5f507ce 0xc4c19488210582 0xcc419687e104ca) (w 0x27e411f40758032 0x58e3f082110846 0x8440b1889512e5 0x1f84189811100ea))) (q (q (w 0xca441082c1065a 0x1d600c82650662 0x2e6c22d81050a09 0x12a411c80a9082e) (w 0x229448580690b56 0x30241fa8bc70d72 0x17e431c8bd90ea2 0xf5c526809d11d2)) (q (w 0x3341088a0d02e6 0x44403a88dd0a42 0x3440c1803f07ce 0xb04564876f0002) (w 0x99418983291042 0x64198832d0fc2 0x234c2118ada80eb 0x1384266807b114a)))) (q (q (q (w 0x20841608ac900ea 0xca419882650fc2 0x6600c8313065a 0x18a42c3858108ad) (w 0x17e408b40758622 0x17e43f140a9923e 0xa9c11588a6820b 0x17e408b88eb0176)) (q (w 0x60c01f80a9020a 0x2a626580190002 0x2a1205dc2a70455 0x165208bc8a115a6) (w 0x2e345f64163807e 0x59e00c80cd0112 0x1f9a0b9c5fd1031 0x207c2d786270546))) (q (q (w 0xfc02b85fd07de 0xfba115cae70306 0x15c11cc5fd1522 0x22841158ae7007e) (w 0x2a40008183086e 0xf9c00c8167040a 0x7dc56240578222 0x3d43d98aef0cea)) (q (w 0x5cc5f68ae7007e 0x81402b842f086a 0x41f3811102ce 0x39c51140578032) (w 0x86c00780070372 0xb0449d830d07ba 0x3044a340a98676 0x2a4448810b1446))))) (q (q (q (q (w 0x44431283df1262 0x248455d80010296 0x42e02b80190582 0x2ee0c1803f0175) (w 0x6449085a10215 0x215400c410b80ae 0x17e4453405780ae 0x5ce05d891482cf)) (q (w 0x217c0b985fd1021 0x42c00c80010ffa 0x253c066405780ae 0x15e00c8057098e) (w 0x59c46f886f11d5 0x42e01f85f9020a 0x227c3ee80bb11b5 0x18e451d8bbe82cf))) (q (q (w 0x20e40b188ce82e7 0x27441f9422b955e 0x20fc46a8a9f0832 0x58c468423f8306) (w 0x2240b342e39076 0x15c00c80010e9a 0x22400c4311819a 0x26042344367819a)) (q (w 0x1aec2ab85a107de 0xfc3ef867f0cf2 0xfc0b980d10306 0x42c10985210306) (w 0xc441b3874d0217 0x33402b80190002 0x84e4fd881082e7 0xfcc35f85fd0e5a)))) (q (q (q (w 0x1b429089150c72 0x12ac0b9889d0a9a 0x60c01f83e70222 0xc4602b80190002) (w 0x246433c804f05b9 0x87c1f986b70d76 0x220446887db0c72 0x60c01f8163115e)) (q (w 0xb6c062404f8a42 0x15a44198aa505ca 0x4d420b855712ee 0x1a0c4858bd30952) (w 0xfcc5f886b901d6 0x20ec3e48639054e 0x42c2d38607009e 0x8ac11f85210112))) (q (q (w 0x3440c1803f0bf2 0x2abc06680190002 0x201a027c0570622 0x17f433c88190832) (w 0x245431c83f30d76 0xfc188804f00da 0x15c00080d10306 0x1cb4109881e809f)) (q (w 0xfc11c86bf0bfa 0x31629084df0306 0x1d340b3410b837e 0x33442981730216) (w 0x13c02b80190002 0x192449e89208217 0x13c00c8111019a 0x15c209ac0570216)))))) (q (q (q (q (q (w 0x1adc25685cb0dfe 0x165c1f78bf10c42 0x1f1c29a8a910c72 0x1b440c881d103e) (w 0x6401f8aaf1822 0x4d4088810b009e 0x59e000818300ae 0x2c44c285c3056d)) (q (w 0x1cc20b804d090e 0x544254811f0a92 0x1a0c48586790e5a 0x1ae435d86bf149a) (w 0x18e41f785a70c4a 0x1d2c40f8a9102ce 0x1b429080c50bfa 0x17e409a88671822))) (q (q (w 0x6bc027810b155e 0xfc1f3811100ae 0x406881830296 0x168449040018032) (w 0x41328bb7019a 0x7fc4dd40018032 0x305200cc1b50466 0x1762027c3310652)) (q (w 0x2f3c57b40578ade 0x2ec454406d8c32 0x23cc4ce87fd0f86 0x28841a787e50bf2) (w 0x28c400088ed11e2 0x24c447840c58002 0x192209ac0010217 0x58c454884109f2)))) (q (q (q (w 0x23cc4ce87c30176 0x23c409a87e50bf2 0x31446b84cd11da 0x2ee0008a310002) (w 0x42fe89311049 0xd3c1d88af4818b 0x406288f0826b 0x296c2f585da818b)) (q (w 0x235c2d3843309e6 0x13b40a8ca1b11ce 0x1adc48c88f11082 0x63c01f863907e6) (w 0x3143f287671152 0x405d88e111da 0x5ce19d83d282cf 0x15cc32d81b917b9))) (q (q (w 0xb041d884a70e82 0x173c13f42138676 0x197c31e813d049e 0x7dc4cc86c50d02) (w 0x23d44e981690166 0x14845e989410f66 0x235c10987c301a2 0xcec116805502e6)) (q (w 0x17e447981670582 0x1ddc45e87750222 0x1a0c35b88f11126 0x1a3433c86b91216) (w 0x1afc396848b0d76 0x63c31c803f07e6 0x1d9c45482a709be 0x238447680c50fca))))) (q (q (q (q (w 0x451880010176 0x42c3f240b38bea 0x2cc1968331142e 0x27ca000c3e70002) (w 0xf2059c0f50f62 0x2f143e0403d8536 0x129205dc9e90c06 0x246428e80c5854e)) (q (w 0x21bc17d88a70d6e 0x2a7c05d87e3054e 0xfc0a788df031e 0x2ee41f88eb0002) (w 0x42e0f0834f1599 0x2a7c43784a50ec5 0xfc1f488df031e 0x23ac3f182a7107e))) (q (q (w 0x16c1f6811c827b 0x237c54f82fa829f 0x1adc0a788a70ffa 0x1abc48c864d0cfa) (w 0x133407a8a1b0d5a 0x1f8c153813d11aa 0x1fac04e83770216 0xdc401f883f0176)) (q (w 0x1dc444788b90002 0x2ee2fc88ef11d6 0xd405b83bd01cd 0x1d042b9809d1342) (w 0x23bc05d88970676 0x41b881110bf2 0x16443a940bb8996 0x2ea417785e90c76)))) (q (q (q (w 0x1cb44fd851703d2 0xfdc35e86bf0cda 0xa8c0c7848d0c72 0x267c4b188dd11d2) (w 0x41b8803f0296 0xb0c05d88a509c2 0x2494400410b9042 0x41b887bf0712)) (q (w 0x1efa085c0bb0216 0xdd41bb88010766 0x2ec000810b013a 0x4f61d980ba8217) (w 0xe0c40083850f7e 0x14a2085c0010216 0xdd404e875d1372 0x53e05d800106e2))) (q (q (w 0x2ec0a783b31001 0xaac06a803c829f 0x1adc4f9811d07ee 0x1abc48c853b0cfa) (w 0x234c07a8a1b0cca 0x20f40c78639029e 0x26c46e807b11d2 0x41b8803f133e)) (q (w 0x42c21d88b50442 0x8ea01ec0bb1042 0x188406685790b0a 0x185c2e380b5134a) (w 0x18944d382b300d2 0x7841b882c30ede 0xddc04e83891002 0x234a034c0010f7e))))))))) (q (q (q (q (q (q (q (q (w 0x1d4441e80690b2a 0x2ddc1c484df1002 0xfc410803d0f7e 0xf608580bb0002) (w 0xb22034c0f510b1 0x234c034883d07ae 0x1ec05a818f0eba 0xfc4cf88bf11ba)) (q (w 0xe143df80d706e2 0xdcc04e83831002 0xf605d803d0002 0xdc401e893103b5) (w 0x1f9a03dc0bb0002 0x24c43d18389124a 0xf403d800106e2 0x208201ec5fd0176))) (q (q (w 0x200203dc0bb17ce 0x403d8383027a 0x4441ad80fa80f7 0x1dbc0e080288137) (w 0xf5447486390586 0x1d405f402987ae 0x26c1eb80290382 0x152420b804d090e)) (q (w 0x19e439684a9023e 0x1ae435d86bf1216 0x2fc41fb88a501d6 0x1484153886f0c72) (w 0xb0c5bb88e909be 0xe2404e88211002 0x60c1bb80d1070a 0x4443f0807b0f7e)))) (q (q (q (w 0x41b8803f07ce 0x138a014c03d0176 0x41b886190a56 0x14ac00d87fb0176) (w 0x41b880bb0c32 0x334334876480eb 0x544378709181a 0x2741ba847516e6)) (q (w 0x6c01e803f00ea 0x14ac4cf814b0c2e 0x2ec00083710c32 0x45c06640158bfa) (w 0x28d403880b080eb 0x9a413382630932 0x72c0e289a704aa 0x14dc28889a506de))) (q (q (w 0x6c2558075035e 0xf6416186170c32 0x2cf405d407187ae 0x15745d340758002) (w 0x14dc281850f0c0a 0xf9c088807100ea 0x185c30c801b007a 0x2ec0148625002a)) (q (w 0x332038c00106e2 0x149c5ea40758e9a 0x1ee16186190036 0x1eda04dc22b0f71) (w 0x2ce00a87a50166 0x2fe3e481630fb5 0x19e42548a69023d 0x121c35c86bb1216))))) (q (q (q (q (w 0x2fc153891707ee 0x26c05982e30c72 0x28d42d38583018e 0x71412a82670bb2) (w 0x18845d3836f0b96 0x14dc557850f0a22 0x1c403a807b0f2a 0xb0c31283d907ae)) (q (w 0x145c00d803d007e 0xa430b85b90c32 0x5405d800106e2 0x15bc4fe860680e3) (w 0x207c2ec835910de 0x189431083d907ae 0x1c43e38b431036 0xf401f83e70222))) (q (q (w 0xa605d80010052 0x41b889250af5 0xa200ac0150176 0x562fa80150bfa) (w 0x56a014c3d914f1 0x266a01ec15f0142 0x14cc5d540718a56 0xf5c0bd835c80eb)) (q (w 0x2f6405c81d680f7 0x1ec04e837906ea 0xddc56b407b8626 0xcc4132804f00f6) (w 0x5418e832d0652 0xdba00ac0010222 0x5140a082d107ca 0x22dc0a083eb0ae6)))) (q (q (q (w 0x77453686d301be 0xf9c479838b100a 0xb0c3bb800106e2 0x542027c01511e2) (w 0x21bc4548841018a 0x18e41fb86b71232 0x1f9447682a7007e 0x1ee00a88e1031e)) (q (w 0x22a403d81730425 0x1f9447088ed10de 0x23c40278135133a 0x543bb803f0222) (w 0x39406f86d2809f 0x13e2fa804e80f7 0xe24402837100d9 0x13c3e1838d11e6))) (q (q (w 0x239a036c0150002 0x3d406288d70ba6 0x3ea04dc03f002a 0x121c04d88410676) (w 0x47c2a48417009a 0x242c33c872d0952 0x2fc435c86bb0d7e 0x21bc15388a907ee)) (q (w 0x180c47687e50c72 0x20140688183007e 0x148426f80010712 0x13c3e1806d11c2) (w 0x545d6403f802a 0x1a14479403f807e 0x401f885d06f2 0xfe00a8a31002a)))))) (q (q (q (q (q (w 0x1ec40283890f85 0x1d042b98b0903c2 0x285c13287e511e2 0x5401f832d0662) (w 0x61f3800106e2 0x263c40b40159192 0x18bc463403f8002 0x4463404f9196)) (q (w 0xfe498803e80db 0x26e00080150fb2 0xb4a059c0011195 0x441a40b9837a) (w 0x2fe60187d88177 0x18942a889070901 0x2ae4513817916e2 0x1e404e88c71182))) (q (q (w 0x230c30a89a3040a 0x52c1f3811116ca 0x6c5af40798002 0xeec04e839f1346) (w 0x18542dc8738818b 0x295c31085170b96 0x230460b889b091a 0x18e455c894d01ea)) (q (w 0x16bc30284c7118e 0x3140c7800107ce 0x5405f87d900f2 0x205a03cc0010136) (w 0x1e405d40c58706 0x26c00a80bf018a 0x1e600087f70002 0x1e603c88550029)))) (q (q (q (w 0x1e405dc0010fb1 0x2fe42a87d880f3 0x2bea062c0010f69 0x3ee2de8b5b1252) (w 0x198a01fc03f0029 0x1b0c10182490b9e 0xf0437686eb0c82 0x1bc402880ed0a7a)) (q (w 0xa8c08f81190076 0x146c31c84e70a8e 0x60c27389fb0a46 0x1afc39686bd0c72) (w 0x2d6c35d86790832 0x2524034403b8712 0x2742bd8a2680a3 0x31603c80c48217))) (q (q (w 0x230c5428b810cd5 0x24c440b80cf0076 0x1d8443e87f7106a 0x44460b889b1156) (w 0x2fa4607403b8002 0x45e1a7891f0c12 0x135c55682051135 0x45c40b80cf00a2)) (q (w 0x20d455c88c10216 0x60c00083e70222 0x5403680c50076 0x188201dc079007e) (w 0xfe31c848d0ebe 0xee000803b0fb1 0xea03cc52501f5 0xee0008015017e))))) (q (q (q (q (w 0x205a03cc38900f1 0x14944fd40bf8bf6 0x14442a8834818b 0x131c0c184ef1182) (w 0x205c08887b501b6 0x14c46240fb8002 0x1c5c48c86791136 0x230435b86bb0a9a)) (q (w 0x20d41dd8051032e 0x60c43e88ab07ce 0x1ed406d8377098e 0x3ec46188170222) (w 0x265c1ce809d057e 0x2154036800116c6 0x2ec01d80150136 0x1462f988ca8077))) (q (q (w 0xc22029c3bb165d 0xaa036c2c1066a 0x2bf2015c1a70332 0x301a04dc2c1066e) (w 0x77c20940bb853a 0xeec4e040fb83e6 0x45e52f892e8217 0x1e7208cc4f70969)) (q (w 0x106209ac8cd0002 0xa3c44a413d81a2 0x3320a2c33b0582 0xcdc4b9414f928a) (w 0xe241fc41518582 0x28ac460415f8312 0xdac5fb862282c7 0xfe388803e82cf)))) (q (q (q (w 0x18420b4c56f0199 0x9020b9c5bd0722 0x1720bdc42704d6 0xd440a7419783de) (w 0x1ea20d7c8770333 0x28043e641bd872e 0x16645f241c1956a 0x3d4353813c838b)) (q (w 0x75e5688aa88397 0x10620edc2c10cb1 0x73c1174203819e 0x84e1548232840b) (w 0x87e2e881ff0aed 0x8ae300871d0bd1 0xc5a116c2a30c6a 0x2dc52842399236))) (q (q (w 0x2dc08641218242 0x14943168172821b 0x127c07f84c082e7 0x8ee2ab89e281ff) (w 0x8f211fc28104b1 0xea124c06b0b56 0x8c4218424f95a2 0x98e1a98aa28463)) (q (w 0xb2c1048a7f1321 0xe141fc42678682 0x33447342698312 0x3f4418830a819b) (w 0x9ae19c82c1001e 0x1a8213fc0dd14a9 0x16b4303428f801e 0x234053810e8537))))))) (q (q (q (q (q (q (w 0xba42f68b98811b 0xb0c53740a785e2 0xaa62de82f4821f 0x2b0a155c0e305dd) (w 0x22141b542bf80c2 0xb8e1538b568593 0x312134c2a704d1 0x2e2c4fd40c58312)) (q (w 0x222454d42f58c72 0x22c2fa875a8613 0x29ca045c0930122 0x5a4369409180b6) (w 0xe006800b0006 0x1b7a005c239151d 0x22c3b7804b0092 0x1264a280cc801b))) (q (q (w 0x10da025c56f0b69 0x15bc21c408b8ade 0x8e62ab80cc8127 0x332188c57d0199) (w 0x1634066431d8b12 0xd762c580cc8653 0x86a1b3c58f0199 0x15bc10e421b8ade)) (q (w 0xdae2d180cc843b 0x3321d9c5a70199 0x168406643b58b4a 0xf162bf80cc8783) (w 0x332108c2110199 0x175c06643d38ab6 0xf662c080cc87ab 0x3321efc4330199)))) (q (q (q (w 0x82c0664215842a 0x83e10780cc8417 0x33210bc2170199 0x25bc06643e5929e) (w 0xfae4e280cc87d3 0x3320d8c1b10199 0x291c06643ed939e 0xfde3a680cc87eb)) (q (w 0x332051c0a30199 0x22b4066441d9056 0xdee1bd80cc8847 0x33219ec33d0199) (w 0x1834066442f9512 0x10ce34e80cc8863 0x33221bca1d0199 0x176c0664439930a))) (q (q (w 0x115e53a80cc88a7 0xb7a234c56f0e9d 0x203c06642df8ade 0x11d657780cc88db) (w 0x332044c0890199 0x15bc58142198432 0x126652280cc8917 0x332256cb8f0199)) (q (w 0x25e406644b59726 0x132e5c480cc8983 0x332271cb1d0199 0x19a406644ed953a) (w 0x14465dd80cc8a1b 0x7aa28dca870199 0xae406641eb8ade 0x7960f280cc8573))))) (q (q (q (q (w 0x33228ecaf10199 0x25dc06645238d1e 0xbfe17f80cc8a53 0x2a2299c5390199) (w 0x15bc22740a98ade 0x92612480cc889f 0x5120b3c56f02cd 0x8ec06641458ade)) (q (w 0x14d642480cc8477 0x2fda0edc56f03b5 0x15bc13545398ade 0xa3e2b7828e84d7) (w 0x33229ec56f0d95 0x22244d8400d801a 0xe001800c819b 0x79a006c3bb0949))) (q (q (w 0x15a42b288b30b3a 0x17cc2fb871b0dde 0x16442078461082a 0x437341e78006) (w 0x16c118811a882b 0x46e34986530302 0x60611c83c10ad1 0x262204bc003012d)) (q (w 0xc4ca42318006 0x151e00189a68a8b 0x25a22a4c0031499 0xc209454d8006) (w 0x118600184608827 0xaba207c003081d 0xc20342af8006 0xcf6001833c880f)))) (q (q (q (w 0xf321d4c0030751 0xc0ca43cd8006 0x155e001895a832b 0x5b22adc0031399) (w 0xc24c416d8006 0x64e00181928933 0xaa07dc00301f5 0xb0c58740038006)) (q (w 0x3c1a580e88057 0x2ac04b40e9800e 0x476323811c8adf 0x8044e0895d1601) (w 0x15de1a984328ae3 0xd5c28d8753085d 0xf0420d84ff068a 0x15e611c83e50092))) (q (q (w 0x230a2bdc4ff0a45 0x844124457d8bfa 0xa84102457f8682 0x5dc0b78404840b) (w 0x17d446141098212 0x206c0718bc882df 0xe2450944058afa 0xce41608bf48b03)) (q (w 0x120e07184828b07 0x2cda2c2c2390be1 0x7b4155458786ee 0x1c7c2028b228557) (w 0xe941a4892b12be 0x101646f857d1036 0x237c4cd807511bd 0xbc203ac57d1036)))))) (q (q (q (q (q (w 0x237c1d285899766 0x206c0b788dd0696 0x113c024458b8afa 0x2dc05e834b0c0e) (w 0x162c03a803501ce 0x206c1a585030c0e 0x1d60b788dd0afa 0x1242348a95089d)) (q (w 0x2c3c3a085ef058e 0x140c30383a500ea 0x237c2be881b0696 0xd2c14d816f11ba) (w 0x15f440d816f11ba 0x5bc46e834b0c12 0x1d6202857d1036 0x15e2127c221049d))) (q (q (w 0x237447088df02d2 0x4461416f82de 0x1d4436816f0f26 0xcb44588aa080eb) (w 0x230c2fc807482df 0x6ec1308a7680eb 0xf2408784010c46 0x76a015c34b0056)) (q (w 0xd7a087c35101fa 0x5ec11d41bb8636 0x7ac2d780611432 0x10c420d84e282f7) (w 0x10c420d84ec83b7 0x9860fb832883d7 0x18fc28a82c3028d 0x51e24e89a50c4a)))) (q (q (q (w 0x12f2202c5b113a9 0xcd4176443187be 0x1944c844ed8582 0x15f607e89a08a2b) (w 0x8c40ad458b8682 0xe84491403d807a 0xd2432242318562 0x163e2dc841c8b1b)) (q (w 0x8e41e087570a35 0x168655c88c68b2b 0x1d22d1c1691179 0x17f445544f989f2) (w 0x169e2fa88aa8b4b 0xdea2d4c3df0651 0x13bc03a45ab8b82 0x13f627e807489df))) (q (q (w 0x1d2298c53100e9 0x125c03a452d8a5a 0x13ee27d8074892f 0x1d2278c4f100e9) (w 0x67403a45278a4e 0x6a60d48074833b 0x1d20d3c1a700e9 0x152c03a45558aaa)) (q (w 0x153e2a780748a97 0x1d22a8c55100e9 0x14fc28140758aa6 0x14de29f85368a07) (w 0x14120d6c53f0359 0x14fc28345058a7e 0x140629f85008a0f 0x87a001c08f0005))))) (q (q (q (q (w 0xc64101421f8b2e 0x14fe19586ce8407 0x9a2171c32d05c5 0x16640484269864e) (w 0x154e18d85708123 0x2f1a2b8c639124d 0xecc50445b58c72 0x42bc878c8767)) (q (w 0x22ac024834b10ca 0x22d22d2c5a51026 0x168e2d185a50b4e 0x18222d2c4fd0c11) (w 0x15a2d3c34b09de 0x2b42a545c78526 0x17e445540ad8a9e 0x2f2a2a5c5a31172))) (q (q (w 0x43f645a383d2 0x12144cd45cf8efa 0x1e6a2e9c79b0ba3 0x17e42e945d78bf2) (w 0x37c07280010e2a 0x121430c45d381c2 0x144e28985f0890b 0x12142ecc5f910e9)) (q (w 0x37c07286fb075a 0x39607085cf0ba6 0x12d2242c3a51145 0x3c0fa44b581fa) (w 0x6e410d41f5800a 0x174e2a58a148373 0x25522edc54b0ca1 0x152c16e45dd8a96)))) (q (q (q (w 0x177e2a589ba85bb 0x5fa2f5c54b0cb9 0x152c482417f8a96 0x662a580188c17) (w 0x2a4a08dc54b0235 0xfb4288454b81fa 0x1d4c16943ed8af6 0x15ee2fe880a85a7)) (q (w 0x13e44f5460d90d2 0x18a631c8a488c4f 0x232231dc4fd0c95 0xb042f845a58b4a) (w 0x17c42508bd48c7b 0x14d41a881da8c8f 0x19663e8843c8ca3 0x15c4476407780ee))) (q (q (w 0xd9449d80bb0772 0xbb417486d3024a 0x233445483e71796 0x1f0c1be85830c76) (w 0x1cf4402847b164a 0x43c36940bb8582 0x43e2c181df03d2 0x192c08780bb1739)) (q (w 0x1da05dc1eb119a 0x43e0e7832b0542 0xf2195c5270365 0x5045d0403d8286) (w 0x5860ee815b02c2 0x5b62a689bd02d9 0x94439480a5012d 0x5b4139826d08e2)))))))) (q (q (q (q (q (q (q (w 0x2cac040813f0366 0x58404186e703da 0xe6c161827b007a 0x13bc21a403d83ba) (w 0x1f4c034408389f2 0x1e3c0c280db09a6 0x1a436688c080d3 0x1a62d68757106a)) (q (w 0x2dfc1c1838516a1 0xa2c04b40a590d2 0x13bc0b1889a81b7 0x26ac3ea413f89f2) (w 0x8e40f483b50c9e 0x232c1d28bc282c3 0x186400d832a82c7 0x9464d687f682db))) (q (q (w 0xf9c1b885ff0716 0x213c1c388170586 0x2b1c465436586f2 0x54c4cd881686fb) (w 0x2041be814916fa 0x232c0ba837107ce 0x2df440b408186ca 0x204373897d03ba)) (q (w 0x2061b288cb07ce 0x2c641778b5d06b5 0xe0c427881706d2 0xf9c04087f706ea) (w 0xd9446583710bfe 0xdd412888168103 0x30c0a0884f16fa 0xdc42ff83e70102)))) (q (q (q (w 0x1c8c07a88c08103 0xde45b188ca8187 0xf5c4664153909e 0xf9c4d6417582a6) (w 0x55a128c3710bfe 0x23342a3807d033e 0xdc4161827b04a2 0x13a40ba815303ba)) (q (w 0x174412a407d8bfe 0xb0c1b7828b02a7 0xe2c4658383102e 0x1f43fb8375109e) (w 0x23c0a9415786e2 0xe0c40b88cb06de 0xdc403e87f70716 0x232c4bd81b280fb))) (q (q (w 0x55401e87f70716 0xf60a183710102 0xe2c465807f0365 0x64c070814306e2) (w 0x23c161807d007a 0x77453686e6807b 0x1f40a0803d0fee 0xdb201ec2c306e2)) (q (w 0x13a03ec14302ae 0x131c458407f97b6 0x248419d86490b22 0x13bc318889a8103) (w 0x2304463841707ee 0x3451383e50302 0x1aec04088350776 0x232c0f7837907f2))))) (q (q (q (q (w 0x62c03f832d17b6 0x93c3ec82a500aa 0x18920a0c8cd1192 0x50442781438a8e) (w 0x25a0a0c8cd0132 0x23020a9c19d0352 0x8e407a8bcd09e6 0x181426380571562)) (q (w 0x1ed40c180c70636 0xd443c782ef17f6 0xa9c161839505d2 0x55630187d9118e) (w 0x24640aa89c10781 0x232c1c683f30d6e 0x1ed40c18bdb00fe 0xba41a8878f17f6))) (q (q (w 0x20d418d81ef05de 0x189443483b907ae 0xac3ec86210052 0xb0c1ca88c90c06) (w 0xa45ed80508053 0xf7c5294029919a 0x1fe02b86208057 0x16cc3c782e30fb1)) (q (w 0x2324062889b108e 0x2c9c3ec4155898e 0x5542d2878f049e 0x248419d86490f6a) (w 0x213c1bc862f1516 0x1b9a0aac8c90052 0x55e1d0858d1256 0x4fc2d68acb1135)))) (q (q (q (w 0x1ed430486070702 0xe841a5804917fa 0x5d60f78029109e 0x7dc46085a908d9) (w 0x286c00b82390782 0x246416e89c105ee 0x5041dd835f0d6e 0xc840ba886906f2)) (q (w 0x213c2ff81ef10fa 0x62400641418052 0x5d631782a70b4a 0x21a41d0895f02ad) (w 0x194402e87b502ea 0xbcc0a0878f06a2 0x17fc0f78029109e 0xf7402b405d8442))) (q (q (w 0x233431281418c42 0x64e49083c102eb 0x1740cfc9310fb1 0x231c0c9883503bb) (w 0xb1420286e68327 0x2322128c5ed058e 0x64e0c982558be6 0xa960f682c70dcd)) (q (w 0x64e0c985c31195 0x5c406d42dd95be 0x286139826f0142 0x55206dc2dd00a1) (w 0x1cdc39a86c10e5a 0x60c02d8bfe82ab 0x169444d878f0152 0x184429285ad0782)))))) (q (q (q (q (q (w 0x1f6415388cb02aa 0x1924263833b1242 0x232454587b506ee 0x2154014884f01b6) (w 0x64c06d88c915be 0x7744634155918e 0x2b7c4658155106a 0x5560c980db1192)) (q (w 0x5361d0814d0aad 0xf3c4eb82af0801 0x77402e883483bb 0xd2c463814d0fb2) (w 0x232c0aa88690742 0x36c464819315be 0xbc415282ea80bb 0x174466414d849a))) (q (q (w 0x6e4188863c80bb 0x2dc49d830d0796 0x209c0f686e7017a 0xc8441a82c11242) (w 0x55c3c7814d0442 0x232418983a1049a 0x284204415581b6 0x1f640f082310562)) (q (w 0xc4c0c983a102aa 0x55624685cc8143 0x7764668ad11191 0x1ed42e6848d118d) (w 0x16944238a8b1136 0xcb418d878f106a 0x232c26381dd0fb2 0x2844348adf0c12)))) (q (q (q (w 0x23240c9805d0626 0x2b7c027405d81b6 0x1002027c05d0326 0x6740d482af0a8a) (w 0xea4465862d0143 0xd2c46388cd15be 0x17402788690742 0x13e0c980db1192)) (q (w 0x21a41d481a90ab5 0x2b7c465862f0c5a 0x2334463804f0b72 0x15ac01b80e680bb) (w 0x2ff42f682c702ae 0xd2c587824d029a 0x188a06dc1ef0742 0x61c140853907c2))) (q (q (w 0x16bc019827304e2 0xb142b3856b0dce 0x107401485ed058e 0x23340f7874101b6) (w 0xd7a019c04f0b72 0xd3c3ec814d8d56 0xeec01982e90626 0x10744638741106a)) (q (w 0x36c434837903de 0x2b7c4658029109e 0x532019c04f0b72 0x5361bc83bb0636) (w 0x55e0c1805b02dd 0x16940c487010189 0x232c2ff81570f1e 0x28ca062c33b054e))))) (q (q (q (q (w 0x3ac092878f065a 0x226c06283b91276 0x192451185ad098e 0x165c0a688351242) (w 0x1ed449887d9054e 0x21a41bc8033075a 0x232c0f7841d01b6 0x213c463805d15be)) (q (w 0xa602785b90052 0x8e421184730ad5 0xa601482548067 0x108a02ec5490c49) (w 0x2b7c46540c583de 0xa602785b90052 0x6b2027c24b0bb9 0xdd459940db8156))) (q (q (w 0x5be44488cc82af 0x4e609c813b0c15 0x1ed209dc39902d9 0x151c1f88389007a) (w 0xf641a831f0772 0x4020c9c52d0c29 0x14b40d941018582 0x18dc47b419d8a4e)) (q (w 0x1b9a0d6c11109ba 0x10141248bcb0416 0x77611c81e9069a 0x24ea118c4d11415) (w 0x77c51181250282 0x21542c1826b0dce 0x92649083c10c92 0x225421681f70ae9)))) (q (q (q (w 0xdc45ad84ef1182 0x1c1416087411446 0x1e3c196805b0dee 0x131c3ec82a10676) (w 0x2a40c18b6884ab 0x1f643c7832d0f6a 0x10b4285804e8153 0x277c1df809f0912)) (q (w 0xaa4460861104ba 0x232c27785bd0c5e 0x213c1b883b116b6 0x19f405483bd094e) (w 0x7cc11a86e70d22 0x1ba412a81c903be 0x1aec39887110d2e 0xcb402d80810dee))) (q (q (w 0x21f446682490f1e 0xf042c8833b0ec2 0x1f641508649098e 0xa43fb88c710aa) (w 0x232449085ad1136 0x2adc4af827a809f 0xf3c14840818746 0x13b41478786813f)) (q (w 0x1b404f81b90436 0x21541e088cd079e 0x1b619d80811242 0x2334276812512c1) (w 0x160c13586e703be 0xf04027886900da 0x2154490833b0c92 0xaa2027c8c90582))))))) (q (q (q (q (w 0x123431681730e1e 0x232442384fd1136 0x1b64648597110e 0x232c3da80e7033e) (w 0x257c17683a50746 0x3c00382c503be 0x12446380290fee 0x2322003c8c90696)) (q (w 0xd2c14d40819262 0x1f4c17b409f9192 0x226c0e286891232 0xa43fb82a1013e) (w 0x23241a580490402 0x2043ec8321118e 0x1b9a04fc04f106a 0x1ed2054c93f17a2))) (q (q (w 0xe941d188cb00da 0x1f6404f878f0152 0xd2c02480070102 0x232446380290fee) (w 0x42c48d8726800f 0x1732036c31b0776 0x2afc46587b50b7a 0x1234036884f0732)) (q (w 0x20626384fd0c72 0x4fc0e2891316ad 0xc6c1b880810f1e 0x1a3401f40818402) (w 0x2a43c7813f038a 0x16b444d808112be 0x182430382010b2e 0x168446387f70092)))) (q (q (q (w 0x1f6418d88cd0052 0x13c41a88c91262 0x129201fc00710d2 0x2060c786390772) (w 0xe5c46580790f69 0xb0c04081670732 0x1fdc31c806d109e 0x233401485a1118e)) (q (w 0x20d449887d90636 0x1e3c0038869009e 0x1e6464803f06a2 0x1a2448c894905f9) (w 0x22c44181c51182 0x1e409f89eb1136 0x233401485a10402 0x20d449887d90636))) (w 0x1e3c0038869009e 0x1e6464803f06a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,139648782508177),(3,106115019767892),(4,14631403653),(5,309519165776071229247465103401),(6,316943782295254899275472379936),(8,14631403667),(9,14631403683),(10,136347495440409),(12,27038940069582819443830034803662372305639823179780),(13,16980222140),(19,66497783024292733092102268),(20,12148121684),(21,8154447287659701805158),(24,918828893057810573),(25,129753379086438),(28,1062977070576533704),(29,9408379945285042110489),(30,3568466351518270720504079809798436586560815149),(31,101167217442900),(33,3763460089245669244944),(34,905319193217540233),(35,138555109081173),(36,16711614566),(37,1117020814115668071),(39,100617461629012),(40,16912425044),(41,93696215524048504420229145),(43,16040444007),(46,17114259600),(47,5030493195932348730587519055364216),(49,936859236700594309),(52,616554895207682824942991613981),(54,38689426549713732821688361),(55,16644472917),(56,139102919237789),(58,118761215754336),(59,2292152467645739126044641764605977),(60,99513856221268),(61,1144013822027341973),(62,4442313225178336940833632208560189),(63,17114185831),(65,136903761911904),(66,465518653890705178656339263620),(68,136901345747046),(69,13423403111),(70,4381530368342878068671140659871889),(72,732891635790277066021579030553),(73,14362927207),(75,11678236816),(77,824258248953725061),(78,1523770),(80,77076142290422958401003616),(81,70619943112048508984396752365512368176),(82,105558753910837),(83,8560190073493148573860),(84,6936804533562902782036),(86,120960775757920),(89,138546787131417),(90,136354073247864),(92,6863008549520194969746),(93,628948802968770582747599282241),(95,12080619604),(97,291302976186684963548105942027397396373524),(98,1062960025126150246),(102,631380855907198485803798290473),(109,6530872568505076744289),(114,7084364962158684577836),(116,1121502422503809173),(124,21269615544193951812132519698879668255),(125,116010624786578),(127,972895730300821651),(128,9408668240540769443993),(130,138549740085288),(132,58337607591929471877439634),(133,93695551342179360338010153),(134,963870386017198229),(135,279803768023161512760277540889),(139,108208269550728013725229097),(140,136903627448473),(141,39553047818809407516700156888983317892266071326724),(142,217903743633599936059129643016),(144,100066363891861),(150,65289927187904619238072468),(154,17046896705),(155,136904768495785),(156,2150123604822501335320604474130436),(157,1139513522209423444),(158,693275741661054914284801466393),(159,616559727590295141464066564121),(160,140200551833703),(161,17114292368),(162,5050849884961114803738298037739623),(163,5172574064327933675595422034526361),(164,465521675725584822268471689356),(166,37783101291024319775170601),(167,17114800312),(168,100617462030484),(169,106114550341728),(170,309519165960682799467495694365),(171,2454451367926380991922908099354649),(172,8818408463377465000094),(174,9335038892430503157900),(175,792320314347832159134009368605),(176,6789217063577542926438),(177,7121258456903442202708),(178,1072082673599156540547730186248),(180,2089063),(181,124259512262803),(182,139100838166612),(183,909396),(185,14020088508101597437981),(186,12281765972),(189,41875732746822185553595727924346167429),(191,15089873537195483340806),(192,136902352339046),(195,105564995911839),(198,106390084321065884673318929),(201,139104060285024),(202,106114550341789),(203,828761848849604761),(204,140204444131481),(205,88521357598816),(206,139103052759124),(208,7969822189595405746312),(209,3416373),(211,88520954880096),(212,106113677795424),(214,299612925157333124148669841433),(215,1121501872479477824),(216,70125667499472766603804774),(217,14631403604),(218,89464347826477860678557704),(219,9408681751889541742758),(221,792319408243763261820174262313),(222,7084401007450525270044),(223,16711868617),(224,9187343339895665401881),(226,732891635790277062173288349721),(229,240186664894139115863856619545),(232,217894373905014531829954412552),(234,55616971036922052972101768),(235,9408960979462403858485),(237,75263011797402548215947366),(238,7416406362082794848340),(241,855786745887121574),(242,139099832131686),(243,729663412842209385),(245,1144051206899048550),(248,1062973770028130437),(250,810742502202318995),(257,84628386433217749590450201),(258,732894659248524234065264844838),(259,1134990673343651864),(261,92919941062758),(262,57430765657765662059315344),(263,96218610196582),(264,100616656707686),(265,732894659248524227467725119496),(266,100616522457190),(267,100617059360870),(268,77077802695555673788579942),(270,819750800968704103),(271,13208377720163478659113),(277,2596448044913060245547714328592432),(278,2454451369135565065962815947735085),(280,41208522298415281744650304212949139485),(284,1859686),(285,129753714819174),(287,102266461053090),(290,1022571720197425513278413840422),(294,846777897163530403),(295,9408960966815872720921),(296,7416406367581427236948),(304,1044959371652284455),(305,16711688361),(306,100059920670745),(307,77075773301490041740353689),(308,792320314938272089628928712733),(315,89464606297072073175277604),(316,13208364209916567085103),(317,815240603533221972),(319,55617340025843423485517960),(324,1116961435118215229),(335,732891937394493123879929782280),(340,911162559152462532824600518697),(341,6936791021115491426437),(342,7969961814379738636420),(346,99438871538752257765539888),(347,105564995944616),(348,107763482263654),(351,8560118009301034016901),(356,7010609527555859251367),(359,855787295844180131),(360,855787295844049043),(361,5132024094355255022987186699272338),(367,17114341479),(369,96718234970215894344867865),(378,18777313062001057206856291759597944864),(381,792320314347832162432544219161),(383,631424684449483053979546345574),(384,9408812373322172407991),(387,968382783818195111),(388,111230583752983565050585129),(394,864791196094234681),(395,11437445230550093045801),(398,1071984269831225446),(404,1044959371652808806),(405,1139532215450599508),(414,7121267469050499432550),(430,1071984269830963302),(435,1071984267951915110),(437,15638012006),(445,129756131041382),(462,16980074669),(467,869298635421351964),(468,9408960980014106779808),(473,1121506821087338598),(474,15637749862),(480,16712015974),(482,131407277514854),(483,11437247068867953680409),(486,9187347846801814560928),(488,119988322805682997972582406),(489,15235047526),(490,140203772993638),(492,131407277252710),(493,8117553798961385881752),(495,118210990497894),(497,7969817698090406273160),(498,16711876710),(500,7969961829224621981798),(501,118210990227558),(502,1121496374048923750),(506,9408884436961980653670),(507,136903627710566),(514,1017924028047065221),(515,97867407704196),(517,1139514621720625180),(518,2596428233035879711148225352409113),(519,108312768168068),(520,109412279795844),(521,116009349562500),(522,729663412841750553),(524,693275741660924309344107044884),(525,136903761911961),(526,136905036693606),(527,1459212463857246212),(529,129755862302822),(532,112163609419908),(535,70126036357782601903390822),(536,972895731106521190),(537,136901547073638),(538,14362935495),(539,7933005275287042408550),(540,129757942939750),(542,99136086609449551411879961),(543,119860458913820),(546,812122821726039217393512292360),(551,1049456924771401831),(552,119311374540937),(553,1144041863869153382),(554,871548477452536442068228374545),(555,8781695138458540515430),(558,7121294495048188510236),(560,120407396073604),(561,97025705440074465100496944),(563,911162558709727160407928733737),(564,136903761911911),(566,1121506269384966246),(570,108862993907814),(571,8338788606713825362083),(572,4103511359879034376757658085426249045511487494),(574,2150175607069896720337866078683142),(575,38688024543114886778167321),(576,114912656949392),(577,846776247694598277),(578,1139516820879220900),(581,819752450236145767),(583,812120101421584147895967424520),(586,1139547057784029280),(587,114912455172192),(588,824251650810232934),(589,1139511872942612643),(593,119861130453138),(595,846777897163399315),(598,1044943977483362406),(602,5030508054537882609381064693448806),(608,7010586999660439847014),(613,77075810226508333615022182),(615,117661166739545),(616,136345952133207),(622,83571004678233),(625,9187379377496697143398),(628,2031796),(631,136903762042976),(632,119311441272928),(636,136903761928288),(637,119310501748832),(638,136903761535072),(640,1117012018962432097),(641,977398780306587745),(642,1117012018962038881),(643,1117012018022514785),(646,1139521218791448678),(648,9187442428990991958118),(649,124259512238235),(650,9408663734191557648521),(652,10200981528),(653,70126036357782601903415398),(654,108863933456486),(657,136903694819430),(659,139103053766752),(660,139103791849574),(662,139103053652064),(663,9298154421375527026716),(664,139103053258848),(665,532374972351953687436586188902),(666,1121506820281802854),(667,995415378107793505),(670,16040468583),(671,84628386370166254490329113),(674,140200686117008),(676,140200551833744),(677,824258248752439443),(678,12819243169),(679,120960775880800),(680,120960239009888),(681,34155954726160522683949092),(682,990910679237263456),(685,17114341520),(687,136903694680233),(694,74962108724255426356592760),(695,97318457319582),(696,2292152471272627305893066048929821),(697,1121499673590669460),(699,136902151053414),(700,139104932274278),(701,105565196558400),(702,9408681751889541537939),(703,7416415369282788204646),(704,2454451367926048846935792969555993),(705,100617461899397),(706,14094319718),(707,792320315233275876321805074461),(708,9335101943376652968084),(709,9408681751338846199955),(711,136900204404838),(714,9187370367547723784294),(720,105564659679281),(721,828761848581136531),(723,1121514517668733024),(725,139101979877478),(730,2292152471272627305893065981820957),(731,16711753881),(738,1067472970535247924),(739,16040583271),(743,864785696656367660),(745,163424709612943488351884935172),(746,1648378493627318318),(747,138548666343448),(748,138551350698048),(749,1783450743219552262),(751,215421515808933400127878594564),(757,163424709428498568361369796612),(774,12886376512),(783,136352395354232),(787,16711753824),(788,911158025053409143213663985712),(797,136901345615968),(798,124258908299445),(799,118761685459091),(800,14647012050793696116740),(801,1186354490606642894207196082711900135815570682898588862988885260550148),(802,6936804533563640979589),(803,124258505605267),(804,136903694672053),(805,136903694655641),(806,3481897),(807,905323042246541465),(809,3547417),(810,833265447134494760),(811,17114341559),(812,89766911507436175307907097),(819,3481929),(822,3481969),(823,139102986444981),(824,846776247694680212),(825,1139513522411446436),(828,3449113),(833,3416349),(835,3514697),(838,3449129),(841,3547433),(842,3416365),(844,2089135),(845,3547437),(847,3416379),(849,10367340416192292880404),(850,111229994015636605253779504),(856,3547447),(857,3383611),(858,3449161),(864,3547457),(867,3252549),(873,139648849559684),(874,3772827801924709484113824456089625),(876,2292174757820739162940198795452420),(877,963859390498111574),(878,869298094457921684),(880,136902688047257),(882,3383639),(883,89070240825428),(893,864780198695960640),(895,3383655),(897,1139516820744978601),(905,1116981777828708472),(906,729666712316706840),(909,1134996176338190460),(918,3514721),(919,130870057148278909912268808),(925,15237474509734327803945),(927,12080840728),(928,1121499673590669476),(929,1139514621720789020),(931,75263602129241704745992344),(937,1139538262496673955),(938,119860459208768),(939,136904768495799),(948,1144051206966386752),(949,118761685827607),(963,734172511370125458),(964,9187523478383202058284),(981,1121501872680386624),(982,9297974255401676275756),(999,756688304644497463),(1002,1044959371787010180),(1003,9334903781142609231896),(1016,136903694753975),(1018,139104126631980),(1021,119860459110452),(1046,1121498019557539892),(1051,2292179711696774761222180664901661),(1058,76473708499928707739582492),(1067,8560118005452407636017),(1072,217903743633599932210637602824),(1084,16711491737),(1089,31133049917339089525587993),(1098,64684320575458385446764693),(1117,138553096503420),(1132,864785694038827049),(1148,127558517030949),(1149,299615645498825792032363225113),(1150,12618009843414642122777),(1151,139102986404013),(1153,139104060186805),(1155,864796144299327633),(1157,3416405),(1164,3383607),(1166,255035295425023585710525194272),(1168,136904768413877),(1170,16980082861),(1172,3121473),(1173,869298094323474579),(1174,792320314938127971691268382745),(1176,16711590057),(1179,16979435581),(1180,3449209),(1183,846777897163366547),(1185,1139532212296941592),(1188,2089023),(1189,14094319779),(1193,74960153085638142573183096),(1196,16980123821),(1199,103366442524835),(1202,828762948092846230),(1203,93089686439286747905204244),(1205,140203706032311),(1208,792301272401087145672706490400),(1210,626472620031528581939849494572),(1214,1139510223138218132),(1216,1139538264241643693),(1217,732891937394506636878170759173),(1219,8560118013149324796040),(1221,16643981365),(1222,9335119974268373672000),(1223,2064437),(1224,9408663734191557648528),(1225,1116992225403764856),(1229,139102986346653),(1234,124259512541362),(1236,846776247694631045),(1239,1144013822027309205),(1242,905324691983769733),(1244,1139547061073166456),(1247,732891635790277066021579030536),(1248,11437445230550160171049),(1251,113643749955250746483474457),(1252,7932928714643804045465),(1253,812122821504678280811744927752),(1258,1044959371854119045),(1260,11437247068867953811497),(1261,71334187369106840803901597),(1262,99517815881812),(1264,855785096552456355),(1267,869295895300423853),(1269,16711876809),(1270,12544673229832528240660),(1271,136903627563161),(1272,7932955736791659724953),(1274,7969961829224420925593),(1275,2292130184724847454198364400459796),(1278,9187527986383426224180),(1279,9150431803264070909976),(1281,846776247694762132),(1282,17114341551),(1283,21269757464107774800830190233114116104),(1284,136904768495797),(1287,102266461061291),(1288,136903694672025),(1295,89466672481053505231388713),(1297,1121496924677243028),(1298,11843201542577732378649),(1300,7121271974300132548756),(1301,3800421132487614603289),(1302,2080889),(1303,2080821),(1306,842272647731773588),(1307,869298094323605652),(1308,2080893),(1310,842274297536028825),(1311,9187325324954447413396),(1312,1396256075975942166),(1313,17114292407),(1316,911162558709718157058575507504),(1317,58035376132523314199543872),(1319,93701159931524692832608297),(1321,995415928669397190),(1324,129757942677573),(1326,9187325324954447282220),(1328,124258908168355),(1330,972895730301067417),(1331,12751929368),(1333,106115154411564),(1336,801734203301724323),(1341,792320314938127972792055275561),(1342,846777897163325484),(1344,35727262183018974099690372498061459602),(1350,89464679944441726964629529),(1356,2454429082889168123451280391012381),(1357,111225344864155832655814697),(1359,138547122937921),(1363,16644022392),(1365,7969822190145161576581),(1369,12080619572),(1376,1144017671593205913),(1380,9408668240540568248489),(1381,309519165960682791220285775897),(1386,140203370545351),(1388,614075085788287572446253621368),(1391,139104060088493),(1393,112163609419925),(1394,828762948696850591),(1396,118210789040275),(1397,8560118012599568867461),(1398,819754099502686233),(1401,1116993324915392632),(1405,114852565058374337016070204),(1407,815249400431583365),(1408,732894659211671279963491057700),(1410,1024112),(1411,12885925952),(1414,1139516820744904867),(1416,90673421260580225223573545),(1418,968389381894627481),(1419,102816485318804),(1420,1139513522411446420),(1421,7084364966557604003904),(1423,824258248618221716),(1424,7933050311282644942999),(1426,1139511323186667673),(1430,12618036868861905264713),(1434,139104060137653),(1436,139102986395829),(1437,96718530190178667668627501),(1439,9150332724075624579144),(1443,9335047908976411115548),(1444,9335047908977753456668),(1449,68175358427164),(1450,140200149180583),(1453,792315780876008606474164346905),(1456,139100838666324),(1458,1139532208202743836),(1462,1139547059998621724),(1466,124259243802771),(1472,136904835653801),(1473,534847829968333896031388483717),(1474,96718788228421267818389545),(1480,119860458881048),(1486,17047715925),(1487,2080948),(1489,6678451021945131532372),(1490,9150400301163202388088),(1491,124258908332213),(1492,139102986403949),(1494,17047683157),(1496,7084364968756828586048),(1497,139103858819237),(1498,9150449851755226136633),(1500,1116992224464355448),(1502,1139514620110077996),(1504,56826302738939602538954792),(1505,846776247090618452),(1509,828761848245592211),(1514,14631403698),(1517,16980025517),(1519,626472620068435594633603653752),(1520,9334894775594569113640),(1527,1139541012483768364),(1545,9297978736455878959163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20604184f909c5 0x28c4a486bd05f5 0x168444d859f091a 0x1e3c3ec88cd0052) (w 0x131c1e0803f06a2 0x1e41f280810c72 0x21a4464804f1262 0xbea04fc8c7000e)) (q (w 0x20d44a4831b144a 0x1f6446680290b42 0x18e401f83510f1e 0x13c49883e50102) (w 0x2304463800710d2 0x232403c809f07ee 0x141c2998504800f 0xf4466403f86b6))) (q (q (w 0xbbc0ef86e705a2 0xe5c4d4803f01c2 0xbcc59d884f0586 0x1ed41f382210bfe) (w 0x180439286c102be 0x18cc197859d098e 0x2c94028403d8542 0xdc41dc82c8807f)) (q (w 0x6b417d83eb109e 0x1e3c283850502ae 0xf441a82c1007e 0x1c94360815f0f6a) (w 0x18cc2ff832f0c02 0x16743fb82a1098e 0x16e4211403d918e 0x19b411785e10392)))) (q (q (q (w 0x172c39287210d26 0xfac22b860103ee 0x1e3c283833306d6 0x131c31982390bfe) (w 0x2ba4373403f8b3a 0xfc2c189c9042a 0x1b9a027c3350582 0x69403384ad04fe)) (q (w 0x140419e858306d6 0xb0419a804f0a0a 0x1a94211404f8bfe 0xdac466851b0432) (w 0x88411c85ff0a02 0xc8c30087210cda 0xf4434804f106a 0x18cc01487f70542))) (q (q (w 0x1c463859d098e 0x16e448188ca80f3 0x226c24685e90552 0x19b403c803f09ea) (w 0x20d419186010e42 0x167401e8869009e 0x18cc01487f70542 0xfe2638007118e)) (q (w 0x5dc1f081630a0d 0x2e9c262862504a2 0x6cc307849d134a 0x11d410784530b92) (w 0x147400385ff0052 0x8e41da856908e2 0xfc3ec81e90476 0x14140ee8500809f))))) (q (q (q (q (w 0x17fc01f87d9009e 0xe94028403f800e 0xf437388691256 0x15a43ec81df03e6) (w 0x14141b5844903ba 0x13e11c85ff086a 0xe9403cc95f0151 0xd242f988cb013f)) (q (w 0xad201ec03d10d2 0x105c15f8441052a 0x8ec2b487d50b72 0x1f640f483b5069a) (w 0x141c2cd848d007a 0x10ac02783df1136 0x17fc01484c7007e 0x1c46386330472))) (q (q (w 0x684141856e807b 0xd3415f81610266 0x7a42b4802d006e 0x17a201fc239076a) (w 0x21a4336834710ae 0xc944e3822d0e42 0x54441a803f0f1e 0x13943ea8037005a)) (q (w 0x15a4319843b091a 0x8ec2dc8239076a 0x614061402d83d2 0xc9405e87b50862) (w 0x82c41a86e704f6 0x31c26e878f0422 0x8f42258474807f 0x231c31982ed007e)))) (q (q (q (w 0x9440ee83b50ad2 0xfe0f48239080a 0x1ed41b8807d0365 0x55c47d81ad109e) (w 0xc4c1a388690b42 0x9443c784dd007e 0x1fdc016889b03ba 0xed42b48471118e)) (q (w 0xb60f4823b0472 0x10c406384191181 0x1e3c309850f05de 0x3ac0d8403f906a) (w 0xbdc17c88c103ee 0xe6442783bb00a6 0x246433c803f0c32 0x1ed40af86b70d76))) (q (q (w 0x17cc46581b300e2 0xd1c41a88690b42 0x18cc3fb8313066e 0x8e41da856908e2) (w 0x1e3c0f482510476 0xb42cd889b03ba 0x1c4638029007a 0x20d402988c0809f)) (q (w 0x1adc31e83e91232 0xcc45ad80bd016e 0xec4434884f01ce 0x8e420287030ce6) (w 0xdc417681dd0f1e 0x17240f4825105d2 0xb42cd889b009e 0xed411d856908e2)))))) (q (q (q (q (q (w 0x8e401487f703d2 0xb601e8007118e 0x114c0d98a53028d 0x226c1ef836b0b56) (w 0x8c454c878f1182 0x21a43da832f035a 0x17fc1b883a50762 0x1fdc150803d0472)) (q (w 0xb43ec859d0052 0x226a027c007118e 0x8c454c88c10056 0x1162029c5ff0712) (w 0x8d203ec367143e 0x136026844b11f2 0x277401f834905d1 0x13422d8563084a))) (q (q (w 0x178424385cb00fa 0x194c349866d0bd2 0x134430087250e42 0x17fc1b5802b1182) (w 0xc8c2dc859d0c66 0x8e4287863d106a 0x1234272822a8057 0x14c434802b1136)) (q (w 0x1ed431e88350646 0x6cc2dc80710a1e 0x13c30c801b0c2e 0xa8401e86330472) (w 0x1f642ce80290fee 0x14400388c7005a 0x17cc003402b800e 0x21a404f878e805b)))) (q (q (q (w 0xf6189832f0666 0x128a01fc9a50365 0x69c1f185550a4e 0xce42658067092e) (w 0xfc46084d90f1e 0x8e400382c10c7a 0x13626385ab0056 0x18841cc819b02b1)) (q (w 0x5b4337854f0c4a 0x5c40d5404f8a4e 0x13c0138625015a 0x6cc1d283990a4e) (w 0x16ac015804d02da 0x180446684c71196 0xf4463859d0442 0x136003802d1196))) (q (q (w 0x1c84336816f0bc1 0xa43fb82a1009a 0x13600388c70b3a 0xdec465832b0c29) (w 0xac02685b90b7a 0x13646380290fee 0x14e43483a502d9 0x231c31586351196)) (q (w 0x29c2033c02b000e 0x160412b81e70416 0x6cc0c183990942 0x1c0c2f8886902da) (w 0x7a411c88c70fee 0xfc46085c909b2 0xac003802907ea 0x1e3c20282510f6a))))) (q (q (q (q (w 0xdac2b4847103ba 0x1f640f4823b0472 0xfe4668067009a 0x272409682151745) (w 0x64a026c2c10b06 0x13c0d980678b82 0x13c4466802d1196 0xce4026404f8056)) (q (w 0x13601584f1009e 0x20d401e851d0fb1 0x1c64360858707e2 0x18942e583b90bc2) (w 0x67430a85b90c42 0xe9443485a10c6a 0x4ec427816d06fe 0x1ed401580290fee))) (q (q (w 0x231c01f889b0b36 0x10d402888cd000e 0xf6003803f009a 0x232c09d86d500a5) (w 0xf43c784eb005a 0x1ed401f889b0b36 0x1c46380290fee 0x2d944cd402d8056)) (q (w 0xb4028803d8296 0xb7c015c0070056 0xf0c48e402d919a 0x19b45e184790fb2) (w 0x23ec0c486bd0f1e 0x1c43da838902be 0x6c0ce81b30a12 0x1fdc3b0887d0c32)))) (q (q (q (w 0xa42d0802b0b26 0x231c01688690c6a 0xfe0038051000e 0x6cc47d80710f69) (w 0x232c30c801b033a 0x20d419c878f0be6 0x231c2c987f7007e 0xb443480070056)) (q (w 0xfe201fc3130052 0x18d42c9818308c6 0x231c01588cd000e 0xa401685a110d2) (w 0x1f640368834809b 0x1e3c027c34d0672 0xe643da884f009a 0xac01487f70762))) (q (q (w 0x231c01688690c6a 0xfc1b88313000e 0x67201fc00700a2 0x1c2c9878f035a) (w 0x185c1b8802b0c2a 0x231c3fb85bd1196 0x1684434803f0b72 0x13c1898029005a)) (q (w 0x232c30b8399109e 0x1fdc01f85b90b7a 0x21a431a802b0052 0xfe00388c7005a) (w 0x1f6403681751069 0x18d401580290fee 0x1c463802d10d2 0xfc03c8399109e))))))) (q (q (q (q (q (q (w 0xa2c091820c809f 0x95c11b808f012a 0x1b9c1048a71141e 0xe6416081510b06) (w 0x14e0f48bcb00f2 0x22c26a84c31181 0x3ac263864f1136 0xbdc17c860103ee)) (q (w 0x1adc35d89191272 0x20d418f85870776 0x1ed4427804f00a6 0x164c03c83b10732) (w 0x18d401485a10056 0x1c463802d10d2 0x67430a404f807e 0x1ed402685b900a7))) (q (q (w 0x213c1ba81ad007a 0x164c3fb81e90ce6 0xa42d088c70056 0x13c3c78331007e) (w 0x1e6003802d10d2 0xd841b182470271 0x1a3431289830772 0x16fc35b86bb0d66)) (q (w 0x1ed4026892d0b76 0xdd40d688cd007a 0x1fdc3b0887d109e 0xa42d0802b0b26) (w 0x1e3c19888c70c6a 0x1c0168869009e 0x1ed201ec0790fb2 0x257c13d819d11f6)))) (q (q (q (w 0xf41cc8b190c32 0xa43fb804f0f1e 0x1c463802b0b26 0x14401f802d10d2) (w 0x13bc25e4029800e 0x1241f683588057 0xf652983da805b 0xb5a01fc34d0b45)) (q (w 0x157a011c0250046 0xeec2da8bad09fa 0x23427f8bac804b 0x193c14182bb0006) (w 0x217401f80251152 0x1f0c110834d17c2 0xebc40282a30762 0x2b041d2887711da))) (q (q (w 0x4645d640039082 0x1ac4c340038006 0xc2c186d30ea6 0xfc0f4834d119a) (w 0x962d78bac8007 0xafc03587530da5 0x7a41a680030482 0x23345ce8025007e)) (q (w 0x21dc1318bac8007 0x2334001879d0002 0x9602a82128007 0x1361e0823906b9) (w 0x1ec36981f31451 0x2dd2027c95f094e 0x18b45244051858e 0x1ee11c856680f3))))) (q (q (q (q (w 0x6f203ec45d1085 0x176a03ec07d0726 0x1a6404b408d87a2 0x2562a780ad0336) (w 0x25a04fc5c70c49 0x2642051c1a70336 0x38c04d40a98596 0x30e5078a70816f)) (q (w 0x18403280a90db5 0x17dc43c88d280c3 0x2de05b80a99032 0x18e4da80af00c5) (w 0x162c4f080b70db5 0x3ae46b834107ae 0x2dc36d803f0151 0x29c40ea8256807f))) (q (q (w 0x7640308ac915ca 0xfc00782cb0412 0xfe07588d70682 0xc1a030c4fd1421) (w 0x17bc25f84f50116 0x13041a0830f13e2 0x2992054c03f0206 0xab44e482110116)) (q (w 0xd040988aab00d6 0xab2035c03f0206 0x40c1a083031706 0x13a205bc0a9007e) (w 0xd41208a651702 0x49c054854d01c6 0xd0405b806b025a 0x18fc2084035807e)))) (q (q (q (w 0xfc1a0810312ca 0x3fc209406b806a 0x259401a806b13ea 0xd61a0803f0206) (w 0x127c2038aff09d1 0xd0408189650bde 0x1ae01f803509ee 0x1ae0358b15007d)) (q (w 0x13d4035808b0931 0xd601f8103006a 0x13a42ff88791041 0x17602e88f0807f) (w 0x1ae19c81011459 0x2a619c86e10175 0xce4080806b11e2 0x2de11c863c80d7))) (q (q (w 0x4205dc40b0f81 0x17c4c840eb8b82 0x17e00782cb0412 0x26a07fc98b007d) (w 0x26e38980ff174a 0xd04165851500bd 0x374274405f91e2 0x3f44c880650256)) (q (w 0x23c41a0809b059a 0x16c4120410180be 0x26441a080650566 0x40e3f088f1059a) (w 0x1f8408181e109d1 0x14041f184e88207 0xb344c881a700ca 0xd425588f10202)))))) (q (q (q (q (q (w 0xfa032c7e10206 0x19404d403f8bfa 0x18a02fc7e100be 0x12ac2bf80930682) (w 0xb042744063806a 0x18e47880631322 0x1474047807f11e1 0xd42558063086a)) (q (w 0x6da01ac05d0fc2 0x23c41a0857d12a6 0x2f2c389405d95e6 0x30c13340638682) (w 0x17457988f10412 0x174031803e80bb 0x17c3f080351192 0xd40f480fe806b))) (q (q (w 0x5443940358fc2 0x187c01a8799002b 0x149c29680b4806b 0x17627c8522807f) (w 0x1fb43be824f1009 0x2004219857706ae 0x18e2fc880280bf 0xbd2032c8791001)) (q (w 0x2524005409382fe 0x17e43fb400b87ca 0x2012061c8030137 0x17f43f340ff82d2) (w 0x13f43fb864b0203 0x122081c77d1002 0x1df4400834501fe 0x201416f857881ff)))) (q (q (q (w 0x4663be88010186 0x48e3d085fd1779 0x62409141278a42 0xc6c1b8812705ea) (w 0x16e441b8b468247 0x48c30c801b0c2e 0x16443f987ff11b2 0x182430384c709fe)) (q (w 0x20043be80650f8a 0x1fdc07f87e90206 0x19608c87ed0186 0xd443f385fd0fed) (w 0x1963be880100ca 0x444061c5cf0fed 0x28ac28840ff80ca 0x40e11084ab0876))) (q (q (w 0x35c270876b03a1 0x220c02d87f90fee 0x8042d687f30116 0xd4c1a587c50fce) (w 0x19430286090626 0x3fc40087f10fd2 0x1f1449881008233 0x13bc3fc80651456)) (q (w 0x4643fb84f90fe6 0x121408041199002 0xf9c3c487f70ac2 0x1fa407f809b1006) (w 0x40208cc8010232 0x1fdc08c8617074a 0x26e04d880301fe 0x138a080c80107ca))))) (q (q (q (q (w 0x4040418049067e 0x3fc04d805f00ba 0x2ecc242405d9002 0x14ac5f7405f874a) (w 0x26e1d586170c32 0x940e282750119 0x24643268317137e 0x19d433d80f101da)) (q (w 0x16c273853f03a2 0xf043f982010ffe 0x1fbc3a285910b5a 0x33c190805d1002) (w 0x1fd452c408d80ca 0x74c2e98025091e 0x71413a81c9039a 0x80418b89bf03a2))) (q (q (w 0x139c02d83210b32 0x105c28d8568804b 0x12344e584470856 0x9411c87ff0b3e) (w 0x19ec48c864d0cce 0x16c273853f0cea 0x33c02e87ef0fe6 0x1f143f4808d00ca)) (q (w 0x942fe8068804b 0x26c3d0805d0222 0x960328a6b1002 0xd2c02482df1009) (w 0x98c40080250fce 0x19408880c31002 0x1761e08438804b 0x963fb802500c5)))) (q (q (q (w 0xbba031c1e90475 0x17d43fb406581f6 0x64422a4025804a 0x23604c855a80d3) (w 0x9e204dc02909d1 0x24a40dd40c384fa 0x188441240ed95f6 0x20442918825013e)) (q (w 0x18a449b83f0813f 0x1adc356866d0c72 0xfec08440f19232 0xac24f86250986) (w 0x1dfc0458a2b1032 0xcfc403809f0876 0x176c14c801881ff 0x1244077864101e6))) (q (q (w 0x47c0da84450042 0x1aec33c868d0d6a 0x167c08e8a0707f2 0x6621684d700b6) (w 0x864058001102d 0x40611c83c10639 0x7143448919149d 0x25ac4038aed0402)) (q (w 0x8ca084c0210442 0xc4c0fb842b0cb2 0x424024804d0202 0x42602d881f0b3e) (w 0x8e41e085290071 0x46450280568233 0x178c31685b91046 0x10ec08485cb08ce)))))))) (q (q (q (q (q (q (q (w 0x207c2cf8021091a 0x42632b880680af 0xf3c4038aed1381 0x46631282210772) (w 0x15c38689190042 0x48e2ca8180823f 0x111c2158417023e 0x15c38886b5087a)) (q (w 0x88424684c70042 0x15e02d881f0b3e 0x1f1a08fc47d1659 0x15e010805704c6) (w 0x48a093c2df0041 0x2acc411412384c6 0x1f1c150802512b2 0x207c010805704c6))) (q (q (w 0x4ae32b802080af 0x18940ca83fb02b5 0x144c2f887a30a1e 0x3a400981c30396) (w 0x10bc1ea842103ee 0x4040918aed0652 0x8413180490472 0x201c4fe88171022)) (q (w 0x3d45768a4081d3 0x15dc0104101900e 0x23f437486b10202 0x4ac40380e90856) (w 0x20442798819024e 0x40c3e3405780ae 0x204401082f304c6 0x15c277881909f2)))) (q (q (q (w 0xf9202bc0210212 0x201c1a987c71456 0x27c01087f10c12 0xf43fd40e980ae) (w 0xd4c3e380ff078a 0x188408886050c12 0x2bc056846b079e 0x151402b81a900ea)) (q (w 0x8407488190c4a 0x181421d8ad4815b 0x276a057c057013e 0x18b420687a3074e) (w 0x944ac85c51046 0x8cc0e482950542 0x246100805b0122 0x24434489190231))) (q (q (w 0x201c40f83e50ff6 0x1f1c18986050b22 0x1fc401e860906a6 0x206405680af102e) (w 0x8402b809f01d2 0x1cec38640218222 0x28c03a84870bce 0x18844a482930b96)) (q (w 0xfb201ec62f0c4a 0x15e43c8049068a 0x15a03ac66d0611 0x2094010877f02d2) (w 0x2460f880248043 0x27e45d8531087d 0x27e04f852d0a5d 0x1dea056c1af0f09))))) (q (q (q (q (w 0x163c07640af8076 0x1a8a074c3bb029a 0x218207fc203019e 0x35e07a80d7099a) (w 0x19040b2808d0bb5 0x12cc06a80cb0dd2 0x3d446484cd10c2 0x89c0fc81fd0082)) (q (w 0x8e4194842b0452 0x2cfc439888b0b22 0x7dc10088e90b3e 0x2e945dc82f08083) (w 0xd241d2895f127e 0x2a9c47784e9011b 0x10643980410f32 0x18942f883c90171))) (q (q (w 0xc405840b98a1e 0x18641d583ff07fa 0x11342b481f50172 0x8e428884510892) (w 0x117c303834b07ca 0x2e4169403192b2 0x11b205cc6070696 0x186405c800503ea)) (q (w 0x269431283c907f6 0xca44ac803107d6 0x8e42ad86070696 0x229c1f588d48063) (w 0x232c3cd859f01ae 0x89c10081f711d6 0x4420840b98452 0xc4065c0130012)))) (q (q (q (w 0xd2c01080b90a52 0xbcc110860706aa 0x7dc11c83290856 0x2182018c2010b22) (w 0x21ac3d480f501a2 0xfac01480ad00e2 0x218c30684c70eaa 0x21d42cf86050a52)) (q (w 0x8a4113803110e2 0x7dc11c83290856 0x2c1c018c2010b22 0x1ebc2cf87bc8173) (w 0x1e2c2cf879681ab 0xd2c2fd802081af 0x10401880b90c0e 0x88401640318b22))) (q (q (w 0xc41f3820105e6 0x10604183e4805b 0x81c28f894901d9 0x191a041c0010f36) (w 0x16e438a80830a52 0x1740f981df05b6 0x167c3c584490302 0xa420d80010f2e)) (q (w 0xb401883e50092 0x164411c83290082 0x226a016c20103ee 0x9202ec8c70b3e) (w 0x57404e4083818a 0xeec0bc87bf00e6 0xfc41fc815f04be 0x1efa039c6c10d36)))))) (q (q (q (q (q (w 0x2d429580250712 0x23bc2948619124a 0x264a05cc3710512 0x17c42fe882103e6) (w 0x7425440c58a1e 0x1ae434a825f003e 0x3dc24983f90bd6 0x12cc2f285410a86)) (q (w 0x1b8c3748719095e 0x16e42e1802500e6 0x14a405a80c50c2a 0x232444585cb0446) (w 0xd7426880b901f2 0x167c59f8227044a 0x164411c83290856 0x80401688e90c72))) (q (q (w 0x2a9a00ec03103ee 0x1c43df401f805a 0x12a42f580d900de 0x17942a080f70926) (w 0x1ba438c84af0966 0x105c01280730dc6 0x108c2b485b90b86 0x23bc294801d016a)) (q (w 0x134405c80f9003e 0x88c11386391192 0x172c194842b044a 0xc42c8823906ba) (w 0x167c59f88a51116 0x7dc016820111d2 0x28c27d854e803b 0x149c46480010f32)))) (q (q (q (w 0x740238529016a 0xf54474859f114a 0x16440fb823906ba 0x232401680310402) (w 0x7e478801d805a 0x7c00e80570f39 0x4d443b402d8402 0xb4088801d0063)) (q (w 0x1be04083e4805b 0x8200ec01d145d 0x7c016801d1412 0x17d4463401d8b22) (w 0x7600e859d003f 0x1e3a016c5fd0041 0x23fc01240718bf2 0x20624d802480e7))) (q (q (w 0x2e60f9836b13a9 0x2e42062c1ef0049 0x186406cc5270a5a 0x3b41d2873e81db) (w 0x36606c861481ef 0x3e6024833b00dd 0xbb432387870289 0xcec2b0855d0b82)) (q (w 0x192427780d90582 0x3e407683b11242 0x33621680cc81b3 0xac26181771641) (w 0x3343c884ef0c4a 0x3643c087cf0776 0x1e0c2cf80f90116 0x3b449883990ef6))))) (q (q (q (q (w 0x1e5c21d85fd0efe 0xae07b87850f3a 0x1e3c01586270f15 0x33632b879c8057) (w 0x1e3c01585f50f31 0x3b62fa878e81b3 0x299a07bc9590049 0xd0c3ce84330282)) (q (w 0x92080c0ed0f32 0x36c2014109875e 0x1e1408383050802 0xa8441b84c50be2) (w 0x16e42ae87790a1e 0x140c4a18b91004a 0x249400d86170f1e 0x4043bd80d90c32))) (q (q (w 0x181c2d6878b0c12 0x1dfa06dc0ed0f32 0xdc453d85710fae 0x252415380d90c72) (w 0x172c54d87190d82 0x165c23480db0f16 0x16b43c781010ef6 0x1e6430480d90c0e)) (q (w 0x1e143ce862101da 0x1cfa066c797019a 0x3b43cc80cd0676 0x9a403a86bc819b) (w 0xf0449040758c72 0x1e6406685190efe 0xa8401240cd81da 0x36e162867081b3)))) (q (q (q (w 0x16e42e180d90bc1 0x3b64d782f081b3 0x2632080c029102d 0xebc56f86190a4e) (w 0x4661368024820f 0x912091c9250049 0x9dc14b81ff0186 0x85c0a940c38dfe)) (q (w 0x15602a829e824f 0x23aa095cbdb0049 0xe84012412d960a 0x4ce0f680248263) (w 0x9209cc3950049 0x96c1db413b8b86 0x51e13980248283 0x95a0a8c2710049))) (q (q (w 0x94c012415384b6 0x56612d85c882af 0x92043c25b010d 0x25f40124085810a) (w 0x57651a802482b7 0x920b1c25b11b1 0x279c01241659302 0x5b61d4802482cf)) (q (w 0xada0b7c3cd0049 0xb3c012417584b6 0x5e6501802482ef 0x920bfcb170049) (w 0x794012418397be 0x6461ce8024830b 0x920c9c1970049 0x93401241958a1a))))))) (q (q (q (q (q (q (w 0x66e12d85a0832f 0x920cec6450049 0x284012419f8556 0x9608380248143) (w 0x48425d84b91501 0xc6c4b84107821a 0x7c0cc88e8821b 0x20b40a7412191da)) (q (w 0x23b409087970002 0x7e00f88e905aa 0x4861a881350ed1 0x53e30484fd0269) (w 0xbc416381330da5 0x2102099c19705d6 0x49c44a41038206 0x40c160816f028a))) (q (q (w 0x235c0cb879d0266 0x18242d3813109fa 0xc43b87e51152 0x1822081c121029e) (w 0x40e090810309f2 0xd2c09880a102d9 0xa1408c40a18206 0xa3408c41218516)) (q (w 0x4860908623050e 0x46415e853d0865 0x1894310890704b2 0x4841618741032e) (w 0x39416380e7005e 0x182427e80a10052 0x31408182e905e2 0xbc1a885d6805f)))) (q (q (q (w 0x40c00085d88207 0xa2081c0290142 0x40c01580250002 0x96050802f06a2) (w 0x42401480010bad 0x1762015c63b004a 0xa4012802f8212 0x1c52012c0a10056)) (q (w 0x44004802b882a 0x461a581668013 0x21d2050c5ad13a9 0x21a401785f90246) (w 0xd4449f8bc0805f 0x20fa081ca5d0ef6 0x5ec3ea41198bf2 0x42408286e10b5e))) (q (q (w 0xbb42f6810586a2 0xa400081031446 0x1e6a090c351005e 0x424062812100e2) (w 0xbc01480010206 0x1e6c28f80e880e3 0xa40008781040e 0x1c40178025025a)) (q (w 0x4ac0ae809d1446 0x53446540e9818a 0x62405d4103906a 0x36153814d001a) (w 0x4b454f81030232 0x288c04e81db0212 0x5fc370819314fa 0x8840178025018a))))) (q (q (q (q (w 0x1c6074835100e2 0x1c4098834b14f9 0xb0c09c82e880e3 0x11b400681048177) (w 0xbcc01286e10ab2 0x1c6c0cb87ad01c2 0x2102006c07101ba 0x17e401440a98152)) (q (w 0x4095879a81d3 0x14da082c0e90052 0x20400d861908c2 0x38c1a880250212) (w 0x16d2040c07101ba 0xc2c3f183b9054e 0x1f04006883f12ca 0x229c16280bb013a))) (q (q (w 0x13fc040871b0f5a 0x38c06e864b024a 0x18e4074810506a2 0xa403880e5004a) (w 0x1e5c040812c801b 0x1c40728001001a 0x44006c02f0052 0x4a40b686d28023)) (q (w 0xb1c098819701c6 0xd2c008860900e2 0x113c281402f801a 0xbc08385ad0092) (w 0xb1c16086090c0e 0x1c401280110bde 0x36006834b0262 0x46062813b0ad5)))) (q (q (q (w 0x186400d85270ea9 0x260098008804b 0xbe3c580011135 0x259c1f781130965) (w 0x1a3437281a30d76 0xa7411a86890d16 0x1e6a038c373039e 0x149c04f40818166)) (q (w 0x1f9451588a8813f 0xd5c30340b39082 0x1ea43e1824f0ef2 0x16bc09b85af0bfe) (w 0x1ea41a5802c8177 0xb63bc87b50002 0x87c0ff872f0e09 0x1194011841e81cb))) (q (q (w 0x68c34384450886 0x2182011c68b0d22 0x74c1e885df0192 0x1b1c0118a8d036a) (w 0x40c5817d0bb6 0xa9c02d80e509ae 0x183c04f86188047 0x13f4309809481d3)) (q (w 0x256074802d0f86 0x183c04a809f0c29 0x25400587c0812b 0x2ec3cf87bd09fa) (w 0xd4401083450f4a 0xb41aa87a90f86 0x842fd87c08017 0x45a04ac02d06a2)))))) (q (q (q (q (q (w 0x154c34483b90dfe 0x27e10081cf040a 0x2741dd80f10215 0x1ebc06a809f0322) (w 0x1e9418985b707da 0xa9c1a88021068a 0x2c3de80bb0f3e 0xd543d487c3012a)) (q (w 0x1f0c0b48049005a 0x2c2fa87be8017 0xb60a187c28017 0x1f0c016808f00fd) (w 0x18f405e80fa805b 0x1fe11c84850dba 0x252a005c00b0f69 0x167c03c4095858a))) (q (q (w 0x19b437088a900f3 0xa842de81730e66 0x3400187e511da 0x257c2b080ec8177) (w 0x23cc1d286070c2e 0x13a05dc34b0176 0x2ec005804f8746 0x13a05dc34b0c76)) (q (w 0x13e478800b0696 0x143c02881070989 0x185c29b85030aba 0xe9430c805f0036) (w 0x16b4024808b0c12 0x2b2a028c34b0c0e 0x14447985bd0722 0x3430385ad1152)))) (q (q (q (w 0x52c1a5811111da 0x181a027c04f11e2 0x28e447983a50b12 0xc4478804f0696) (w 0x17c5ce40318222 0x235c27c80b3119a 0x169c30486070092 0x4d400188770696)) (q (w 0xc647881110062 0xe240c4852105e9 0x1b404e8a3d005a 0x233431d863909b6) (w 0xa8437088a903d6 0xc6c1a8800d11da 0x6bc00187e50152 0x23c4018879d0176))) (q (q (w 0x1e2001cb9f145a 0x2bea016c2a10b7a 0x2bc00140318a3e 0x17fc189834b0f9a) (w 0x1463128002809f 0x21c202fc02d10e1 0xe203cc29d02c6 0xe62f68565084e)) (q (w 0x17e431805f10e9 0x21d2017c02f10c5 0x109404840818102 0x2a610b835c8123) (w 0x2a057c3d50005 0x167c43140b38a56 0x29c438940bb90e2 0x2b6205ec9931772))))) (q (q (q (q (w 0x25d402340d592be 0x11e46482d50582 0xf82074c3d70005 0x2a9c47740ed88ee) (w 0x60c0ce899281e3 0x872082c0f10212 0x55c0bb80bd08ee 0x67c5d280dd0ab2)) (q (w 0x11c161813902ba 0x41e0628105069a 0x122c10e808f0109 0xd82042c0c5017a) (w 0x2c1bb80850486 0xd3407080e301ba 0x42c354869f0776 0x21cc32a8107013a))) (q (q (w 0xc4c023883d0692 0x2440254085820a 0x23a2025c1650276 0x264c02588ef029a) (w 0xd3404281790bda 0x21cc32a8107013a 0x414023883d0692 0x5440ab8ba48097)) (q (w 0x216062813902ba 0x1407181490015 0xaf421485b50156 0x61c140846f0776) (w 0x51c1538011013a 0x8e4452808502a2 0x12c0418033003e 0x42409d849500e6)))) (q (q (q (w 0x20f406285f911de 0x21cc1a68655008e 0x51a002c1050692 0x144644047847e) (w 0x12e3108002800b 0x1e3c0eb8a8d0075 0x2324463800307ce 0x2162fd81008107)) (q (w 0x231c31c89491709 0x47a047c1010006 0x16fc2dd88c1099e 0x18a441a89ef00b2) (w 0x1b4061889b046a 0x1d842bc85b70b2e 0x66c463863910fa 0xc9c0e788cb07ce))) (q (q (w 0x1aec34686b70dca 0x40404786bd0cda 0x14ec2ed4059810a 0x7ec08a86410962) (w 0x30c580823500aa 0x1b6202ac6e50b2e 0x2c4412f85e50496 0x142429586150b72)) (q (w 0x14a417f81b30b96 0x23041ac80550472 0x27ac0df8607098e 0x34c064889b0b5a) (w 0xb5c02c878f0106 0x1a540d1868d0cda 0x1adc35c86bb0d7a 0x2d841cf809d011e))))))))) (q (q (q (q (q (q (q (w 0x18e443e87610016 0xc465819b118e 0xf9c05285ff000e 0x40419381cf0442) (w 0x16dc44d4055810a 0x15423f80750f1e 0x66c4638639039e 0x156080800307ce)) (q (w 0x16612788790f1d 0xc2ff80550fb2 0xc2ff805880ab 0x231c03a800280b3) (w 0x3440b80590fb2 0x3405f406d80aa 0x15444d806d16a6 0xc03a8b5280db))) (q (q (w 0x1540068817118e 0x1b203ac0590fb2 0x1a4321406d8b6e 0x7344f58517098e) (w 0x1cb430a809d03a6 0x11fc067889b0d06 0x1ae435f813b0322 0xb8c4658b5300ea)) (q (w 0x21f43b0818f0bf6 0x3440b80a50c72 0x1f6415383e700aa 0x1e3a02ac8c700b2) (w 0x14a02ac05500da 0x15c081809f0276 0x1741f38007062a 0x231c43c87d90b6e)))) (q (q (q (w 0x4040018061106a 0x232a029c5ff00aa 0x1c18a84fd007a 0xa9c2db805d07ce) (w 0x15c0308835118e 0x17fc02a88790fb2 0x27c0c8403d8006 0x174029809d007a)) (q (w 0x15c3ec8835062a 0xf9c43c80610b6e 0x40400388c70006 0x1d1a01ec5ff00aa) (w 0x17fc00382f3027e 0xf444fb40078f1e 0x2645a985db019e 0xee42a4862f00e2))) (q (q (w 0x14400c80ef01e6 0x20d4521809d023a 0x39426b824f000e 0x10b401182a700b6) (w 0x2943b086271136 0x75c01d88c70b2e 0xc1f380550202 0x23042ff803d0f1e)) (q (w 0xc04304401990fa 0x20d400c808b09de 0x75c01d824f000e 0xf43c783e70202) (w 0xc02a85ff0c4e 0x93c5aa806e800f 0xf0411c83290092 0xc02a80070082))))) (q (q (q (q (w 0x1e01e878f0bfe 0xeec17b40198136 0x1e2fe80068047 0x20a40e0832510e5) (w 0x6600c88688077 0xea002c00d0009 0xd3c027403b84ca 0x10611c80b8807b)) (q (w 0x192027c34d02c1 0x22407c40538bde 0x1661d2807e80ab 0x46a02ec31901fd) (w 0xf7400140618642 0x196070800a8007 0x2a034c0df0015 0xeac005406d8746))) (q (q (w 0x2e1d8800a80e3 0x39a03ac14b010d 0x52c29b407f8296 0x2160a581408107) (w 0x21e17582c71761 0x1d0c30c801b1691 0x12c2e380508037 0xb1c05086fa8117)) (q (w 0x23e17780db0bda 0x21d2043c34f010d 0x194c09e85f90036 0x10dc43588fd0dd2) (w 0x22c438807710c6 0x1e4056803b1052 0x154007800d0f9a 0xf0411c851b0856)))) (q (q (q (w 0x21c0e485730116 0x2c6a043ca4b00ef 0x1de03b8087058a 0x178c0ac848d0049) (w 0x8cc0fb804d0b96 0x1b5c35a86930e22 0x138402d842b0886 0x2ec2dc841708e2)) (q (w 0xe40c0886309c6 0x1e437d808f0782 0xbbc3e682c7058a 0x15cc01d8077147e) (w 0x22c056800d10e2 0x1fc00d8158804b 0x148c224842f001e 0x8e41e0800d035e))) (q (q (w 0x60401b84710852 0x9404583c100f6 0x1eaa007c08b0112 0x94045800f05ca) (w 0xcec0458048801f 0x22c02a400f801e 0x138c25b85848037 0xf9449082d90a06)) (q (w 0x961e081af0092 0x6040e5844904c1 0xc4c170882910d6 0x1241f2892107ee) (w 0x3c0568089004a 0x6c04582390782 0x3d402184b2804b 0x20a443589d9078e)))))) (q (q (q (q (q (w 0x12449083f70626 0x1f426f808b0782 0x63439586e51232 0x17c05687350e5a) (w 0xc4399866d005a 0x21d400d83710b7a 0x3400780250e86 0x22c04487cd10e2)) (q (w 0x12a007c0190af6 0xf4c530401b87b2 0xb6609885a804b 0x28a018c0e90615) (w 0x3a40f14037815e 0xee00586188073 0x1600680050f31 0x2c201fc03f0cdd))) (q (q (w 0x186a021c097008a 0x74011404596da 0x8e2fc8080803b 0x1e00780070041) (w 0x17045ea400d801a 0x16e11c842e809b 0x9611c8329004a 0xae202fc04d0c39)) (q (w 0x7a41638aeb081e 0xd1c3818b0d146e 0x16a03bc3a5076a 0x186405980cb0026) (w 0x4e2d5836b00e2 0xa627485f50051 0x11a02dc4110a35 0x2b8c0a8815b02fe)))) (q (q (q (w 0x654039803308de 0x8e409d80c50022 0x5ac07586168023 0x8e41618483080e) (w 0x424008403381b6 0x11e01480f08023 0x11602380290089 0xdac1ef849d0049)) (q (w 0x1dc00a89fe804b 0xb5402380290442 0x2db4337401589d2 0x1c4c0b589b880e3) (w 0x36c11c8041008a 0x21cc000879900ca 0x2c01488c900e2 0x1c2a022c4e9008e))) (q (q (w 0x2ea42ea85170126 0x276454d86290b76 0x1adc35e89190cda 0x2741dd837507e2) (w 0x229401984db0b3e 0x18e43cc8065008a 0x2ed40088001054e 0x543f0807110e6)) (q (w 0x23243b6800b11d2 0x13a40238029107a 0x229402087128017 0xeec02785b50416) (w 0xa8c0b5809d0f32 0x21cc4dc83990002 0x1dc031801511d2 0x20f44648239030a))))) (q (q (q (q (w 0x2c27480470052 0x18438c85e2802b 0x104452848d0b3e 0x12c38985cb002e) (w 0x137c068816b012a 0x1e642dc89b90a1e 0x23a415089030cde 0x222c11c80f7011a)) (q (w 0x143c04140179192 0x31c26489ec8067 0x2ee402988d30ad2 0x242c02f816b004a) (w 0x23a431c815f0d72 0x2ed446485210472 0x5c0088873053a 0xdac00a883d0fc2))) (q (q (w 0x1044c985850066 0x11c2d584e90052 0x112409740258016 0x146c17080c10896) (w 0x108c21c856d05ce 0x21cc00087990472 0x2c00a87e1002e 0x16141b588c9107a)) (q (w 0x13a401480411326 0x362022c025008e 0x12c31c85cb003a 0x2464336804511d2) (w 0x27408686b70d7a 0x6245da80250732 0x44439829d0712 0x20f400587e1002e)))) (q (q (q (w 0x5427480470052 0x136c17a88e8803b 0xe2414e801d114a 0x21cc5da80110312) (w 0x148400a87e1002e 0x20f402384e90016 0x132005c0291192 0x461618b390a4e)) (q (w 0x2cd200ac16b01d5 0xdc02540118022 0x1f5200bc5270a9e 0x8e41da81e915fe) (w 0x13ec00b80b4803b 0x2c02380670052 0x12040518550802f 0x1440258907015e))) (q (q (w 0x5c05a80670a4e 0x4443980010f32 0x11c03384e9007e 0x2e00580291192) (w 0x4611c80af0151 0x5e10a8153038d 0x3f449f80310109 0x212012c3390582)) (q (w 0x1c6c10a895f0072 0x962c18339004a 0x15942b4801501f5 0x3ec00d854a8063) (w 0x5c230401b816e 0x18544dc80150ac6 0x16ac00880310066 0x142c2823906d6))))))) (q (q (q (q (q (w 0xe6416a88450b06 0x1e6419c82c101aa 0x232402c88730002 0x13a402380290016) (w 0xb0425a830a8023 0x43cc85830672 0x2324023805910e6 0x5600584e90052)) (q (w 0x44452857111d1 0x21141c48035053a 0x400282d50f32 0x2c023805910e6) (w 0xee401484e91192 0x125c0214011802a 0x2e92019c0a3012e 0xc400d8b1f002e))) (q (q (w 0x19c03a80330852 0x54001801102ea 0x211406a806b0732 0x1e6400283390b06) (w 0x1642c288730002 0x13a416a82c1008e 0xa446480350442 0x82001c2390016)) (q (w 0x1f62002c003131e 0x226c3c788c7021e 0xb1c03482ea8017 0x561d980028023) (w 0x5400bc0230031 0x7cc02d4015800a 0x257c053801103d2 0xf0411c806d0696)))) (q (q (q (w 0x1400a80170006 0x1a008c00300ae 0x4400183c10eae 0xc1e080111242) (w 0xf0450480048023 0x14d400b40058006 0x560018005000e 0x5e0018055000d)) (q (w 0xbc2de84db02a9 0x7200dc0190102 0x15c40ed802d0586 0xd442fc88a7004a) (w 0xa8c00b80150036 0x3400c8389025a 0x44002800f000e 0x73c02e40058006))) (q (q (w 0x1e3c46087d9106a 0xe3c1fb806f0af2 0x3dc131833f0026 0x14024834b0042) (w 0xd2c01085fd0006 0x2a008c0030092 0x44271842b0bfa 0xd2c03780f70042)) (q (w 0x15e41318049067e 0x3b2005c003000a 0x14459c802702e2 0xb140ef80950a1e) (w 0x183c00f86390472 0x40668009002e 0x3c00389310032 0xf0400585290af2))))) (q (q (w 0xea008c0050006 0x35c2dc88370166 0x7cc020841d005e 0x240b580110056) (w 0x181c29482a3007a 0x6400b8001003e 0x2c0078007001a 0xc1e080050af2)) (q (w 0x8b0472 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h106 h111 h114 h117 h120 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4014,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R Z1654 u128 128),(R Z3077 u59 59)⟩,⟨⟨Z290,Z4087,Z290,Z290⟩,(R u71 Z1158 71),(R u101 (R u71 Z1988 71) 101),Z3441⟩,⟨Z525,Z1373,(R Z2270 u106 106),Z3789⟩,⟨Z769,Z1510,Z2627,Z3943⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4031,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,(R u114 Z1750 114),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4109,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1195,(R u121 Z2109 121),Z3563⟩,⟨Z573,Z1402,Z2342,Z3862⟩,⟨Z798,Z1537,(R u114 Z2675 114),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4049 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1839,Z3321⟩,⟨⟨(R u65 Z428 65),(R Z4132 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1265 121),(R Z2220 u123 123),Z3619⟩,⟨Z631,Z1428,Z2437,Z3898⟩,⟨(R u65 Z849 65),Z1558,(R u114 Z2796 114),Z3978⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,Z1103,(R u101 Z1898 101),Z3384⟩,⟨⟨Z478,(R Z4152 u63 63),Z478,Z478⟩,Z1325,Z2238,Z3708⟩,⟨Z704,(R (R Z1469 u25 25) u61 61),(R u114 Z2580 114),(R Z3921 u106 106)⟩,⟨Z901,Z1600,Z2881,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R Z1658 u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4096 u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),Z2023,Z3508⟩,⟨Z540,(R Z1389 u123 123),Z2276,Z3824⟩,⟨Z774,Z1514,(R Z2641 u123 123),Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4035,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R Z1760 u106 106),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u71 Z367 71),(R Z4113 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1201,(R Z2139 u41 41),Z3574⟩,⟨Z585,Z1406,Z2359,Z3868⟩,⟨Z804,Z1541,Z2682,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,Z1846,Z3331⟩,⟨⟨Z443,(R Z4137 u106 106),Z443,Z443⟩,(R u121 Z1274 121),Z2224,Z3644⟩,⟨(R Z651 u69 69),Z1432,Z2461,Z3903⟩,⟨Z864,Z1583,(R (R Z2803 u117 117) u120 120),Z3982⟩⟩,⟨⟨⟨Z186,(R Z4070 u106 106),Z186,Z186⟩,Z1112,(R u37 Z1915 37),Z3390⟩,⟨⟨(R Z490 u106 106),(R Z4162 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,(R Z1336 u122 122),Z2242,Z3724⟩,⟨(R u7 Z720 7),Z1485,(R (R u114 Z2591 114) u122 122),(R Z3931 u120 120)⟩,⟨(R u114 Z905 114),Z1607,Z2885,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,(R u101 (R u65 Z1698 65) 101),(R Z3182 u61 61)⟩,⟨⟨(R u71 Z327 71),Z4100,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),Z2030,Z3514⟩,⟨Z546,(R Z1393 u123 123),(R u101 Z2311 101),Z3828⟩,⟨Z778,Z1520,Z2647,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z994,Z1791,Z3280⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,Z1219,(R (R Z2193 u41 41) u59 59),Z3579⟩,⟨Z597,Z1413,Z2371,Z3876⟩,⟨Z810,Z1545,(R u114 Z2689 114),Z3969⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,Z1051,Z1853,Z3338⟩,⟨⟨Z453,(R Z4143 u120 120),Z453,Z453⟩,(R u121 Z1280 121),Z2229,Z3654⟩,⟨Z678,Z1436,(R (R Z2485 u111 111) u128 128),Z3907⟩,⟨Z876,Z1588,Z2813,Z3986⟩⟩,⟨⟨⟨Z191,(R Z4075 u120 120),Z191,Z191⟩,Z1127,(R u101 Z1937 101),Z3427⟩,⟨⟨Z499,(R Z4166 u63 63),Z499,Z499⟩,(R Z1340 u122 122),Z2256,Z3757⟩,⟨(R u71 Z739 71),Z1500,(R (R Z2615 u49 49) u59 59),Z3935⟩,⟨(R u114 Z909 114),Z1628,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4026,(R u1 Z36 1),(R u1 Z36 1)⟩,Z964,Z1723,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,Z1187,(R Z2058 u120 120),Z3531⟩,⟨Z569,Z1397,Z2330,Z3832⟩,⟨Z790,Z1533,Z2657,Z3957⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,Z1817,Z3284⟩,⟨⟨(R u65 Z418 65),Z4128,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1231 u120 120),Z2200,Z3615⟩,⟨Z605,Z1423,Z2383,Z3881⟩,⟨(R u65 Z840 65),Z1553,Z2753,Z3973⟩⟩,⟨⟨⟨Z160,Z4062,Z160,Z160⟩,(R (R Z1075 u69 69) u117 117),Z1869,Z3372⟩,⟨⟨Z458,Z4148,Z458,Z458⟩,Z1315,Z2233,Z3661⟩,⟨Z700,Z1441,(R u121 (R u114 Z2523 114) 121),Z3914⟩,⟨(R u114 Z894 114),Z1594,(R (R Z2855 u117 117) u120 120),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4079,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),Z3434⟩,⟨Z512,(R (R Z1364 u25 25) u59 59),Z2266,Z3762⟩,⟨Z758,Z1504,Z2621,Z3939⟩,⟨Z919,Z1632,(R u58 (R u57 Z2952 57) 58),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4015,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,(R Z1655 u128 128),Z3098⟩,⟨⟨Z293,Z4088,Z293,Z293⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),Z3452⟩,⟨Z529,Z1378,(R Z2271 u106 106),Z3791⟩,⟨Z770,Z1511,Z2632,Z3944⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,Z974,Z1751,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z363 71),(R Z4110 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1197,(R Z2112 u106 106),Z3564⟩,⟨Z574,Z1403,Z2344,Z3863⟩,⟨Z799,Z1538,(R u114 Z2676 114),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4050,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z1842,Z3322⟩,⟨⟨(R u65 Z430 65),(R Z4133 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1268 121),(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨Z635,Z1429,Z2444,Z3900⟩,⟨(R u65 Z851 65),Z1559,(R u114 Z2797 114),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z183,Z4067,Z183,Z183⟩,Z1106,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3385⟩,⟨⟨Z480,Z4159,Z480,Z480⟩,Z1326,Z2239,Z3715⟩,⟨(R u7 Z710 7),(R (R Z1470 u25 25) u61 61),(R u114 Z2586 114),(R Z3922 u106 106)⟩,⟨Z902,Z1603,Z2882,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R u37 (R u1 Z1666 1) 37),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u71 Z319 71),Z4097,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),Z2025,Z3509⟩,⟨Z541,(R Z1390 u123 123),(R u37 Z2278 37),Z3825⟩,⟨Z775,Z1515,(R Z2642 u123 123),Z3948⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,Z986,Z1765,Z3275⟩,⟨⟨(R u71 Z368 71),(R Z4114 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1202,Z2170,Z3575⟩,⟨Z593,Z1408,Z2365,Z3873⟩,⟨Z805,Z1542,Z2683,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,Z1848,Z3333⟩,⟨⟨Z444,(R Z4138 u106 106),Z444,Z444⟩,(R u121 Z1276 121),Z2225,Z3645⟩,⟨Z652,Z1433,(R (R Z2482 u111 111) u128 128),Z3904⟩,⟨Z865,Z1584,Z2806,Z3983⟩⟩,⟨⟨⟨Z187,Z4071,Z187,Z187⟩,Z1117,(R u101 Z1933 101),Z3397⟩,⟨⟨Z493,(R Z4163 u120 120),Z493,Z493⟩,(R Z1337 u122 122),Z2243,Z3752⟩,⟨(R u7 Z723 7),(R Z1495 u125 125),(R (R u114 Z2592 114) u122 122),(R Z3932 u120 120)⟩,⟨(R u114 Z906 114),Z1609,(R u121 Z2942 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,Z954,(R u101 (R u65 Z1703 65) 101),Z3204⟩,⟨⟨(R u71 Z328 71),(R Z4101 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),Z2031,Z3515⟩,⟨Z547,Z1394,(R u101 Z2320 101),Z3829⟩,⟨Z785,Z1527,Z2652,Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,Z1799,Z3281⟩,⟨⟨(R u1 Z398 1),(R Z4125 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1220,(R (R Z2194 u41 41) u59 59),Z3589⟩,⟨Z598,Z1414,Z2375,Z3877⟩,⟨Z811,Z1546,Z2693,Z3970⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,Z1054,Z1865,Z3339⟩,⟨⟨Z454,Z4144,Z454,Z454⟩,Z1282,Z2230,Z3656⟩,⟨Z682,Z1438,(R (R Z2486 u111 111) u128 128),Z3908⟩,⟨Z878,Z1589,(R Z2830 u63 63),Z3987⟩⟩,⟨⟨⟨Z247,Z4076,Z247,Z247⟩,Z1128,(R u101 Z1938 101),Z3430⟩,⟨⟨Z500,(R Z4167 u63 63),Z500,Z500⟩,Z1341,Z2257,Z3759⟩,⟨(R u71 Z742 71),Z1501,(R (R Z2616 u49 49) u59 59),Z3936⟩,⟨(R u114 Z910 114),Z1629,(R u58 (R u57 Z2947 57) 58),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,Z1727,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z4105 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1191,(R Z2060 u120 120),Z3534⟩,⟨Z570,Z1399,Z2333,Z3854⟩,⟨Z791,Z1534,Z2664,Z3958⟩⟩,⟨⟨⟨Z87,(R Z4046 u120 120),Z87,Z87⟩,Z1019,Z1818,Z3317⟩,⟨⟨(R u65 Z421 65),Z4129,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1232 u120 120),Z2205,Z3616⟩,⟨Z609,Z1424,Z2389,Z3895⟩,⟨(R u65 Z843 65),Z1554,Z2757,Z3975⟩⟩,⟨⟨⟨Z161,Z4063,Z161,Z161⟩,Z1076,Z1870,Z3373⟩,⟨⟨Z459,(R Z4149 u120 120),Z459,Z459⟩,Z1316,Z2234,Z3663⟩,⟨Z701,Z1445,(R u121 Z2529 121),Z3915⟩,⟨Z895,Z1595,(R (R Z2856 u117 117) u120 120),Z3991⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4080,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1971 7) 37),Z3436⟩,⟨Z519,(R (R Z1365 u25 25) u59 59),Z2267,Z3763⟩,⟨Z759,Z1505,Z2623,Z3940⟩,⟨Z921,Z1633,(R u58 (R u57 Z2953 57) 58),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R Z1656 u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z295 u69 69),Z4090,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),Z3458⟩,⟨Z535,Z1379,(R Z2272 u106 106),Z3792⟩,⟨Z771,Z1512,Z2633,Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4033 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z977,(R u114 Z1754 114),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4111,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1199,(R u58 Z2134 58),Z3568⟩,⟨Z576,Z1404,Z2345,Z3864⟩,⟨Z801,Z1539,(R u114 Z2677 114),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,Z1843,Z3328⟩,⟨⟨Z436,(R Z4135 u106 106),Z436,Z436⟩,(R u121 Z1270 121),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z644,Z1430,Z2458,Z3901⟩,⟨(R u65 Z856 65),Z1564,(R u114 Z2798 114),Z3980⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,Z1108,(R u37 Z1906 37),Z3386⟩,⟨⟨Z483,Z4160,Z483,Z483⟩,Z1328,Z2240,Z3716⟩,⟨(R u7 Z713 7),Z1475,(R (R u114 Z2588 114) u122 122),Z3924⟩,⟨(R u114 Z903 114),Z1604,Z2883,(R Z3998 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u37 (R u1 Z1672 1) 37),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u71 Z320 71),Z4098,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2028,Z3510⟩,⟨Z543,(R Z1391 u123 123),(R u37 Z2291 37),Z3826⟩,⟨Z776,Z1516,(R Z2644 u123 123),Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,Z991,Z1773,Z3278⟩,⟨⟨(R u71 Z369 71),(R Z4115 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1209,Z2188,Z3577⟩,⟨Z595,Z1411,Z2369,Z3874⟩,⟨Z806,Z1543,(R u114 Z2687 114),Z3967⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,Z1034,Z1849,Z3335⟩,⟨⟨Z451,(R (R Z4139 u63 63) u106 106),Z451,Z451⟩,(R u121 Z1277 121),Z2227,Z3651⟩,⟨Z674,Z1434,(R Z2483 u111 111),Z3905⟩,⟨Z866,Z1585,Z2807,Z3984⟩⟩,⟨⟨⟨Z189,Z4072,Z189,Z189⟩,Z1123,(R u101 Z1934 101),Z3401⟩,⟨⟨Z496,(R (R Z4164 u63 63) u120 120),Z496,Z496⟩,(R Z1338 u122 122),Z2254,Z3753⟩,⟨(R u71 Z733 71),(R Z1496 u125 125),(R (R u114 Z2593 114) u122 122),Z3933⟩,⟨Z907,Z1610,(R u121 Z2943 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z4102 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2048,Z3528⟩,⟨Z548,Z1395,(R (R Z2325 u111 111) u125 125),Z3830⟩,⟨Z787,Z1531,Z2653,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4041 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z996,Z1813,Z3282⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4126,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1222,(R Z2195 u59 59),Z3591⟩,⟨Z599,Z1421,(R Z2376 u106 106),Z3878⟩,⟨(R u1 Z814 1),Z1547,(R Z2698 u120 120),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z158,Z4060,Z158,Z158⟩,(R (R Z1072 u69 69) u117 117),Z1866,Z3341⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1288,Z2231,Z3658⟩,⟨Z685,Z1439,(R Z2487 u128 128),Z3909⟩,⟨Z891,Z1590,(R Z2832 u63 63),Z3988⟩⟩,⟨⟨⟨Z261,Z4077,Z261,Z261⟩,(R u7 Z1137 7),(R u101 Z1939 101),Z3432⟩,⟨Z503,Z1358,Z2258,Z3760⟩,⟨(R u71 Z745 71),Z1502,(R (R Z2618 u49 49) u59 59),(R Z3937 u63 63)⟩,⟨Z911,Z1630,(R u58 (R u57 Z2949 57) 58),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4029,(R u1 Z40 1),(R u1 Z40 1)⟩,Z968,(R Z1735 u50 50),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,(R u121 Z2102 121),Z3536⟩,⟨Z571,Z1400,Z2340,Z3860⟩,⟨Z794,Z1535,Z2665,(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4047,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1020,Z1830,Z3318⟩,⟨⟨(R u65 Z422 65),(R Z4130 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1233 u120 120),(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨(R Z625 u5 5),Z1426,(R Z2408 u63 63),Z3896⟩,⟨(R u65 Z845 65),Z1555,Z2768,(R Z3976 u120 120)⟩⟩,⟨⟨⟨Z164,(R Z4064 u63 63),Z164,Z164⟩,Z1098,(R u37 (R Z1888 u5 5) 37),Z3375⟩,⟨⟨Z469,Z4150,Z469,Z469⟩,Z1317,Z2235,Z3665⟩,⟨Z702,Z1447,(R u114 Z2568 114),Z3916⟩,⟨(R u114 Z897 114),Z1597,Z2867,Z3992⟩⟩,⟨⟨⟨Z287,(R Z4085 u106 106),Z287,Z287⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),Z3437⟩,⟨Z522,(R Z1366 u59 59),Z2268,Z3764⟩,⟨Z764,Z1506,Z2624,Z3941⟩,⟨Z922,Z1643,(R u58 (R u57 Z2956 57) 58),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R Z1657 u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1165 71),Z2011,Z3485⟩,⟨Z538,Z1381,(R Z2275 u106 106),Z3823⟩,⟨Z772,Z1513,Z2639,Z3946⟩⟩,⟨⟨⟨Z61,Z4034,Z61,Z61⟩,Z979,(R u114 Z1757 114),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4112,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1200,Z2135,Z3572⟩,⟨Z583,Z1405,Z2358,Z3866⟩,⟨Z802,Z1540,Z2681,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,Z1844,Z3330⟩,⟨⟨Z440,(R (R Z4136 u106 106) u120 120),Z440,Z440⟩,(R u121 Z1271 121),Z2223,Z3635⟩,⟨(R Z646 u69 69),Z1431,Z2460,Z3902⟩,⟨Z859,Z1565,Z2799,Z3981⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,Z1109,(R u37 Z1909 37),Z3388⟩,⟨⟨(R Z488 u106 106),(R Z4161 u63 63),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1331,Z2241,Z3722⟩,⟨(R u7 Z716 7),Z1476,(R (R u114 Z2589 114) u122 122),Z3926⟩,⟨Z904,Z1606,Z2884,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u101 (R u65 Z1692 65) 101),Z3158⟩,⟨⟨(R u71 Z321 71),Z4099,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2029,Z3512⟩,⟨Z545,(R Z1392 u123 123),(R u101 Z2307 101),Z3827⟩,⟨Z777,Z1517,(R Z2645 u123 123),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,Z1788,Z3279⟩,⟨⟨(R u71 Z370 71),Z4116,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,(R (R Z2191 u41 41) u59 59),Z3578⟩,⟨Z596,Z1412,Z2370,Z3875⟩,⟨Z807,Z1544,(R u114 Z2688 114),Z3968⟩⟩,⟨⟨⟨Z155,(R Z4056 u106 106),Z155,Z155⟩,Z1038,Z1852,Z3337⟩,⟨⟨Z452,Z4140,Z452,Z452⟩,(R u121 Z1279 121),Z2228,Z3652⟩,⟨Z675,Z1435,(R (R Z2484 u111 111) u128 128),Z3906⟩,⟨Z875,Z1586,Z2810,Z3985⟩⟩,⟨⟨⟨Z190,Z4074,Z190,Z190⟩,Z1124,(R u101 Z1936 101),Z3422⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,(R Z1339 u122 122),Z2255,Z3756⟩,⟨(R u71 Z736 71),(R Z1498 u125 125),Z2594,Z3934⟩,⟨(R u114 Z908 114),Z1627,(R u121 Z2944 121),Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4025 u106 106),Z35,Z35⟩,Z961,Z1712,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4103,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1183,Z2055,Z3530⟩,⟨Z568,Z1396,Z2329,Z3831⟩,⟨Z788,Z1532,Z2654,(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1017,Z1814,Z3283⟩,⟨⟨(R u65 Z415 65),Z4127,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1230 u120 120),Z2198,Z3614⟩,⟨Z602,Z1422,(R Z2377 u106 106),Z3879⟩,⟨(R (R Z833 u25 25) u49 49),Z1550,(R u37 Z2703 37),Z3972⟩⟩,⟨⟨⟨Z159,(R Z4061 u120 120),Z159,Z159⟩,(R (R Z1073 u69 69) u117 117),Z1867,Z3351⟩,⟨⟨Z456,(R Z4146 u63 63),Z456,Z456⟩,(R Z1309 u25 25),Z2232,Z3660⟩,⟨Z699,Z1440,(R u121 (R u114 Z2516 114) 121),Z3910⟩,⟨Z892,Z1592,Z2850,Z3989⟩⟩,⟨⟨⟨Z264,(R Z4078 u63 63),Z264,Z264⟩,(R u7 Z1139 7),(R u101 Z1941 101),Z3433⟩,⟨Z509,(R (R Z1363 u25 25) u59 59),Z2259,Z3761⟩,⟨(R u71 Z748 71),Z1503,(R Z2619 u59 59),(R Z3938 u63 63)⟩,⟨Z917,Z1631,(R u58 (R u57 Z2950 57) 58),(R Z4008 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4030 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z969,(R Z1737 u50 50),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z360,Z4107,Z360,Z360⟩,Z1194,(R u121 Z2106 121),Z3540⟩,⟨Z572,Z1401,Z2341,Z3861⟩,⟨Z795,Z1536,Z2666,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1021,Z1831,Z3319⟩,⟨⟨(R u65 Z424 65),(R Z4131 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1234 u120 120),(R (R Z2219 u111 111) u123 123),Z3618⟩,⟨Z628,Z1427,Z2435,Z3897⟩,⟨(R u65 Z847 65),Z1556,Z2769,Z3977⟩⟩,⟨⟨⟨Z179,Z4065,Z179,Z179⟩,Z1102,(R u101 Z1891 101),Z3382⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,Z1322,Z2236,Z3670⟩,⟨Z703,Z1461,(R u114 Z2571 114),Z3920⟩,⟨(R u114 Z899 114),Z1598,Z2868,(R Z3995 u120 120)⟩⟩,⟨⟨⟨Z288,(R Z4086 u106 106),Z288,Z288⟩,Z1151,(R u37 (R u7 Z1974 7) 37),Z3439⟩,⟨Z523,Z1372,Z2269,Z3784⟩,⟨Z768,Z1508,Z2626,Z3942⟩,⟨Z924,Z1644,Z3052,(R Z4013 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
