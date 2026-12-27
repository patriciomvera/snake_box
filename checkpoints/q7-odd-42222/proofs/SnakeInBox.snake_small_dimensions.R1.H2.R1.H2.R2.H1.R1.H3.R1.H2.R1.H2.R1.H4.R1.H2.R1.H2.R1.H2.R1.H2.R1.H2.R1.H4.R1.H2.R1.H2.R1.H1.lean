import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543830572) (lf 286725) (lf 286725)) (lf 12819226791) (lf 62128917192777) (lf 1024053)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 66524816023607) (lf 119311441764553) (lf 70927023841345)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211759) (lf 53332689952801) (lf 3490073)) (node (node (lf 24741763391493) (lf 126457259802696) (lf 24741763391493) (lf 24741763391493)) (lf 117111747322053) (lf 62129722662957) (lf 3391829))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 91882494582086001678942224) (lf 1744981) (lf 141303956299993)) (node (node (lf 116558702772373) (lf 116559507521576) (lf 116558702772373) (lf 116558702772373)) (lf 1414164371881811994) (lf 136904298930329) (lf 141304359002337)) (node (node (lf 2214846491) (lf 117660227125306) (lf 2214846491) (lf 2214846491)) (lf 140200686117047) (lf 13134568226422339960868) (lf 3424553)) (node (node (lf 127005338443943) (lf 123159530176596) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453641) (lf 139104127393965) (lf 3490145))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 12550840499) (lf 1540282755513507910) (lf 14020102025498287898684)) (node (node (lf 963857191877664902) (lf 117659287601196) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723839311925) (lf 53332555767837) (lf 9482770506747171700960)) (node (node (lf 53330676293663) (lf 126456722931776) (lf 53330676293663) (lf 53330676293663)) (lf 35738222010417) (lf 135255433986214) (lf 3473719)) (node (node (lf 96768366002312) (lf 131956428636256) (lf 96768366002312) (lf 96768366002312)) (lf 972891882211819656) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 1396149973103861782) (lf 48934106603545) (lf 1720445434923302974)) (node (node (lf 119307817394327) (lf 116560312827956) (lf 119307817394327) (lf 119307817394327)) (lf 106115557138589) (lf 9298167940976811344028) (lf 3178761)) (node (node (lf 123708011454617) (lf 15302418532) (lf 123708011454617) (lf 123708011454617)) (lf 1153027620231053472) (lf 66528037642313) (lf 3178821)) (node (node (lf 128654538801323) (lf 138555109113976) (lf 128654538801323) (lf 128654538801323)) (lf 15906513101) (lf 1153054011731837104) (lf 3416479)))) (node (node (node (node (lf 1589382) (lf 12214919222) (lf 1589382) (lf 1589382)) (lf 35737416622125) (lf 101553901283135817486237712) (lf 17114800375)) (node (node (lf 15944596496389) (lf 136349911810076) (lf 15944596496389) (lf 15944596496389)) (lf 35737953542185) (lf 136904298930391) (lf 70927023743073)) (node (node (lf 51129237069845) (lf 126456051843126) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956063) (lf 106390194929471083827036192) (lf 3277083)) (node (node (lf 55528088969221) (lf 139651399532616) (lf 55528088969221) (lf 55528088969221)) (lf 1026932878649893058) (lf 139104396091627) (lf 3473751))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 132504104607919) (lf 119311307530437) (lf 16712122584)) (node (node (lf 47830433718291) (lf 126455112319016) (lf 47830433718291) (lf 47830433718291)) (lf 9224218816401005428890) (lf 6376104027) (lf 141304358969537)) (node (node (lf 86441664369572614550798358) (lf 136351925076026) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911309471) (lf 15839568068) (lf 3195179)) (node (node (lf 1035923583082487942) (lf 136353669906516) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 99135754527527676485877828) (lf 69826572574827) (lf 3359079))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 33538661720085) (lf 119311441748167) (lf 141304224522429)) (node (node (lf 18143619751945) (lf 131952938975276) (lf 18143619751945) (lf 18143619751945)) (lf 33538661785629) (lf 68725718556701) (lf 3195139)) (node (node (lf 35736342732817) (lf 139650862661696) (lf 35736342732817) (lf 35736342732817)) (lf 96718788228421268288241712) (lf 57731273498697) (lf 3359035)) (node (node (lf 96768366002312) (lf 126459138850916) (lf 96768366002312) (lf 96768366002312)) (lf 12175328519692063703106) (lf 62129856716849) (lf 3482023))) (node (node (node (lf 3288473609) (lf 92369446043676) (lf 3288473609) (lf 3288473609)) (lf 105015642742935) (lf 66526426882121) (lf 141304358887647)) (node (node (lf 720660063086346376) (lf 126455917625396) (lf 720660063086346376) (lf 720660063086346376)) (lf 103915996946589) (lf 53332690034775) (lf 3244303)) (node (node (lf 8265006124671624741008) (lf 16107724912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 581699) (lf 7449976939) (lf 3375433)) (node (lf 103915728511147) (lf 663631) (lf 2023635) (lf 3383707)))) (node (node (node (node (lf 1409392645) (lf 1597447) (lf 1409392645) (lf 1409392645)) (lf 35737416605737) (lf 123709085524113) (lf 17114783975)) (node (node (lf 46730922074117) (lf 98967321215016) (lf 46730922074117) (lf 46730922074117)) (lf 66524279119897) (lf 123709622493385) (lf 70926889525313)) (node (node (lf 85837127663781805736280084) (lf 139650191573046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705567) (lf 123709622460577) (lf 3522845)) (node (node (lf 30239724216359) (lf 15033172047) (lf 30239724216359) (lf 30239724216359)) (lf 98530627489893313900199942) (lf 139104127639725) (lf 3211615))) (node (node (node (lf 40134925950981) (lf 16107044871) (lf 40134925950981) (lf 40134925950981)) (lf 106114751733905) (lf 119311307415701) (lf 16980599003)) (node (node (lf 47832446984211) (lf 139649252048936) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026797) (lf 14832853147) (lf 141304224751841)) (node (node (lf 12819095707) (lf 13087801408) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 61029808136231) (lf 3522861)) (node (node (lf 57727649128487) (lf 125358687682646) (lf 57727649128487) (lf 57727649128487)) (lf 119310502125765) (lf 69826438324327) (lf 3506535))) (node (node (node (lf 253969) (lf 13087473688) (lf 253969) (lf 253969)) (lf 103366241173652) (lf 9076798002144061571222) (lf 1139548160517701820)) (node (node (lf 84628054144109948558278664) (lf 100067638165556) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472891) (lf 139103322218709) (lf 3293443)) (node (node (lf 53328528744465) (lf 1695939) (lf 53328528744465) (lf 53328528744465)) (lf 96718788228420168508112928) (lf 62129454243881) (lf 3350935)) (node (node (lf 32438613270563) (lf 139653278580836) (lf 32438613270563) (lf 32438613270563)) (lf 1794243) (lf 111225898279995991998988336) (lf 3424633))) (node (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 1107986125593821334) (lf 66526963769429) (lf 9445881521099734106302)) (node (node (lf 972865490711134344) (lf 139650057355316) (lf 972865490711134344) (lf 972865490711134344)) (lf 7084401006900703232156) (lf 69825498701855) (lf 3457297)) (node (node (lf 2886000675) (lf 16913031292) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 15906726059) (lf 3490121)) (node (lf 3288719399) (lf 1712335) (lf 1728691) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 13422878792) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 8855446076609906966672) (lf 16577781943)) (node (node (lf 117108525703317) (lf 11274838056) (lf 117108525703317) (lf 117108525703317)) (lf 94300641436780481776877608) (lf 119311307448473) (lf 70926620958785)) (node (node (lf 121508719763613) (lf 109963645616186) (lf 121508719763613) (lf 121508719763613)) (lf 106115691405487) (lf 9445746397715736690848) (lf 3260711)) (node (node (lf 56628540203047) (lf 16643981391) (lf 56628540203047) (lf 56628540203047)) (lf 7896134315035445444742) (lf 139104396091597) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 16912449543) (lf 40134926082057) (lf 40134926082057)) (lf 7084346957107568115856) (lf 972894631594852500) (lf 16846250171)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860085) (lf 68725987057755) (lf 141303956250849)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (lf 70922862583869) (lf 13208364209916567142438) (lf 3391797)) (node (node (lf 89464347826474012186542088) (lf 138552827412566) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 119311039013001) (lf 132507192090855) (lf 3211631))) (node (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 1777753) (lf 70927023595583)) (node (node (lf 84628054252200188107194376) (lf 13087703092) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399599773) (lf 139103053717709) (lf 3449251)) (node (node (lf 106113677910169) (lf 14362894422) (lf 106113677910169) (lf 106113677910169)) (lf 141300197728433) (lf 62129454227529) (lf 3473729)) (node (node (lf 58827831861283) (lf 139653412798566) (lf 58827831861283) (lf 58827831861283)) (lf 5436448837) (lf 132507192107217) (lf 3187075))) (node (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 31339772813353) (lf 53332287234073) (lf 9408965512754617893054)) (node (node (lf 32437539397651) (lf 13087719478) (lf 32437539397651) (lf 32437539397651)) (lf 35738356244535) (lf 8265145767599913156766) (lf 3375385)) (node (node (lf 55528088969251) (lf 116561655005256) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692805) (lf 68727060930667) (lf 3342667)) (node (lf 11879702699) (lf 1712209) (lf 991317) (lf 10469212167))))) (node (node (node (node (node (lf 548883) (lf 12080021511) (lf 548883) (lf 548883)) (lf 16040452263) (lf 53331750363153) (lf 827477)) (node (node (lf 15944596496403) (lf 125354795368476) (lf 15944596496403) (lf 15944596496403)) (lf 31339772715033) (lf 136903762043093) (lf 70927023808625)) (node (node (lf 119857371906203) (lf 117659958689846) (lf 119857371906203) (lf 119857371906203)) (lf 35738356211743) (lf 106390194929471084095537232) (lf 3522841)) (node (node (lf 55528357437477) (lf 131954818023496) (lf 55528357437477) (lf 55528357437477)) (lf 125908377215173) (lf 68727060930637) (lf 3424597))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 106114751783085) (lf 51132995510293) (lf 140754200477912)) (node (node (lf 116560313385109) (lf 117659019165736) (lf 116560313385109) (lf 116560313385109)) (lf 1414164371814563866) (lf 136903761928345) (lf 141304359002305)) (node (node (lf 2214846487) (lf 123157785346106) (lf 2214846487) (lf 2214846487)) (lf 140200686117039) (lf 15839568068) (lf 3457321)) (node (node (lf 127005875314855) (lf 125358553464916) (lf 127005875314855) (lf 127005875314855)) (lf 57729796874309) (lf 8855504637150434525356) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 92369177608216) (lf 756688309946753158) (lf 756688309946753158)) (lf 12550856883) (lf 1540282755513507862) (lf 141304224768189)) (node (node (lf 963870386419851398) (lf 123156845821996) (lf 963870386419851398) (lf 963870386419851398)) (lf 35738221912093) (lf 68725987057741) (lf 9482770506746634698944)) (node (node (lf 18143888220177) (lf 131954281152576) (lf 18143888220177) (lf 18143888220177)) (lf 35737953509409) (lf 1108016365720617126) (lf 3506487)) (node (node (lf 11812544678) (lf 136354475212896) (lf 11812544678) (lf 11812544678)) (lf 972891882211803272) (lf 9372026984762365821102) (lf 3375473))) (node (node (node (lf 927837191354318982) (lf 136349643374616) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396146674501730326) (lf 53332287348809) (lf 14093889002892771967038)) (node (node (lf 119307280507017) (lf 117659824472116) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3227913)) (node (node (lf 7084274890716363292816) (lf 15435874371) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1153027620096835744) (lf 66528037642281) (lf 3227973)) (node (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (lf 14832738501) (lf 1153054011731607728) (lf 3506557)))) (node (node (node (node (lf 1409359877) (lf 12483354682) (lf 1409359877) (lf 1409359877)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 16712130791)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542169) (lf 136903762043081) (lf 70927023743041)) (node (node (lf 33537319477269) (lf 131953610063926) (lf 33537319477269) (lf 33537319477269)) (lf 34638576148527) (lf 106390194929469984315408416) (lf 3326235)) (node (node (lf 55528894341157) (lf 14227767375) (lf 55528894341157) (lf 55528894341157)) (lf 1026937276964839618) (lf 132507057873069) (lf 3490135))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 117112149942421) (lf 17181909208)) (node (node (lf 30238650343447) (lf 131952670539816) (lf 30238650343447) (lf 30238650343447)) (lf 9224227823600260169882) (lf 6376087579) (lf 141304358904001)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 15839568068) (lf 3260715)) (node (node (lf 1035927981531652230) (lf 138552693194836) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 99135754527523827993837576) (lf 69826572574823) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 102264782405656) (lf 24740957921293) (lf 24740957921293)) (lf 11363464596172608667668) (lf 119311441649815) (lf 1153060609606910172)) (node (node (lf 31338296188949) (lf 136350985551916) (lf 31338296188949) (lf 31338296188949)) (lf 68723570810909) (lf 105181121517887267174711324) (lf 3227907)) (node (node (lf 53328528777233) (lf 13422362691) (lf 53328528777233) (lf 53328528777233)) (lf 96718788228421268288241696) (lf 57731273498665) (lf 3391803)) (node (node (lf 11812544648) (lf 131956697071716) (lf 11812544648) (lf 11812544648)) (lf 1679555) (lf 62129722499121) (lf 3506545))) (node (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (lf 855784546461073558) (lf 48934106505241) (lf 141304358887615)) (node (node (lf 7969714099905612644488) (lf 131953475846196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971885) (lf 69825498701915) (lf 3260687)) (node (node (lf 8265006124671490523280) (lf 16643981379) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1614019) (lf 7449960491) (lf 3408201)) (node (lf 130304812916909) (lf 647239) (lf 2023603) (lf 3408255)))) (node (node (node (node (lf 2483200005) (lf 1105987) (lf 2483200005) (lf 2483200005)) (lf 62125695672361) (lf 132505178546321) (lf 17114783959)) (node (node (lf 46731190509573) (lf 100066832859176) (lf 46731190509573) (lf 46731190509573)) (lf 35737953443865) (lf 136904298930389) (lf 70926889394241)) (node (node (lf 85837127663781805736230924) (lf 105565599039546) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216672815) (lf 9445746397716005191888) (lf 3522847)) (node (node (lf 56628540153895) (lf 15301640271) (lf 56628540153895) (lf 56628540153895)) (lf 98531217785703672605851654) (lf 139104396091621) (lf 3244383))) (node (node (node (lf 22541666230281) (lf 16107233392) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607913) (lf 121510330671253) (lf 16980598971)) (node (node (lf 47832447049751) (lf 98967589650476) (lf 47832447049751) (lf 47832447049751)) (lf 35738222026781) (lf 14967070875) (lf 141304224751809)) (node (node (lf 14966579355) (lf 109964048269376) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751483038) (lf 1612349146718330950) (lf 3178801)) (node (node (lf 89462576903014139050622984) (lf 126458199326806) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 110514274869385) (lf 69826438324271) (lf 3539303))) (node (node (node (lf 385041) (lf 109961363914776) (lf 385041) (lf 385041)) (lf 12148162708) (lf 9076770979996205891734) (lf 1153060608667254972)) (node (node (lf 84628054252200188107210772) (lf 102266661453876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916399665325) (lf 123709890928797) (lf 3326211)) (node (node (lf 53330676293657) (lf 14227767363) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421873) (lf 66527500755017) (lf 3375425)) (node (node (lf 58827831877675) (lf 131956831289446) (lf 58827831877675) (lf 58827831877675)) (lf 1925315) (lf 111225898279995991730552880) (lf 3449251))) (node (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 1107989974220062870) (lf 53332287332377) (lf 9445881521099733975230)) (node (node (lf 972865490711117960) (lf 102266795671606) (lf 972865490711117960) (lf 972865490711117960)) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 3490065)) (node (node (lf 1306066984232058915) (lf 17046683715) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 46734412161093) (lf 1126030764565946538) (lf 3195211)) (node (lf 7449485359) (lf 1695943) (lf 137455463973042) (lf 3539327)))) (node (node (node (node (lf 73735) (lf 1105999) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 14430150867) (lf 16577650871)) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (lf 1531963) (lf 136903762026649) (lf 70926084087873)) (node (node (lf 8117414157133615939732) (lf 12482895930) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 9445746396616225063072) (lf 3326247)) (node (node (lf 88859811084653856798556166) (lf 16912449615) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8486430125394151096454) (lf 139104396091565) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 16912539772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8855301943827497320592) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 118209782161559) (lf 13087637548) (lf 118209782161559) (lf 118209782161559)) (lf 33539064438813) (lf 53332555816989) (lf 141303956250817)) (node (node (lf 1318945) (lf 117660629778496) (lf 1318945) (lf 1318945)) (lf 35738356228145) (lf 135255904018630) (lf 3359031)) (node (node (lf 89464347826477860678582280) (lf 139652339056726) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 972891882211819716) (lf 140203907735787) (lf 3260783))) (node (node (node (lf 1433745) (lf 123155503644696) (lf 1433745) (lf 1433745)) (lf 34638441930791) (lf 53332287348821) (lf 69826438225983)) (node (node (lf 84122774184073) (lf 109963242962996) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021037) (lf 139103053717661) (lf 3482023)) (node (node (lf 88521223381137) (lf 15033172035) (lf 88521223381137) (lf 88521223381137)) (lf 869299194305052832) (lf 62129454227497) (lf 3506497)) (node (node (lf 10994736874783114616866) (lf 136355548954736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6241787981) (lf 141303419347121) (lf 3219847))) (node (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 31339772813337) (lf 66526963769369) (lf 2105473)) (node (node (lf 50031738724379) (lf 109963377180726) (lf 50031738724379) (lf 50031738724379)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3408153)) (node (node (lf 29140078338083) (lf 117661166649416) (lf 29140078338083) (lf 29140078338083)) (lf 55530236715013) (lf 62129722712109) (lf 3178833)) (node (lf 11879702695) (lf 53331750395977) (lf 991285) (lf 10470088732))))) (node (node (node (node (node (lf 548899) (lf 12080701492) (lf 548899) (lf 548899)) (lf 16040583343) (lf 62127843385361) (lf 827445)) (node (node (lf 29138736029715) (lf 126454307012636) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136297) (lf 119311441764505) (lf 70927023808609)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 106389051217826615441096736) (lf 3195163)) (node (node (lf 29139809902597) (lf 136352864600136) (lf 29139809902597) (lf 29139809902597)) (lf 125908377247941) (lf 68727060930605) (lf 3359063))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 106114751783081) (lf 6241820693) (lf 17181909238)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 9224227824150620029098) (lf 9150593986187843240136) (lf 141304358969585)) (node (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (lf 140200686117023) (lf 1933541) (lf 3506473)) (node (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (lf 44535120437257) (lf 1957999) (lf 3539297))) (node (node (node (lf 900803498022609030) (lf 94568200896536) (lf 900803498022609030) (lf 900803498022609030)) (lf 102266796671155) (lf 1540279456911376406) (lf 141304224653533)) (node (node (lf 1253401) (lf 125355869110316) (lf 1253401) (lf 1253401)) (lf 68723839311917) (lf 53332555702301) (lf 9482770504547611443392)) (node (node (lf 35736342732825) (lf 136352327729216) (lf 35736342732825) (lf 35736342732825)) (lf 70922862534705) (lf 1108016365720617126) (lf 3522871)) (node (node (lf 96768366002312) (lf 138553498501216) (lf 96768366002312) (lf 96768366002312)) (lf 745549) (lf 9372022478413690945710) (lf 3441009))) (node (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 11437260579666835849238) (lf 66526963769431) (lf 1720444884026638398)) (node (node (lf 119307817394325) (lf 123157382692916) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472877) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 8264866511433774596240) (lf 15436636262) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1597507) (lf 62129453998121) (lf 3227975)) (node (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906480325) (lf 1153054011597390000) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 12885426183) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 132506252353741) (lf 16712130775)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023605) (lf 119311441666201) (lf 70927023611969)) (node (node (lf 51129237020685) (lf 136351656640566) (lf 51129237020685) (lf 51129237020685)) (lf 69823216705591) (lf 141302345490653) (lf 3391773)) (node (node (lf 1368103) (lf 14228774996) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 139104127639781) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 15301927012) (lf 22541666164741) (lf 22541666164741)) (lf 106114751766673) (lf 121510599237829) (lf 17114833147)) (node (node (lf 47830836387863) (lf 136350717116456) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 14967087323) (lf 141304358772929)) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 1892455) (lf 3309867)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 99135754527527676485877768) (lf 62129856897071) (lf 3424615))) (node (node (node (lf 24740957888517) (lf 105563317338136) (lf 24740957888517) (lf 24740957888517)) (lf 103915996995733) (lf 9076798002144061571270) (lf 1153060609606910140)) (node (node (lf 48930482233353) (lf 138550008840236) (lf 48930482233353) (lf 48930482233353)) (lf 106115557187765) (lf 139103053766869) (lf 3252619)) (node (node (lf 53330676293661) (lf 13423370312) (lf 53330676293661) (lf 53330676293661)) (lf 96718788228421268288176160) (lf 66528037642343) (lf 3440955)) (node (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (lf 1794253) (lf 111225898279995991999184976) (lf 3252619))) (node (node (node (lf 5436219409) (lf 98966515908636) (lf 5436219409) (lf 5436219409)) (lf 1107989974220161190) (lf 66526426882073) (lf 141304358756543)) (node (node (lf 972865490711134356) (lf 136351522422836) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100905971869) (lf 69825498701911) (lf 3293455)) (node (node (lf 2617548835) (lf 16644595832) (lf 2617548835) (lf 2617548835)) (lf 1630403) (lf 1630363545496281130) (lf 3424585)) (node (lf 1062952877763674252) (lf 778319) (lf 2056403) (lf 3441023)))) (node (node (node (node (lf 4630814725) (lf 1597575) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 8265082710607389065360) (lf 17114783927)) (node (node (lf 83418980732527781374738436) (lf 102265856147496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524816023593) (lf 123709622493337) (lf 70926621089889)) (node (node (lf 103914654638229) (lf 12482797626) (lf 103914654638229) (lf 103914654638229)) (lf 69823216672799) (lf 9445746397716005191840) (lf 3391779)) (node (node (lf 30239724199971) (lf 15435874383) (lf 30239724199971) (lf 30239724199971)) (lf 98531217821735768159698950) (lf 132507057823949) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 16643981319) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 990910679573217476) (lf 17114816747)) (node (node (lf 84023517438318590189256710) (lf 100067101294636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311931) (lf 1810525) (lf 141304224686273)) (node (node (lf 12819095703) (lf 12885549120) (lf 12819095703) (lf 12819095703)) (lf 9371806279240076607646) (lf 1612349146718330918) (lf 3309873)) (node (node (lf 89464347826477860678582308) (lf 131955757547606) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 119310502125705) (lf 69826438291503) (lf 3391851))) (node (node (node (lf 9961593105864873607174) (lf 10201194520) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366241173652) (lf 9076798002144061472918) (lf 2089087)) (node (node (lf 84628054252196339615170568) (lf 105565196386356) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399665309) (lf 139103322218701) (lf 3350935)) (node (node (lf 53330676293649) (lf 14228676692) (lf 53330676293649) (lf 53330676293649)) (lf 141300197744829) (lf 66527500754985) (lf 3408193)) (node (node (lf 32438747488291) (lf 136354877866086) (lf 32438747488291) (lf 32438747488291)) (lf 1925339) (lf 111225898279994892218925104) (lf 3506553))) (node (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 48933972287513) (lf 9445881521099197104318)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (lf 9298023808193998979228) (lf 105785658223678075989245982) (lf 3178773)) (node (node (lf 24741763391523) (lf 17047249022) (lf 24741763391523) (lf 24741763391523)) (lf 55530505183301) (lf 1941613) (lf 3244363)) (node (lf 7449468971) (lf 1827023) (lf 1024121) (lf 10200743943)))) (node (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 62125695639569) (lf 14698586323) (lf 2039929)) (node (node (lf 117110136348821) (lf 109962437656616) (lf 117110136348821) (lf 117110136348821)) (lf 34638576050203) (lf 136904298930377) (lf 141304359002361)) (node (node (lf 8117414157133615939724) (lf 13893058618) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691372719) (lf 1876069) (lf 3375401)) (node (node (lf 88859811120685952352403462) (lf 17046683727) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8486466157489704943750) (lf 139104127590605) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 17046683655) (lf 92919001391241) (lf 92919001391241)) (lf 8855301943827497287824) (lf 990910679573102740) (lf 9372081034554964132026)) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (lf 35738221977645) (lf 53332555767885) (lf 141303956119745)) (node (node (lf 18144022470681) (lf 123158187999296) (lf 18144022470681) (lf 18144022470681)) (lf 70922862583857) (lf 135255904018598) (lf 3408183)) (node (node (lf 89464347826477860678565896) (lf 125359358771296) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 936859236700815496) (lf 140203907735783) (lf 3285391))) (node (node (node (lf 1302663) (lf 125354526933016) (lf 1302663) (lf 1302663)) (lf 31339772698647) (lf 48934106603593) (lf 1720445434923434078)) (node (node (lf 119307280507029) (lf 12080242740) (lf 119307280507029) (lf 119307280507029)) (lf 139100906021021) (lf 139103053652125) (lf 3547567)) (node (node (lf 106113677893777) (lf 15033983072) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231151792) (lf 66527500738633) (lf 3522881)) (node (node (lf 129205167038635) (lf 138554572243056) (lf 129205167038635) (lf 129205167038635)) (lf 5436448781) (lf 141303419117745) (lf 3375485))) (node (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 35737953558569) (lf 66526426767385) (lf 70927023841393)) (node (node (lf 10404368998033204142098) (lf 12214460470) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356244511) (lf 1843297) (lf 3424537)) (node (node (lf 55528357404707) (lf 123158724870216) (lf 55528357404707) (lf 55528357404707)) (lf 97926681079912863791333380) (lf 68727060930661) (lf 3211601)) (node (lf 16040468655) (lf 62127843418185) (lf 1024101) (lf 11274616839))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 62128917192721) (lf 696373)) (node (node (lf 46730922074131) (lf 131951865233436) (lf 46730922074131) (lf 46730922074131)) (lf 66524279136281) (lf 123709622509769) (lf 70927023808577)) (node (node (lf 51129505521691) (lf 125356540198966) (lf 51129505521691) (lf 51129505521691)) (lf 69823350956079) (lf 106390194929471084095537184) (lf 3244315)) (node (node (lf 55528894308389) (lf 138551887888456) (lf 55528894308389) (lf 55528894308389)) (lf 954875284611965122) (lf 62129722466349) (lf 3424599))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 132503030849705) (lf 12544200349672429617172) (lf 140754200477912)) (node (node (lf 30238247673875) (lf 125355600674856) (lf 30238247673875) (lf 30238247673875)) (lf 9224227824150620029082) (lf 8265118743802991411352) (lf 141304358969569)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (lf 105015911309487) (lf 1876164) (lf 3522857)) (node (node (lf 819750800968704134) (lf 131955623329876) (lf 819750800968704134) (lf 819750800968704134)) (lf 57729796874249) (lf 62129856929895) (lf 3391845))) (node (node (node (lf 900812294115631238) (lf 98966247473176) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482805) (lf 12617996333166656798742) (lf 141304224653501)) (node (node (lf 18143619768341) (lf 126455380754476) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311901) (lf 68725987057693) (lf 3162371)) (node (node (lf 53328528777241) (lf 138551351017536) (lf 53328528777241) (lf 53328528777241)) (lf 96716463925156082222497824) (lf 62129454243941) (lf 3277113)) (node (node (lf 11342758024) (lf 139653010145376) (lf 11342758024) (lf 11342758024)) (lf 876635) (lf 1974385) (lf 3457393))) (node (node (node (lf 2214731785) (lf 139648178307096) (lf 2214731785) (lf 2214731785)) (lf 1396149973036613654) (lf 53332287348761) (lf 141304358985967)) (node (node (lf 119307817394313) (lf 125356405981236) (lf 119307817394313) (lf 119307817394313)) (lf 139101174472861) (lf 1826911) (lf 3211535)) (node (node (lf 8265006124671624773784) (lf 16107044931) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 565315) (lf 66527500509225) (lf 3342663)) (node (lf 90673421238059478307602444) (lf 15906611405) (lf 2056439) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (lf 62126769446959) (lf 132506252353737) (lf 16712130743)) (node (node (lf 29138736029701) (lf 94569274638376) (lf 29138736029701) (lf 29138736029701)) (lf 31339638497305) (lf 136903762043033) (lf 70926889525345)) (node (node (lf 51131384569877) (lf 138550679928886) (lf 51131384569877) (lf 51131384569877)) (lf 69823216705583) (lf 123709890961569) (lf 3440925)) (node (node (lf 30239321546787) (lf 14362001487) (lf 30239321546787) (lf 30239321546787)) (lf 56630687899719) (lf 130307900350637) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 15436144742) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607917) (lf 121510599237781) (lf 16980599019)) (node (node (lf 47832447000599) (lf 138549740404776) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026805) (lf 16846135515) (lf 141304224751857)) (node (node (lf 10671579287) (lf 12885450816) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 61029942616103) (lf 3391789)) (node (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (lf 99135754527527676485861384) (lf 69826572574767) (lf 3457383))) (node (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (lf 12617949362) (lf 8191327264458147414166) (lf 1153060609606779068)) (node (node (lf 84626873552489231146975240) (lf 139649520484396) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115557187741) (lf 139103053766813) (lf 3285391)) (node (node (lf 35736342700049) (lf 1597519) (lf 35736342700049) (lf 35736342700049)) (lf 96718788228421268019740704) (lf 62129454243913) (lf 3522875)) (node (node (lf 32438747504683) (lf 138553766936676) (lf 32438747504683) (lf 32438747504683)) (lf 1925325) (lf 111225898279995991999184944) (lf 3375481))) (node (node (node (lf 82209907429036952849055752) (lf 100066027552796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1107989974220161174) (lf 53332287332425) (lf 9445881521099734106334)) (node (node (lf 972861642219094152) (lf 138550545711156) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905906333) (lf 53332690001951) (lf 3326223)) (node (node (lf 2885984291) (lf 16912449603) (lf 2885984291) (lf 2885984291)) (lf 1728707) (lf 16040960235) (lf 3457353)) (node (lf 1062952877965025420) (lf 909391) (lf 2056371) (lf 3473791)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13422362631) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62126769446957) (lf 8855378520966094717072) (lf 16577781975)) (node (node (lf 99516339658901) (lf 105564391079976) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023577) (lf 136903762026697) (lf 70926621089857)) (node (node (lf 121506840682645) (lf 13087752250) (lf 121506840682645) (lf 121506840682645)) (lf 106115691405495) (lf 9445746397716005126304) (lf 3227943)) (node (node (lf 56628540137507) (lf 16107044943) (lf 56628540137507) (lf 56628540137507)) (lf 127008023060679) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 16644104312) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607889) (lf 990910679573217428) (lf 17114816699)) (node (node (lf 84023517546408279781031942) (lf 102266124582956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33539064504349) (lf 53332555817045) (lf 141304224555201)) (node (node (lf 14966579351) (lf 13893107776) (lf 14966579351) (lf 14966579351)) (lf 1581121) (lf 1612345848116068390) (lf 3375413)) (node (node (lf 89464347790445215167578120) (lf 136353804124246) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 119310502109321) (lf 110620845065368920025317422) (lf 3457387))) (node (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (lf 12617949332) (lf 9076798001593970114710) (lf 70927023726687)) (node (node (lf 84628054252200188107210760) (lf 12080144436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100906021045) (lf 139103322218653) (lf 3391749)) (node (node (lf 106113677910173) (lf 14362001475) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744817) (lf 57731273269289) (lf 3440961)) (node (node (lf 58827831894059) (lf 138553901154406) (lf 58827831894059) (lf 58827831894059)) (lf 1053962173398220994) (lf 141303419363565) (lf 3539321))) (node (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 35737953558581) (lf 66526963769417) (lf 9445881518900173848766)) (node (node (lf 32437673631771) (lf 12214362166) (lf 32437673631771) (lf 32437673631771)) (lf 1564735) (lf 140202833862871) (lf 3211543)) (node (node (lf 29139809902627) (lf 13422420040) (lf 29139809902627) (lf 29139809902627)) (lf 55531042054213) (lf 62129722712165) (lf 3260747)) (node (lf 7449468967) (lf 1958095) (lf 991333) (lf 10201653272)))) (node (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 14698602707) (lf 13872528070709319761976)) (node (node (lf 98966516727957) (lf 11274936360) (lf 98966516727957) (lf 98966516727957)) (lf 1414164371881812010) (lf 123709622395033) (lf 141304359002353)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 106115691372703) (lf 59930162274341) (lf 3408169)) (node (node (lf 100617059377319) (lf 117661971955796) (lf 100617059377319) (lf 100617059377319)) (lf 1646665) (lf 139104127590573) (lf 3473761))) (node (node (node (lf 110512261177481) (lf 17046757502) (lf 110512261177481) (lf 110512261177481)) (lf 12282405043) (lf 1761367) (lf 2072701)) (node (node (lf 819742003801809030) (lf 116559775957036) (lf 819742003801809030) (lf 819742003801809030)) (lf 35738221977629) (lf 68725987057749) (lf 141303419248833)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 70922862583841) (lf 130857387475110) (lf 3424567)) (node (node (lf 97318121824393) (lf 126458870415456) (lf 97318121824393) (lf 97318121824393)) (lf 972888033719779464) (lf 140203907735727) (lf 3309935))) (node (node (node (lf 1433735) (lf 126454038577176) (lf 1433735) (lf 1433735)) (lf 1396149973103861798) (lf 66526426882133) (lf 1720445434923434046)) (node (node (lf 88520954929289) (lf 13893009460) (lf 88520954929289) (lf 88520954929289)) (lf 106115557138605) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 106113677861009) (lf 15301640259) (lf 106113677861009) (lf 106113677861009)) (lf 1153027620231151776) (lf 57731139051561) (lf 3547567)) (node (node (lf 102266259734699) (lf 139654083887216) (lf 102266259734699) (lf 102266259734699)) (lf 14027432133) (lf 1153054011731837136) (lf 3391869))) (node (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 123709622509781) (lf 70927023841377)) (node (node (lf 102815008792731) (lf 13893025846) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956091) (lf 53332690051153) (lf 3473689)) (node (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (lf 97926681115943859833552900) (lf 62129722662989) (lf 3375445)) (node (lf 11745452199) (lf 62128917192781) (lf 1024085) (lf 11275395112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279e13b827f108d 0x20244078281106d 0x27ae2f5824e93d3 0x24124f6c2170691) (w 0x10d24f7c90308ca 0x11944d049f18706 0x11a44be49f3933e 0x11dc4bd49f5935e)) (q (w 0x141a4fac9f508ca 0x142a4fbc4bb09d2 0x110a4fcc3ff098a 0x14d24fdc0b309de) (w 0xb7c12749fd8326 0x1b943ec873293ff 0x1ce2399c0550442 0x1cec1304a018fc2))) (q (q (w 0x1c36a86d29407 0x28162ba85248da7 0x1932503c2e313d5 0x13443254a0985c6) (w 0x1b2c3e687749417 0x1492506c0070792 0x1f843c04a0f8b26 0x284605282608f03)) (q (w 0x1b2a509c6dd0eb9 0x1b3600386cb8d9a 0x15436487db0dcd 0x3e407b8a15800e) (w 0x285e0898111009a 0x1f4450cc7d30ead 0x20644a680089437 0x28763f4873a929b)))) (q (q (q (w 0x288612f8a1f8ea6 0x9f41088193068e 0x1ea63f487a89447 0x214c512c03d0395) (w 0x28a604d8252944f 0x1f7a515c49b0c4d 0x28be3aa8a2d8fc2 0x1492518c6090c49)) (q (w 0x28940314a338b2e 0x70a51ac3250466 0x131c2834a37831a 0x15436a86ee9473) (w 0x95a377c7670dab 0x27412a4a3b8136 0x1b943ec86e0947b 0x1bea370c0550076))) (q (q (w 0x113239cc7390fc2 0x1fa43a94a3f8836 0x290e20e85f29483 0x1fb4522c7d30f0d) (w 0x29260d18540948f 0x1fb439fc7d30e7d 0x293626d86509497 0x2602527c41b08a1)) (q (w 0x1b743f94a518a7a 0x29560a2835094a7 0x110a52bc4ed0a0d 0x2fa52cc6df0f0a) (w 0x1f4c3e84a5b825e 0x297e31985f294bb 0x93a530c23f04dd 0x1f4c3f64a63847e))))) (q (q (q (q (w 0xa4c1a747ad8f5a 0x299e3f487e694cb 0x17a4534c49b0c51 0x29b607a82a094d7) (w 0x10dc537c64904ad 0x29ce0a6850694e3 0x1b743a24a758982 0x29de30686288e8b)) (q (w 0x10dc53cc5f104a5 0x29f6307862894f7 0x1d763ae8a530cc1 0xd3c520ca410fcd) (w 0x29fe16b824e94a7 0x290432f4a81847e 0x190e321824e9507 0x1f0a542c647049d))) (q (q (w 0x15bc29d4a8794ce 0x2a2e20d84529513 0x1f7e3ef87e10f35 0x1d6c3d0c7a30f41) (w 0xc145108348951b 0x2a3e30586249443 0x1932548c4d1086d 0x136c3274a938c5a)) (q (w 0x2a5e2498a90952b 0x188a54cc4d3086d 0x10a42934a9b8bd2 0x2a761b884388853) (w 0x188a54fc60b0c45 0x17ac1294aa18926 0x9c409a80c09547 0x8fc1294aa584da)))) (q (q (q (w 0x2aa62f58624954f 0x1f6c3b94aab84a6 0x2ab602a83c90dce 0x1cee39d87e90df1) (w 0x84445e4aaf81a6 0x183424186269563 0x26c2f582509567 0x2ade5338798956b)) (q (w 0xbe45114ab98cba 0x2af6520834c9577 0xd2255fc60f0c4d 0x1ef438c4ac19506) (w 0x24ec17188e28e33 0x1a9c4d44ac38c9e 0x23b2562c9a1135a 0x2b1e46a88ef0d66))) (q (q (w 0x2b2604d849901dd 0x2b2e4e68a771361 0x1cae38487bd0e55 0x22566c3830a45) (w 0x146a48bc9171016 0x26340314acf881e 0x12644d4498d9042 0x1acc3154ad18946)) (q (w 0x2b56358862a95a7 0x18aa56bc6af0c55 0x9041274ad98946 0x2b761c183be95b7) (w 0x226e44d87ff0011 0x149a56fc59f0a49 0x1f6c3944ae18706 0x92c50087548e53)))))) (q (q (q (q (q (w 0x20dc4b6800895c7 0x20cc4b4800892db 0x1cba572c23312d3 0x1f6c382472f8fc2) (w 0x150237bc6f70e0b 0x24c40044ae7872e 0x286c1a74931901e 0x2bae309845095d3)) (q (w 0xf041df83df0831 0x1b6636c879c95db 0xf7c1c54aef8a16 0x1932578c3c1077e) (w 0xb8c1274af38b36 0x2bde1b5852695eb 0x1e9a57cc5f711d9 0x22ec00447a78fc2))) (q (q (w 0x89403148bb9002 0x1c4636e871095f7 0x2bf61f883f30781 0x71a57fc5fb11cd) (w 0xc741354b01804e 0x2c1609580629607 0x9ca583c7a30fc5 0x2c0c18e8b098bd6)) (q (w 0xc6c0314b03833e 0xdac1b683be8637 0x3c2586c0091617 0x251a587c1610942) (w 0x2841294b1195aa 0x1fdc42880089627 0x9bc2f382a690a3 0x2c5e5708856962b)))) (q (q (q (w 0x2c66305860d0739 0x2bdc0044b1b8c52 0x2c7650d835095ef 0x114a46cc8d90011) (w 0xaaa58fc3970c2e 0x181c4d14b218c6e 0x181c4d44b238c0a 0x2c9e316864a964b)) (q (w 0x93a594c4a115a9 0x68c0e34b2b85d6 0xf941f1864a965b 0x146c0968162965f) (w 0xab412741638a26 0x2cce2ba8acc9663 0xbac59ac59b0ca5 0x2ce62c9852a966f))) (q (q (w 0x2cee30486a50c45 0x18aa386c7e10e19 0x167c2914b3d8d76 0x2d060148b1a967f) (w 0x2c8c470860311cd 0x2c9659288ec9687 0x23325a2c6051399 0x26aa5a3c2bd0582)) (q (w 0x23ba5a4c6070c02 0x2d364708b4b8bfe 0x225a7c2270391 0x1a7431148219042) (w 0x18a5a9c60916a3 0x181c42b4b55833e 0x1a3c25f850a96af 0xc8c192806296b3))))) (q (q (q (q (w 0xaf415788b6864b 0x2d763fd800896b7 0x17ec5afc5f911c1 0x2d8e26b864e96c3) (w 0x17ec46cc80511b1 0x21de43b8b5c96cb 0x1264410c9551041 0x136c173864e92ab)) (q (w 0x2d9e31883d696bb 0x17e44104b698c5e 0x20a44ae800896d7 0x2db604c80ea92bb) (w 0x9aa588cb111279 0x19825b7c19f064e 0x9ba3f3c6df0fce 0xb743274b718656))) (q (q (w 0x2dd6276866096e7 0x2c5218dc3190635 0x3fe12180ff0652 0x2c5626d841b086d) (w 0x23e40044b778132 0x24fc2c9894291f3 0x25464a8800896f3 0x24aa5bdc61504dd)) (q (w 0x2b8c1a84b7d8562 0x2e0634e864e96ff 0xf225c1c2ed049d 0x28412a4b858ee6) (w 0x2e263518a92970f 0x72a5c5c5ab0b99 0xc341304b8d8466 0x1e0e3e98782971f)))) (q (q (q (w 0x2e4610181fd0391 0x4ce09984b309f5 0x19e0348067069d 0x1a60b3805902d5) (w 0x59e2d5855113f9 0x193c2c4859916cd 0x101c2ea416b8ca6 0x13b433144b3843e)) (q (w 0xe5c22949fd8b56 0x8a40314b678176 0x1040e54b93846e 0x2e5e1cb853a972b) (w 0x18a297c52f0cbd 0xc141a44b99844e 0x2e7609d834a9737 0x14925cfc5b90a75))) (q (q (w 0xb8c3274ba18b1a 0x2e9620e843a9747 0x25436387d90de9 0x1dc0314095800e) (w 0xb3456d46f5825a 0x57c1188360974f 0x12c625881029753 0x10f23c2c7e90f09)) (q (w 0x2e925d5c4d10926 0x1aec3124ba5899a 0xc143458348975b 0x19341f18b68975f) (w 0xaf4510416b82d6 0x152c0c981b49443 0x7400f826296d3 0x2ece0c9825e9763))))))) (q (q (q (q (q (q (w 0x2b9a5dac60b15cd 0x10041d64ae78c2e 0x11dc30f4bb78aca 0x2eee50c86fc9773) (w 0x225dec7a30e01 0x97a4bac975107e 0x1dda5dfc1910616 0xd22367c3c90d9e)) (q (w 0x168432947778562 0x37e06f81c09783 0x271a5e1c62d12e9 0x80c2e14bc58982) (w 0x2f2601c80d8978f 0x12743114bcb88ea 0x2f260a38bc8979b 0x109a5e7c0bb04dd))) (q (q (w 0x179c3124bd186ee 0x2f56245862297a7 0x34a5e8c46f17a1 0x114a5ebc47302a6) (w 0x1abc5e34bd98176 0x179c312853b0a82 0x18925e3c62f0c5a 0xbb44464bdb8d66)) (q (w 0x2f7e0a2834a97bb 0x2f7a3bac7750791 0x10042854bdf8566 0x2f8e50c876c97c3) (w 0x10040a983af069e 0x286650c872097cb 0x271a5f3c1bd069e 0x1abc3124be98d62)))) (q (q (q (w 0x2fb60468bc897d7 0x6f2390c7d30e41 0x179c5ed4bef9432 0x2c7658e861e97e3) (w 0x9b25f9c699029a 0x2e0c5894bf58346 0x2fde01581c49707 0x1543bd87d90dc9)) (q (w 0x2aec4ec4bf98812 0x2ff6358862297f7 0x2fca36dc6db0e45 0x2fec488472388e2) (w 0x1d5c39f8bb297f7 0x1b7c0578a0297ff 0x280e1768a3c8dbf 0x14ca600c09b04a1))) (q (q (w 0x1ce406c4c03871e 0x61c14787398496 0x1b9e3738054980b 0x1c0a603c28b1291) (w 0x45404f46dd8dba 0x1bf63e986fc8e07 0x2f22380cb070e01 0x10c42934b0788f2)) (q (w 0x8b411180629793 0x302e1c785369813 0x2bc1304c0d8aae 0x30460c681ba981f) (w 0x189a609c5e71759 0x29c50a4c158912 0xac6084c178156 0x18aa60cc3c10a86))))) (q (q (q (q (w 0x287c6074c1b893a 0x9fc17c8347183b 0x128c02083be983f 0x308e3ce850a9843) (w 0x100430f8aef0fa1 0x17c421c47d18d2a 0x17c412a4aef84a6 0x9bc1008b04984b)) (q (w 0x100c1d64b0584e2 0x30a626d8436984f 0x2762615c60d0c45 0x183c5fd4c2d8c16) (w 0x2eec1a84bfb8c16 0xb4c12a4c2f81ae 0x287c1a54c318482 0x70a61acc0f1867))) (q (q (w 0x1de41e44c37840e 0x30e630586288ef3 0x189261dc73b01ad 0x18345274c3d8c1e) (w 0x115420f84fa949f 0x1664325441f88a6 0x1b6636c8786987f 0x51c22187878a0e)) (q (w 0x16f429d4c41815e 0x1f3437146118c22 0x2941c684448dc7 0x1d8e3e687629887) (w 0x1b1e3ec86c7000d 0x1102622c67f0cc1 0x139c2284c4789d2 0x202c0314c49814a)))) (q (q (q (w 0x31362de866e9897 0x1142627c3710a45 0xf342704c51814a 0x256400444e189ca) (w 0x256601280bb09cb 0x178a629c2030385 0x28d262ac3f707e2 0x179c33a4a358646)) (q (w 0xcc403146758cee 0x8c457d432f865e 0x22742aa89808663 0xdac1b683ba8cef) (w 0x159c2a988a895f7 0x5fc45346778cee 0xc740314c578316 0x185c5cb431d863e))) (q (q (w 0x31662d2853a972f 0x15362a685611301 0xf5a5c6c0411719 0x178c2f283e70ade) (w 0x31760cf826c98b7 0x9bc13680b916a9 0x25964b2800896ab 0x149a47cc80911f1)) (q (w 0xf440044c5f86e2 0xe2e1b5838a87a3 0x248257dcafb18b5 0x316e491892d09da) (w 0x117e238845f135d 0x150a238c1871189 0x1ef43754c618b4a 0x185c1cb84548dd7)))))) (q (q (q (q (q (w 0x31960c6825e98c7 0x113e22785e908a9 0xcd602d80590669 0x272a22ac103054d) (w 0x7741524c67830e 0x31a612182d90c72 0x19ca48ec91d1895 0x9ba257c4af095a)) (q (w 0x1f3a625c61b017a 0x1f6c3dc4c6b94ce 0xf261e485b70ee6 0x3f400386cb0e0d) (w 0x1dce31c82a48d97 0x1d3a3a4c7e90e91 0x139c33c474f8ebe 0xdde1bb83aa8f73))) (q (q (w 0x1a3f4c0810235 0x169433c46c98d92 0x1bae37580548cf3 0x22636c0af0885) (w 0x9452d496192c2 0x4ce1fa813294b7 0x17121cdc36d0735 0xdb41cc45c587ee)) (q (w 0xe761b6839c8733 0x170a27cc3f509f1 0xdac1c445c387ee 0x13ee1fa84fa8713) (w 0x6aa22fc45f13e5 0x9c0d341ab804e 0xfde1fb85c0834f 0x2fa0d4c0270351)))) (q (q (q (w 0x9406140bf804a 0x30601280c08187 0x105220cc3f10831 0xfc420b441587e2) (w 0x116011804487e3 0x11a021c0230085 0xdac1c340478046 0x105e1b68b18870f)) (q (w 0x29821fac3f50de9 0x1ae460d45c18c1e 0x2d600e80b48deb 0x102a05bc01d016d) (w 0x841c8440b87d2 0xe4e01083928723 0xea1cac0210729 0xd9c1bf403b8036))) (q (q (w 0x13ce1f684f286ff 0x16da27ac3ed09e9 0xd9c1be45b787de 0x10261f4840886fb) (w 0x6720cdc01f0335 0x1040e3419d803e 0x29861218b6e93e7 0x27f258cc36d1681)) (q (w 0x1a6c25949fd8d12 0x2d062308c6c8967 0x2bc2370c01b0dc1 0xac455d4af19616) (w 0x2c2e1b68b1a9577 0x1f420b5c36b02d5 0x11bc5f647d18ac2 0xf261f783c89637))))) (q (q (q (q (w 0x2fea5b7c01d182d 0x315457d4bed8c12 0x285e15d8a1695f7 0x19ac2b785d70b85) (w 0x1e368800697f7 0x15200bc6d7002d 0x1b9402a46d18dd2 0x15637680548daf)) (q (w 0x1ba372c6f300dd 0x1c4c094406f8de2 0x5ce38a81728253 0x15b2374c7b50ad9) (w 0x1f243b7456d8f6e 0x1bc63e487ae8ddb 0x1ba379c7c90f8d 0x1f242b6406f8f92))) (q (q (w 0x1c4e3d187708adb 0x1b9238ac7a30f15 0x1f843a546e58f46 0x5e3f080168e97) (w 0x1ba20b9c7e102e5 0x1f4c3b646e98fc2 0x1cc63af87308edb 0x4a2393c75f0e4d)) (q (w 0x1f6436b41298ebe 0x1b263ed86c88daf 0x1d923afc7db1709 0x1f3438b47658f9a) (w 0x1dbe3de87ba8e2f 0x152003c797000d 0x1d4438540558f2e 0x1c6e3a8871a8e17)))) (q (q (q (w 0x221b5c36b0011 0xdbc00443cb8796 0xf4e1e9800886df 0x221b2c3650011) (w 0x2044004436d86da 0x1dc64a780088ea3 0xf5a004c9710011 0xda41c843d7902a)) (q (w 0xe4e1b483928723 0xe421cac3690729 0xfac1c9439187d6 0xe561f583948727) (w 0xe6a3c5c81d12a1 0xfcc1cc439b87e6 0xe761f9839c8733 0x2fea20bc3f3082d))) (q (q (w 0x204c1b24797840a 0xdb6014836c86cb 0x1dc23a8c0190ea1 0x20741eb47719036) (w 0x1e8e416896087af 0x13923d7c82f12c9 0x20ec00444e5904a 0x1ed61f98b188013)) (q (w 0x1f421f9c3f31615 0x9dc51047b788ee 0x1ef61588bec8f77 0x18a3e3c6191491) (w 0xdac21d47c98f16 0x21a40c388828f9b 0x90c1958b208fa3 0x114430b839a8fa7)))))))) (q (q (q (q (q (q (q (w 0x11ec42847d9889e 0x11b4272447b92ba 0x15e4556446d90a2 0x209c50a4579841e) (w 0x10da3edc95b1322 0x226450a47e18bda 0xb8c1284811913e 0x206e0c8825e902b)) (q (w 0x20760c781750365 0x2ed24a7c1830379 0x258612f8951831a 0x193c4b2c5e70c4d) (w 0xb8c510c6b312e3 0x2c665f8864e9617 0x2ff2590c2e30d66 0x1abc3114b858c16))) (q (q (w 0x21825fdc60b17db 0x2fec0a6850b0802 0x217c5c2885b0982 0x1d6c50e87a11766) (w 0x84417c83490ea6 0x305e422884b10a6 0x2dbc62ac18f04bd 0x252c4bb8c6d9036)) (q (w 0x36401680390066 0x1d5c50e86fd01a6 0x362637c34b0ea6 0xe41a88c719776) (w 0xbe445b89190422 0x2340a28c6f98de 0x219460b886298e7 0x73c14f4c1798e6)))) (q (q (q (w 0x305c44d4c7596de 0xacc16188b6982f 0xe1a60bcc1718ef 0x149c2928c7987ca) (w 0x6f40c1888318f7 0x22145fd88870aca 0x1d5c50e87211766 0xbe401c83490ea6)) (q (w 0x21e444582110562 0x21c4444884110d2 0x2dba60bcc1710d6 0x142c21383e906ce) (w 0x26ca63ec08d0982 0x1f6a63fc60b0c1a 0x2ac0538c7d17fa 0x206c62a80af18fe))) (q (q (w 0x1e043a98a1d1576 0x34c3ad87a10eaa 0x1bf406c8033005a 0x23410883510eae) (w 0x206c5b747db828a 0x1f6c62a891b122a 0xcc0168753143a 0x1d5c37e80d301b2)) (q (w 0x2340a2821106a2 0x24ac62a8c74922b 0x287448a896f1336 0xb406987530e92) (w 0x1d5c37e80d90066 0x514046821106a2 0x24b43068b50922b 0xbe4182892b1242))))) (q (q (q (q (w 0x1bf406980af122a 0x51410883510eae 0x2c7a48ac96d011a 0x230446380a506de) (w 0x1bf46078bb301a6 0x2f7c3a98757143a 0x51448a88b705f2 0x15ac5564915811a)) (q (w 0x13c4275865f080e 0x219c2858507053e 0x1a74260814d13f2 0x2fec311885b10c2) (w 0x206c42f860b170a 0x1d2453387a11766 0xd243a9875b143a 0x2154431821105f2))) (q (q (w 0x2194425884f0fea 0x229248ac915108a 0x246e08984c117fa 0x13448d4b518096) (w 0x1b840ca825e9237 0x18345a8891b18ea 0x34c06c88a30156 0x1d2438686fd181e)) (q (w 0x1d4c3aa8757143a 0xbe45ef808d028a 0x226442188af115a 0x24544478895113e) (w 0x25844424195873e 0x28746078bb310fe 0x84417c83490ea6 0x21c4444884110d2)))) (q (q (q (w 0x65660b819510d6 0x31dc43582b110e1 0x9f413f8842922b 0x25f463f8bfc9237) (w 0x2b9a5a8c985130e 0x1ac44d789bf18ca 0x11842398c7f0c46 0x26e44b089d6982f)) (q (w 0x278a60bc461182e 0x315627384f70cc2 0x1a840528b8f13c5 0xe5c62a8515089e) (w 0x27844db89c313aa 0xbe455d8b51182e 0x2874239846108ea 0x5141a8875314ce))) (q (q (w 0x18345fe4abb8422 0x24ac490892316a3 0x11842398abb1252 0x214c4b08858982f) (w 0x2e1442d846f08b6 0x1d4c50e8bb310be 0x212c43182f90692 0x305e1088c1710ca)) (q (w 0x11cc4608b511185 0x232c466884508c2 0x85c2ea4c17982e 0x228c5a888a498ab) (w 0x22bc456846108e6 0x305e48d8c171086 0x11cc43f8b511101 0x2224420888b08c2)))))) (q (q (q (q (q (w 0x245448d8195182e 0x305e1b78450832b 0x2414260850709ce 0x240c30686230d62) (w 0x14544824c65814a 0x1ef433084e709da 0x130452b4c758c46 0x1ac434e89051222)) (q (w 0x31d417f87bc98ef 0x34c6328c770c46 0x1bf43a98a67011a 0xd443ad87a10eae) (w 0x31961498211028a 0x11cc4818b511209 0x23cc4378c6508c2 0x243448788931092))) (q (q (w 0x208448a8195116a 0xfac3778394832b 0x179c3068ac28ddf 0x63c0ba81b89587) (w 0x2d4656186228373 0x308e20086fd1845 0x31962608147160e 0x1abc499893d1286)) (q (w 0x31d604686b30d62 0x64c31386091859 0x2bc50e8b8f04c6 0x236c1718970985b) (w 0x1be406a80391266 0x31d45a880af185a 0x1c542224c2d811a 0x2bc640c74318fb)))) (q (q (q (w 0x26e41868bb3071e 0x182c30689e513ae 0x31944ee4c838c12 0x189c35e86bb138a) (w 0x30b44c389471906 0x2c2c4694c2d811a 0x222a642c9131256 0x30b443688731616)) (q (w 0xde42134c2d990a 0x63c083814316de 0x97c40d82a101b2 0x1d143a786dd0f02) (w 0x139c33087f30fd6 0x23401c80a50fb2 0x1cec5c74107861a 0x41c4db414381aa))) (q (q (w 0x17b45e18143015e 0xe44cc896b0c9e 0x276a083c08d130a 0x1adc35a89c318ca) (w 0x23b404682e3020e 0x26144f089291112 0x2502083cc2d128a 0x28745d9825f12a2)) (q (w 0x30b618680d90df2 0x31b2632c18f16dd 0x321e019802d143a 0x142c1b883f90785) (w 0xf0e3bf8799084e 0xf0c50e8c87171d 0x24ea1e1c30d0056 0xf0c0a18c2d015e))))) (q (q (q (q (w 0x24f404684c1028e 0x24bc49a88731292 0x1dfe35986b10d3a 0x2bc616ca771371) (w 0x13040a383c30286 0x1aa435e89e5138a 0x25bc4cd8947011a 0x3214315877f1116)) (q (w 0x19845258bb28eff 0x114458f84e713aa 0x322605280af136e 0x3e40e881cf1429) (w 0xa8414f80d30242 0x1cf43a1874b177a 0x50c5c7802d0066 0x179c5e1830d1912))) (q (q (w 0x20d44b5864f0bda 0x12c50b40f99332 0x206c090c113031e 0x1bec50e870d04be) (w 0xf0c06c41cf8df2 0xc342608147039e 0x1a8c35b89e31386 0x23b4171808d01f2)) (q (w 0x20d44cc89291112 0x1dfc4a2896b13c2 0x288444540f9820e 0xab464282bb10e6) (w 0x24a415d8888820f 0x2c2c4314107820e 0xf0e4328847109a 0x22e207cc10701f1)))) (q (q (q (w 0x232c46688b31616 0x22bc58588ac820f 0x26e23bfc891112e 0x24f241acb511856) (w 0x2712510c6b30d62 0x20d451089470d7a 0x3e4230847312da 0x2c2c47a40f98506)) (q (w 0x3e4468890d121e 0x6541e181070efe 0x12ac36540f99042 0xa7c150866103a2) (w 0x142425b84f4820f 0x1b3420187930a16 0x41c40e80ab16de 0x35c04380910156))) (q (q (w 0x1224440815318de 0x1e84607881b10fe 0x1d2453386fd0e42 0x1d4c3ab875b143a) (w 0x21e417c80390692 0x21c43fc887b10ea 0x2454141845918e6 0xbe464341958422)) (q (w 0x2bc4908957131e 0x1d5c37e80d901a6 0x2340a283510ea6 0x307a1e1c2110506) (w 0x21c4440887f02a6 0x65424e848b0786 0x656108891508b2 0x1bf406c8c8701a5))))))) (q (q (q (q (q (q (w 0x5141a487530eae 0x24a444482f9011a 0x8440ca896b1332 0x6561418459122a) (w 0x285a1e1cac30c49 0xe8c0dc84f5977e 0x44c213850b0096 0x1c343c086db0f3a)) (q (w 0x1bec37f86fd143a 0x24cc01c8b070df2 0xa0c406892f126a 0xe8e0a384c1011a) (w 0x2d0417b84e70ce5 0x182450e8785181e 0x3545e189490df2 0xa0c49980390286))) (q (q (w 0xe40a1477f815e 0x193c17188db11e2 0x1dfc31285e70c12 0xa0c22c83c3015e) (w 0x12c27a4143811a 0x1c3436d81130372 0x1be437d86ff143a 0xa0c2608147160e)) (q (w 0x18920dcc039011a 0x11640a189871906 0x15940dc41438506 0x1af435d89c513ba) (w 0x20e44b7899b128e 0x11640a18c75130e 0xb8c58c41438506 0x24ac59088d28373)))) (q (q (q (w 0x6e443944f59226 0x182433941b990da 0x73c5e1894905ee 0x310406984e709da) (w 0x24d449e84c1028e 0x234141880d125e 0x13b4620477f815e 0x239447884c10f27)) (q (w 0x179c304864f05c6 0x12741e1877f0c4a 0x13d422c81b90286 0xc2c09082628787) (w 0x1bec0e78a1d0e1a 0x51c05780d30df2 0x122c4e289b90982 0x266c0468143093a))) (q (q (w 0x1164445883912de 0x24ea090c4f50506 0xe8c4a4848b0f26 0x288434e88730982) (w 0x116409083c30d66 0x1acc0dc412189ea 0x48415d88731116 0x644632412189ea)) (q (w 0x654090896c8287 0x74c1e441219042 0x6e614f865f09d6 0x6e44338bc31899) (w 0xfec20084e710c2 0x13040a6850b0a0e 0x217c17c82bb109e 0x299c630865e8373))))) (q (q (q (q (w 0x21842c9885c839f 0x1b940f384050306 0xc2e2ba80370096 0xde40188181002d) (w 0xc2a00bc093009a 0x5c36686d10292 0x63c0e78bc30c96 0x97c05980b1031a)) (q (w 0x122442c839904c2 0x116442981b910b6 0x299c42a87f5109e 0x1d6c3d087550e5e) (w 0x217c30587491036 0xd243a98a1d1766 0x5e17c82bb0422 0x1b4450b80930d99))) (q (q (w 0x19bc2de8861080e 0x2c40c788671786 0x98412f84e709da 0x5344fd850b0a0e) (w 0x122c42d88590982 0x213c22c8017093a 0x1c343c288550fea 0x206c3ad87a10eaa)) (q (w 0x28745d9885f0c16 0xaec10883490ea6 0x13ac556401785f2 0x141c0e98407024e) (w 0x2e3c14f89f90a16 0x219c43084c1029a 0x1ac434e86af10b6 0x1d243d0881b002e)))) (q (q (q (w 0xd243a9875b143a 0x1164108891b05f2 0xaec42a87f5109e 0x5c590884c802f) (w 0x212c423884110c6 0x3e4410812110ca 0x1b1c0ea829e802f 0x19cc3b082f70dae)) (q (w 0x1ef45e1891106fa 0x139c27683dd0c06 0x142c2838113084e 0x130463b80a9015a) (w 0x127424589051206 0xb401c803311f6 0x1bf43d080d901a6 0x1d6c3a4870d0f02))) (q (q (w 0xd443a987550eae 0x11641498211028a 0x23447e880711ee 0x2c8447a40938576) (w 0x2124479886f0126 0x5c468890d121e 0x2f5a00bc0f91042 0x230c46086fd015e)) (q (w 0x2f7c24e848b0eae 0x116448a82f918e6 0xa0c435808d116e 0x24c59088b88127) (w 0x23344598845116a 0x3e441080171196 0x142c1d28426802f 0x122444e88a50982)))))) (q (q (q (q (q (w 0x303c06c88a30916 0x28743c086fd0f42 0x1d4c3aa87570eb6 0x246c17c814517be) (w 0x24e421808d08b2 0x22b40498b21112d 0x22544498869115e 0x208407c80171122)) (q (w 0xe423c8bb6802f 0x3e663f86228127 0x4864ad899118d9 0x109c1f4836718d9) (w 0xcc09084c10a16 0x23406c80d3005a 0x26bc4b089be8243 0x1ac44a6812108e6))) (q (q (w 0x1d6c3d087550f02 0x1d4c50e8c0f1766 0x2f7c3ab86fd1796 0x6e6046814505f2) (w 0x34c016803318d9 0x25844c341cf81b2 0x3e40dc89b913ae 0x1bf46078bb31796)) (q (w 0x2f7c3a98757143a 0xbe448d808d028a 0x25b4428891710ee 0x12744a640f99042) (w 0x2345e584590242 0x28743c086fd0f42 0x1d4c3aa87570eb6 0x21dc17c814517be)))) (q (q (q (w 0x6e624588788243 0x21444108121122d 0x3e648d80f912da 0xc341418c6d171d) (w 0x11cc6118b1a8243 0x1f6a0eac1470982 0x1fdc17c81951576 0x2454400880b0ff6)) (q (w 0x246c12c8821002e 0x6561088776802f 0x2eca15dc2ed12e1 0x1d4c474830b943a) (w 0xbe431383490c16 0x22cc46982110562 0x46a15dc91b0576 0x1d4c040874914da))) (q (q (w 0x54c23c834918de 0x26844bc82110562 0x1d521d1c2f9117e 0xac41a482a10e96) (w 0xdb422943c38422 0x1cbc02481e68793 0xd2407a8755023a 0xf7610882b10786)) (q (w 0x31ba1e4c36f0791 0xf0c0a980f50fd2 0x23044d784750562 0x29463f83c912f6) (w 0xbb45c78c0f1766 0x86c1a743c985f2 0x230c46484f582a6 0x15d42ea46c7832a))))) (q (q (q (q (w 0x194410884010aca 0x233c4e3898913be 0xbb41d183c91786 0x1d643798753143a) (w 0x13ca1e4c2f90d8e 0xcc0a7806f080e 0x1dbc37587910b6e 0x3f402487090e0a)) (q (w 0x3d425581d3023a 0x84415883c3053e 0x231a037c3ef020a 0x64403788c1176a) (w 0x198405380ab031a 0x2e3c5d8825f0cbe 0x3d617c8bb3181e 0x46c52d8133089d))) (q (q (w 0x11cc1cb81cf0102 0x26744ec897302a6 0x3d44d689bb138e 0x1bf46078bb30792) (w 0x1d6450e874914ce 0xbe436387530eae 0x142a08dc2ed04b2 0x10045e583af0846)) (q (w 0x47623980390aca 0x303c12f89511241 0x59c492811d1232 0x1ea437e876d0f42) (w 0x1d4c3ab875b143a 0x8440a98305069e 0x247c491892d124e 0x2ed446d4133916e)))) (q (q (q (w 0x238c474818d039f 0x307c511825f023a 0x287437e876d0f42 0x1d6c10882b102a6) (w 0x239447587530eae 0x46c36388b311c2 0x1a74357813305f2 0x46e48d82bb0d62)) (q (w 0x1fc07e86f70169 0xf0c09384ed09d6 0x2d64338b8f0cc2 0x2e1442d8a9f0d3a) (w 0x28745338bb310be 0xac417c83490ea6 0x414422884b0422 0x31fc2a0882e8267))) (q (q (w 0x1d4c50e8c0f1766 0x84415882f90692 0x9c01488011016 0x46e48d81330236) (w 0x299c32f806f0cc1 0x6543a987590e92 0xaee2d2853c8267 0xdb42a043c98cbe)) (q (w 0x6340c88133118e 0x2ec412f80a70156 0xbe46078bb3171e 0x1d4c0ca88ba8267) (w 0x179c5e18133143a 0x1ba099c2f90c9e 0x197c33080a70156 0x2ecc6078b8f1762))))))))) (q (q (q (q (q (q (q (q (w 0x2622037c2f91036 0x277c2458153023a 0x108e4d689bb138e 0x23243b7c1530239) (w 0x1bc45e83a31186 0x1e84607842301ea 0x1d2453386fd0eda 0x1d5c3ac875b143a)) (q (w 0x1a7435786c70ea6 0x1be17c81330d62 0x54c08e8beb11d5 0x122c24488db11ca) (w 0x303c5d988e318fe 0x287437e876d0f42 0x6543a987570eb6 0x1bc17688b311c2))) (q (q (w 0x1be17c811b1236 0x1fc0928181020d 0x15d41e18b8f07ba 0x41432786531786) (w 0x299c3a48a1d0562 0x3d617c81950ea6 0x1ac434e80b510b5 0x1d4c50e8a6701ea)) (q (w 0x213c3fa819505da 0xbe40378845108e 0x5c48b81051236 0x1c39681da802f) (w 0x14c0c7856b000f 0x97c14f865f014e 0x1d245338b8f0242 0xacc5ef8753143a)))) (q (q (q (w 0x254c4c5887d135a 0x2572029c2f9103e 0xfe40a984e70a2e 0x1fb42ea834f0cc2) (w 0x287439f86f30ea6 0x1842e1406f8e82 0x122422b854509f6 0x29427287af031a)) (q (w 0x2e3c6078bb304be 0x86c2ad806f06da 0x188c17c89690f46 0x2f0c2ba859b0b3e) (w 0x179c316862f0c62 0x246c32786530bda 0x139c1c6844e80df 0x299c3b68661176e))) (q (q (w 0x1d4c3ab803908f2 0x86c5da834f12f2 0x269c4cf89a502a6 0x305c4d740b59342) (w 0x3d663f86b11052 0xe3401c855f06ed 0x272c5da844f1306 0xdba08dc9b513a6)) (q (w 0x4ce22784510052 0x12cc0c0c3ff1559 0x255c4d8855b0baa 0x46c10d85a90266) (w 0xfbc63f85750b3e 0x14f44d9411b88e6 0x19442f684510267 0x139c07a84eb0236))))) (q (q (q (q (w 0x1bcc32f86610b4a 0x1d5c3ac8a670eda 0x3d663f86af0ea6 0x198421384a909e5) (w 0x1da43b58a670f02 0x1bbc1bc87950756 0x53c06381210dd6 0xd3c01c84750aca)) (q (w 0x27045da821b12fa 0x256c4c889af137e 0x2ac5d88bb3181e 0x97c0c8818d171e) (w 0x1bb41d540c785f2 0x260c06c83790dfe 0x274c0a18bb50122 0x1bbc4cb8967136a))) (q (q (w 0x86410d81b1035e 0x31c0a98473069e 0x6340c880b501ea 0x97c5d880a50156) (w 0x303c35786b1171e 0x306205ac2f91766 0x16944c483f9072e 0x156c2e7811d0baa)) (q (w 0x1c843b686f30f42 0x1d643ad89d10dfa 0xd3c2ba859f0eae 0x2f0c0a9821b0ca2) (w 0x26ec4e389d913be 0x2ecc63f80b5135a 0x1a7435882f9181e 0x13d44d340b58d5e)))) (q (q (q (w 0xdf421340c79342 0xe406680c90ab6 0x63c0b781b3036a 0x12ac15181db0002) (w 0xeba000c3c50952 0xe42b2837307fa 0x118405784450726 0x1d9c00084f30ef2)) (q (w 0x1b543b0872d0f2a 0x53c36b80550dd6 0x16ac2d4834f027e 0x256c4e0821b0b5e) (w 0x61f782f9104e 0x54c1a7821b12d1 0xbe432f86610002 0x271c27a89de8003))) (q (q (w 0x1d4c3f680c70002 0x1e0436d86ed0e2a 0x1d0c50e873f0e96 0x2d417c873d0e82) (w 0x1a7435882ef03c6 0x14f44e940018d5e 0x29442458132816b 0x197c2d280b5023a)) (q (w 0x299c37e876d0f42 0x6343a987570eb6 0x303c5d9842304be 0x1d5c3b686fd1042) (w 0x86c1a7875b0f42 0x25740a982f912d2 0x86c1a78753143a 0x18844ae815312d2)))))) (q (q (q (q (q (w 0x1a7435882f90002 0xbbc48d806f0d5e 0xc41bc83ae8003 0x214205ac5650802) (w 0x5c07c89170002 0x1543df85b68003 0x197c15181f50ad6 0x86c2b28be4802f)) (q (w 0x14409040c98072 0x1465c780a7020e 0x76a000c0010011 0x15ac25580fd0e56) (w 0x29c0558191031e 0xa7c15086610cbe 0x1d245338b8f04be 0x26b40638753143a))) (q (q (w 0x1ac434e86af0c0e 0xabc08282ef00de 0x246c42881e305f2 0x31e2448bfa80df) (w 0x54c10d8881110e 0xd2c1a4887f110a 0x1d546078bb317be 0xbe439b8a01143a)) (q (w 0x1a7454789a4819b 0x61450e80531766 0x22c5ef824b0ea6 0x1bc066860710fa) (w 0xabc48d81e310a2 0x31c464405385f2 0x231c0a9821b1186 0x6541a583491182)))) (q (q (q (w 0x28743aa8c0f1766 0x1be17c87371402 0x26944d6869d151d 0x22c0478bb300a2) (w 0x92c50e874914ce 0x22fc0ca817f0ea6 0x181c40f89531316 0xbe40298b5700de)) (q (w 0x2d2448b891b055e 0x197a000c96d0002 0x6442d7825f1496 0x14e2448a9e80a3) (w 0x1be4988b2111b1 0x31e359869d1291 0x1892066c6071271 0x181c41040f58c1a))) (q (q (w 0x6000806f01f3 0x1be01c85650379 0x41e27584f11559 0x1c240ed80fd0545) (w 0x46e02a86eb0e5a 0x25b2099c2e51669 0x183460a40018002 0x5be07a89b8827f)) (q (w 0xe4a0c2c76d0f89 0x220d9c6d10eca 0x16ac32f40018002 0xa8e245862883eb) (w 0x14ec1b8838d0751 0x174c2ba85a50a46 0xdde37686f30baa 0x2f1c1bcc36f0be5))))) (q (q (q (q (w 0x17ca1c9c23f0c1e 0x18a41c984490c86 0x1f2c3d0850a8727 0x100c1fd81068747) (w 0xf1652081f48787 0x173a1eec2ff0692 0x1de21fec5750b4a 0x1102211c4b7097a)) (q (w 0x13ce32e8449948e 0x13d629d8203034d 0x150228bc39715ce 0x80c2e14545831a) (w 0x240a321c53b0a82 0x23ec28b86c796ea 0x1e840fa811d1212 0x1d6c53386fd0eda))) (q (q (w 0xbfc1a787530eae 0x1ac4482891102a6 0x476149821b0d3a 0x9c0d283d30b85) (w 0x6961cb8ae70a76 0x239447882ff0191 0x14941b8864714c6 0x6944a684750a4e)) (q (w 0xa4c357869d0d62 0xccc102853e834b 0x9c413680bd0896 0x1d5c39081b5031a) (w 0xbfc2ad8629069e 0x26244bf823f02a6 0xa4c10d88db12fa 0x11d60a9895c8897)))) (q (q (q (w 0x1cae14986b1069e 0x1cac17f876f138d 0x2ef438987a10eb2 0x15940de87250db6) (w 0x86c34e86b10072 0xa8c225472d8526 0x1a7435886b30e5a 0x2cac45e444b834a)) (q (w 0x236c4bf823f0306 0x23426084268e5b 0x1bf4149876e8e6f 0x1d6c3d087570eda) (w 0x60c59588c28e97 0x1d8647289bd047e 0xbfc1568a6311e1 0xa4c34e872b06a2))) (q (q (w 0x1d2c151872c8edf 0x112c3b081530ede 0x69610d86b1034a 0xbfc32f8a410e55) (w 0x26044c4844b8b56 0x23a2396c21b0d3a 0x86c34e88f10896 0x271c0fa89be8897)) (q (w 0x1cac3a9874b14ce 0x1dde10d869d0d62 0xbfc4e381d51119 0x1ac453182ed0eee) (w 0x75622582930d3a 0x23412882ed1109 0x1dde4df8bd70102 0x2040468bdd04a1))))))) (q (q (q (q (q (q (w 0x1ddc0fa89c717ae 0x6d40c68271014a 0x1d5c53386fd0e42 0x1a74358872b0ea6) (w 0x112c11f82930436 0x754151872c8897 0x129c31441a5834a 0x13b43ae872a83ab)) (q (w 0x239447888e305fe 0x2b02396c69d0d62 0x148c1d8853b0b4a 0x109a3bbc2ad0c8e) (w 0x1ddc446808d178a 0x191c176852306e2 0x1cac3aa878114c6 0x1ac431484590526))) (q (q (w 0xde23bbc72d0d3a 0x1ddc17f8bc3107e 0x8fc34e86b103aa 0x63455241d58e5a) (w 0x26c43bbc55b036a 0x14fa3bfc23f104a 0x6d40c682711886 0x197c4de85a50ab6)) (q (w 0x1ddc4e8479196ea 0x1c843bf8791107e 0x1d4c3ab878514ce 0x116411f82930e56) (w 0x1cb434e86b10c52 0xab412847778436 0x1d645eb83510102 0x6d439286db177a)))) (q (q (q (w 0x6340a9855b0db7 0x9b44e389d1014a 0x1ddc17b82ff0b82 0xa4c34e86b103aa) (w 0x86c0d2872d047e 0x26c40c188c083ab 0x27440c188ce8eef 0x9bc17b877716ea)) (q (w 0x299c37e8bd7014a 0x54c3b787530eae 0x191c04085250ec2 0x1d865318b2b04a6) (w 0xa4c34e86b103aa 0x86c0d2872d047e 0x26cc5ba89d883ab 0x1d4c2a88a67137e))) (q (q (w 0x1a74358872b0896 0x154436d444b8436 0x2764052818d02a6 0xbfc2e0826d138e) (w 0x1a74358844b05ee 0x86c396823f0526 0x1b6e10081a88897 0x8fc0ea87610895)) (q (w 0x1ac408e81a50e5a 0x2144149821b0d3a 0xbfc52981f4823b 0x2424482891102a6) (w 0xa4c08e860b0c1e 0x1a7435888510436 0x203c49b8392823b 0x696359860f047e))))) (q (q (q (q (w 0xbb41b8873710e5 0x9bc3cb86510a46 0xe340528bc70a76 0x1e0438a84410886) (w 0x1acc49b87eb0fe2 0x13b411f84730c1e 0x149a0eac0c71442 0x19742d2853b0762)) (q (w 0x1ac431484a703aa 0x1acc49d84ed0c1e 0x24fa0eac0c71442 0x6940ea83938c06) (w 0x1e843e541a58d66 0x13041d185d283ab 0x22e44398213028e 0x10045318b2b05da))) (q (q (w 0x11cc30782a31266 0x16ac2a8823f1442 0xe8e06386b31282 0x2f605e84fb0899) (w 0x9bc1d8c6db04e1 0x1fc438a8443014a 0xe8c49d84ed0cba 0x8fc0d289410b56)) (q (w 0x31c563860f08e6 0x214408e88f51442 0x298a063c6b30002 0x1d2c1a8811d855a) (w 0x86c30782a31232 0x244c49181530526 0x1be20d2c6b30d62 0x1e8428343a38f0a)))) (q (q (q (w 0xd44438875b0982 0x316c53182ad05da 0xa4c0a98473034a 0x244c46989230436) (w 0x442880c711e6 0x25a434e86b10d66 0x18345ea40c78d5e 0x112e53188d8834b)) (q (w 0x1cae0a981451101 0x9b413881350181 0x20405280d48e5b 0x6ec0c6825304e2) (w 0xbfc5ba40d5847e 0x1d2e61e88f88e6f 0x1b42000c0c70002 0x2dfa063c3070612))) (q (q (w 0x299c331476182fe 0x2f4229476f8ea6 0x11c60bf8470817b 0x1dfe304860f1221) (w 0x9d23c8c59b12d1 0x23c9c18d014a 0xbb432740018c0e 0x1e5e17f8bde8f2b)) (q (w 0x1b52000c0011041 0x19423dec779015a 0x173a3dfc62f0b1a 0x16411e47cb950e) (w 0xc4433047db80c2 0x16a42bb85ce8fd3 0x6000896c8feb 0x18a20cec7170339)))))) (q (q (q (q (q (w 0x2041294717893a 0x7560ea85d28ff7 0x2e4a405c6bb1879 0x4004480d863e) (w 0x206e17f81f48003 0x3f40cd87190e11 0x2ac0fb81710956 0x206c330865f014e)) (q (w 0x2e3c12f829f0542 0x1d4c50e874914ce 0x10a38cc2f90696 0x20761df83bb00ea) (w 0x20d65c7873b17ad 0x21163f786f10a65 0x197a000c0011135 0x1fa2427c30f0b5e))) (q (q (w 0x101c37247e989e2 0x197242ac033043a 0x2152489c3ef07da 0x167c328485582a2) (w 0x82c17d8348924b 0x145e30b8516925b 0x1422497c23f15e9 0x187a49ac3e907da)) (q (w 0x24de2b1821b15d2 0x21aa4a8c59f1395 0x109a4b0c2eb05da 0x174a1ecc3db07b2) (w 0x21ca4b5c3e907de 0x35a4b8c2e305da 0x141a4ccc01d0036 0x7cc32f4a17896e)))) (q (q (q (w 0x294617f81949447 0xd2a000c5f90001 0x296e1598a53829a 0x29b6019814f01b1) (w 0xc5618a83130dcd 0x220a55dcbc30c9d 0x2312561c8870b26 0x2362574c8c90b26)) (q (w 0x166c4a84b0b8c0e 0x23ac2c988e692a3 0x2c6e2c989689633 0x2d463298b218f46) (w 0xd225abc5930c95 0x2e1617f821b055e 0x2e5a5e2c1530695 0x139c3304b978b4a))) (q (q (w 0x60008820978f 0x6ea3c9c7930375 0x23325eac1bd02da 0x6240de4bd79466) (w 0x1e4c06b4189805a 0x97c0a1826097bb 0xd8c406835e97cb 0x305610b888e901b)) (q (w 0x2dea5d8cbb1100d 0xba44614b7b8642 0x53c1a84c179102 0x25cc5564c198432) (w 0x16cc32f4c23907a 0x1afe35f895c9887 0xae615a82b911a9 0xd22626cb0b1041))))) (q (q (q (q (w 0x141a62dc20b060e 0xc92091c123024e 0x49e1af8363045a 0x31865d98a4b03e9) (w 0x1aa45184c65861a 0x31be5258c0e98db 0x442639c30d16ea 0x295207bc0f7027a)) (q (w 0x6141d6413d8436 0x25ae1f483eb12d6 0x295630486a71799 0x140a63ac60d0545) (w 0x2a1c2e94ab99572 0x320e38a874298ef 0x49a642c49d14f9 0x5145e5412785be))) (q (q (w 0x146a5e5c293011a 0x321e35c840f093a 0x13d630584f50a81 0x322611782df06c5) (w 0x364645c081154d 0x323e1418c72991b 0x1e72648c4ed0cb9 0x2a1c2e64c938dfa)) (q (w 0x13dc51f45cd8cba 0x325e04d8c30992b 0x14dc3d987451765 0x32662ab819304fa) (w 0x60c5b4830b0e39 0x2b40548a1496d3 0x186c05d8a8a8153 0x327611f82709937)))) (q (q (q (w 0x1d0264fc3890869 0x328e29c8ca18de2 0x32962698099086d 0x329e273813b0a29) (w 0x904654c2d3049d 0x32b618282609957 0x188a5e2c68d1789 0x8d45cc4caf8d72)) (q (w 0x32c60ff81e09733 0x2dfc1a8800d18e1 0x120c51f400d811e 0xabc4774a3f8c1a) (w 0x1bcc3ac4c71823a 0xd3465ac5d51967 0x32e615a8916996f 0x32ee16082b511a5))) (q (q (w 0xd4265ec1410695 0x139c3ec4bef97de 0xdac5774cbf814a 0x286650c81ba95df) (w 0xe22544ca890a49 0x86c0374cc1965e 0x1bb43cf406f8526 0x32623c80c88ddb)) (q (w 0x3242661c5eb0c4d 0x1ac43274cc58f96 0x1d5c1a34cc789a2 0x332e250862a9993) (w 0xd3a666c7150f61 0x148a667cbb3143e 0x32620b5c59302d6 0xddc3f74c99871e)))))))) (q (q (q (q (q (q (q (w 0x33465338b7486ef 0x17ca669c14701a5 0x4fa66ac6090c5a 0xe8c0694cd78d62) (w 0x196c2844cd98886 0x1d5c3ce85d3069e 0x36437f86fd0de6 0x86c01c84010aca)) (q (w 0x2eba66dc29302a6 0x337610d830517fe 0xd8a66fc21b175d 0x2e2a670c15d0462) (w 0x1c542204b8b8d12 0x2992671c5330f62 0x125c3114a6582a6 0x173a673c60b19cb))) (q (q (w 0x15942e94ce98b02 0x2a341a74ceb8802 0x139c17b850919db 0x27f2677c66f0ce2) (w 0x29045324cf1950e 0x2f1452c875299e7 0x22c5834cf588ce 0x177c0fe85c4960f)) (q (w 0x33de29183df0bca 0x60267cc211068d 0x5541a74181880e 0x33f620d843499f7) (w 0x55410f81d50a11 0x33fe05280f083ab 0x198a0eac40703a9 0xc1c2d7820f18ee)))) (q (q (q (w 0x3406176825098ef 0x3c2542ca850a49 0x2e8432140c38186 0x17c409c8c4a9a07) (w 0x34162278453083e 0x6f2683ca8d0a11 0x1c8437e80d90492 0x342e38a84429a13)) (q (w 0x1fb45ba4d0d8e86 0x344664184469a1f 0x2fa689c5c90cbd 0x2a1c6754137826e) (w 0x34241a84a878cc6 0x34563d2879d1426 0x4de22981370899 0x1422557caaf04c1))) (q (q (w 0x33342234d178802 0x346e16283489a33 0x34763308a47088d 0x2bba601c5ab1805) (w 0x4e41994d1f8136 0x348622882710402 0x9ba691c6d90881 0x2f6422785f10cda)) (q (w 0xe3c1d6466d8176 0x1eb429c4d258a9e 0x6142e94d2783ea 0x61601b84051a4a) (w 0x27c2692c4a10c51 0x120c3144d298836 0x19ac10283329a57 0x34b60a38a388cd7))))) (q (q (q (q (w 0x2e2e200854f1715 0x34be1a58bbb01ad 0x2ab2698ca671889 0x18a22d7c5af0b52) (w 0x34d63078d33892e 0x16b62a885ad0ba5 0x34de18383091559 0x6d2279c38f09e5)) (q (w 0x28aa69cc55b030e 0xe3c2224d3b8c1e 0x13bc2748aac9a7b 0x34fe691850289d3) (w 0x28aa6a0c6bd0c55 0x33726a1c6090d52 0x1ae43154cdd84fa 0x349e2d58d269a8b))) (q (q (w 0x18926a3c48f0c55 0x7d26a4c6090d4a 0x299c6484d4b94ce 0x26421e4d4d8b56) (w 0x7d42d587ca9a9f 0x2746128a988f97 0x15026a8c2e9184b 0x27454c4d538c16)) (q (w 0x355605287d89533 0x4da6abc6b9027d 0x356620d84830c1a 0x356e3308ab70a0d) (w 0x2dd406b86dd0fe5 0x12b457d4d5d82a6 0x1c40398c870a32 0x1ae420783c10086)))) (q (q (q (w 0x12746574043893a 0x2fc09a86728a33 0x13dc226844f0bda 0x1e343a28262817f) (w 0x2bc235838f088a 0x357e170824e95f7 0x28526b0c6bd027d 0x303a6b1c191031e)) (q (w 0x160c2bc4d658e76 0x160e5208bc48af3 0x2ab26b3c60d1a55 0x1a9c3124d698b62) (w 0x2a3c1fb4d6b8c12 0xfd433986750c6a 0x1824354832506be 0xc9611882250466))) (q (q (w 0xfd635386091541 0xd421fbc6811735 0x10da31ac1530d26 0x326a33ac41b0906) (w 0x55c0314b9b872e 0x326e11981c282af 0x19420abc15d02ad 0x14d20aec4dd0b32)) (q (w 0x3c26b6c1f303e2 0x43c2854d6f8172 0x1214545410b8216 0x9ca087c0bb0c36) (w 0x89418e80630172 0x100428142738462 0x12ec27585068a07 0x35ce1748a3c9ae3)))))) (q (q (q (q (q (w 0xde2567c491159d 0x3626bac3d7048a 0xf726bbc03908f2 0x13b467143dd8d16) (w 0x9aa671c38f08c6 0x2a24321426b9612 0x28e2584c60b1513 0x26f44d8814709da)) (q (w 0x1fc43d085fd10ba 0x35ee0718b2c9af3 0x9c40128629154a 0x2922552c1a3047e) (w 0xa2c1a54d7d86da 0xb2c15f89469aff 0x70c03981c68597 0x1a4c34d89dc80e7))) (q (q (w 0x271433e89c09b03 0x9e447a4d83938e 0x9dc4494d858512 0x21326c3cd85112e) (w 0x210a6c4c289051e 0x36266c488970516 0x2a42023c04701e1 0x75c3684a9188fe)) (q (w 0xbc06c41d78eea 0x4bc060408f811e 0x54c1498d76825f 0x24a417f89449aef) (w 0x2dd2494c2d705c6 0xfc0e54d8b8d1a 0x240c13f88589b1b 0x23426c7c60f0c1a)))) (q (q (q (w 0x3ec2bc4d9193ce 0x15e610f81110c82 0x21446c9c27f11f1 0x365622c86290c1e) (w 0x365e6a086bb0831 0x366646a827b1099 0x215c42d845b10b1 0x11cc23089ae9b37)) (q (w 0x2684233899e9b3b 0x24ea6cdcd9b1b3a 0x350449c884d08c2 0x31d46cec4591b36) (w 0x36862a385349b3f 0x368e2d58c910f5a 0x350435d885b10c2 0x219c42c885f10ba))) (q (q (w 0x216e315867b109a 0x27126d2c5fd1371 0x36942338da78bfa 0x2884233893a9b53) (w 0x36ae22c862b15a6 0x99a6d6c5fd128d 0x35046d44daf861a 0x18a43068dab1b5a)) (q (w 0x119c4de4da988b2 0x36a449f8acb1a82 0x182c3068ae110b6 0x36546cf86290c12) (w 0x70c0c6861d08b2 0x35e4441485b840e 0x16ac1278c9105c2 0x2b2c4e488e7137a))))) (q (q (q (q (w 0x342c3d84acb939e 0x342e27685ab1b42 0x2bc68585fd13ad 0x18346d24d798c16) (w 0x36546bc8da69b2b 0x17ac30e827b1596 0x19ec569860d0c16 0x368c4834acb8c56)) (q (w 0x2b2c4848903120a 0x19ec306860b0c1e 0x17fc4804acb8c56 0x26926cac90f1af3) (w 0x299c5a08c910b56 0x21f26cfc4ed0f0a 0x17fc2f588e11abe 0x13b46cf87991a5a))) (q (q (w 0x367e2608c409abf 0x26ac12782e11116 0x17ac2768d5f11de 0x26e42ff899e9abf) (w 0x26826afcd5f1b47 0x9ec6af89c50bfe 0x19ec5658ae11b2a 0x183c3158d4115a6)) (q (w 0x369a6afc60d0c16 0x26f4472824f05c6 0x94c17080a09b4b 0x149c5a18da7849e) (w 0x6346af83b7092e 0x216c10381cb0386 0x191c3614d5f8bd6 0x149c29283b70c56)))) (q (q (q (w 0x182449e8d0b127e 0x24ec30589410b8e 0x17fc49c46478c1a 0x24fc6d9cae11b63) (w 0x12745888ad51b5a 0x93c057864709fa 0x357c47a8d991276 0x81c0e1818d0396)) (q (w 0x183430785eb10b6 0x357e2fe893e8c8f 0x36b656b89471b66 0x178c101856f0b89) (w 0xee431082038bca 0x72c0e189431b5a 0x23aa6d9c60b0c12 0x80c6dac90b04f6))) (q (q (w 0x18ac24b83b91b4e 0x182c30786090bd6 0x51c1868d5a9b6f 0xb344438917098e) (w 0x13b4475824f05c2 0x242c4da89c104f6 0x1af435986bb13ba 0x191c6d98db70cf6)) (q (w 0x216c10381cb0386 0x191e306860f0bd6 0x2404263809d10dd 0x243c27685ff1ab6) (w 0x183c37a86af120a 0x2b8426489009b67 0x368405689070af2 0x1c4451686f101a2))))))) (q (q (q (q (q (q (w 0x1fcc3f587ef0dba 0x245c487886f1036 0x22d465582eb05d2 0x201c47e82170b56) (w 0x182c307890911ee 0x18ac1dc8202815b 0x204056890b1b66 0x363c6c8824f04a6)) (q (w 0xd041a1828b04fe 0x63432383450676 0x81c0e5802b0386 0x183c30485eb10b6) (w 0x1aec6db40ad8c16 0x1dfc13f894913be 0x1c04068433b8c12 0x271c26381470c82))) (q (q (w 0x369a1a0c67b0d7a 0xd041a1c62b092e 0x233c446833b0b0a 0xb7c170808113ca) (w 0x93c12982ad05c6 0x9ec057894911e2 0x2b43bf89bb04fe 0x70c2f586090c1a)) (q (w 0x216c10381cb0056 0xcee14588d8815b 0xa2c6c843419262 0xd146cc88f4868b) (w 0x28417488ba8993 0x95a2bccaa714c6 0x17fc487464785d2 0x85c2bc8d948e03)))) (q (q (q (w 0xd04699893104fe 0x15e6056869d0d52 0x25d2388c49d0d85 0x15e605686250af2) (w 0x237e46f827b11fd 0x34cc47fc5ff1041 0x240c13d88e29b23 0x36865ed80089b33)) (q (w 0x190c0578d0b0f5d 0xf4c27287a311f2 0x63411f852712ba 0x369e32a85c7004e) (w 0xc346d78a4b16e9 0x36446d04db3815e 0x1c443124da1815a 0x36841a047118c52))) (q (q (w 0x36e62608d5a9b6f 0x369c5c14dbb89da 0x12746db82a3076a 0x36843148711076e) (w 0x70c2e385790caa 0x34cc42d82070396 0x1abc4b443b5815a 0x15e62ff8008876f)) (q (w 0x131c6ad485b9042 0x26844d5887d09da 0x24e435d89a69707 0x24f435d89c09b43) (w 0x36de35d89689b4f 0xedc42d4dbd9262 0x2b431283b51a66 0x1aa435d89de815b))))) (q (q (q (q (w 0x301e60388f0876b 0x2122056c0ad10a1 0x6ac0e449e793ce 0xc6c18c803f1b7f) (w 0x178a18cc2d106ba 0x80410281c90772 0xd8c19a812b00c6 0x16fc3384dc186ba)) (q (w 0x1a7431245bf8646 0x237c18d8dc09b87 0x2054344880511d6 0x12d409d81170a0e) (w 0x193c1ae836319c2 0x3706315845905ce 0x3445fbc18d17ed 0xc3436e874504ce))) (q (q (w 0x51c22189170f1a 0x2bc2768319011a 0x237c47288f110da 0x116440288e111c6) (w 0x18ac245849d092e 0xa2c49c426784f6 0x8c01381c88633 0x239413d890491bf)) (q (w 0x240413d88e09b8b 0x252413f89109b8f 0x372e51089c49b93 0x10d26e6c6af121d) (w 0xc340fa4dcf86d6 0x24e435989aa9ba3 0x375625a8d5a9ba7 0xeec1f3803f1b2d)))) (q (q (q (w 0xe0c56689f1077e 0x18042fe88e69b2f 0x23c413d89109baf 0x24ec35d89b49bb3) (w 0x274c35d89409bb7 0x1ae435e89429bbb 0x252435289429bbf 0x1abc4a343b5876a)) (q (w 0x1acc4ee49439286 0x22fa4a1c9430d76 0x23024a4c939042e 0x269a6f0c93b042e) (w 0x277a6f1c9ab0d5e 0x27926f2c9dd0d3a 0x37966f286af1a92 0x368a6f3c06b0dc1))) (q (q (w 0x26d46c786af1a66 0x36426f4cc751bb6 0x2b844804d918c1e 0x9fc6c889070bfe) (w 0x21742ff8b169b23 0x29f44854b179b22 0x2c5a6c8c6b9093a 0x1abc4e04b178bfa)) (q (w 0xb545314deb938a 0x221c17f8db89bdb 0x298c16b82ed122e 0x378c00486af1216) (w 0x13b433d8459092e 0x36446f581531bd2 0x242a6c8cb1704fe 0x9fc6c88a7d1b9a)))))) (q (q (q (q (w 0x1abc4324d91962e 0x2c5e58b8d9110c2 0x183c69985ff1359 0xcdc6a488671b92) (w 0x269a433cb171bca 0x18246998d918bfe 0x2c5c6f2886713be 0x36cc1ac8a3690cf)) (q (w 0x29f42f5890b049e 0x245c33d84971a66 0x21843618d91174e 0x250c31f86551bd2) (w 0x219c6ef8da7076a 0x368424b8dac962f 0x250c58b86bb0bfe 0x17ac1a1486790ce))) (q (q (w 0x125c6d883438c4a 0x149258bc8670c56 0x24e4301893f16f2 0x125c58b8343128e) (w 0x241a1a1c8670c56 0x24044878603141e 0x217258bc27f1216 0x219442b8603141e)) (q (w 0x125c61e8b1710c2 0x2c5e43383430c56 0x18ac24b85ff10ad 0x35e25bccb1710ce) (w 0xd0c58b8b7904fe 0x219c3158c3d092e 0x219e2f58a848687 0x18cc12082d7054d)))) (q (q (w 0x1cdc17f8abc950b 0x2c5e15682d7122e 0x364c307871114c6 0x54c19b85c7015a) (w 0x75a5bcc3430d36 0x180c1be829f0ec6 0x27e44fb804b009a 0x1e8407b8113084e)) (w 0x1d6c3a4870d0f02 0x11841a687530eaa 0x1304046869b02a6 0x1ef)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357348476),(3,2150098839976533167854894152990724),(4,2064508),(6,21269432945554116374125928923252596741),(11,34896852982517152109782214274942659366641993908230),(29,9740205152083120300036),(33,75264524615074624495222936),(34,109961364504713),(35,65289373713512167852130448),(40,316951037621073529475745308713),(41,1153058409308496087),(42,14942214005766452543494),(51,96718788228421268019486729),(52,1008911880453062808),(55,89464679944441726964629529),(57,11342758033),(71,693273021061321341265286209541),(73,99136086609449551411879961),(74,1703885825068828578298268649308164),(84,14456936645532034035208933836733857796),(86,9187383865151391735857),(90,812122821504678287409016020997),(91,10256777044239291965458),(94,5152341173534742346508954450313399),(95,5192928282312103086499288726290584),(96,117658348617879),(97,65289890285396626838331528),(99,119688341966159519812812806),(100,21269940085026299631840521405646315545),(102,116561117970485),(106,3300891446510956675535726170888755348957765640),(111,6494015113553058668695),(122,17181909207),(123,5675094642168309405927731719261167194172399641233688308686854),(124,1736757),(127,6936818045461095227542),(131,21103644608692609047026881621257224198),(133,871548476862200092713994657813),(135,968391031162069145),(141,234972378682401629920674220171352545369729375154601990),(142,12282404925),(144,51510160895823749418672850371321397252),(145,106390194929469984315006999),(147,633902376736042985972070350982),(148,130869688240410236721250326),(151,117658147291287),(153,9445872508950931841197),(155,74356907868128918665347224),(158,6490688019973144344103117733994521),(159,140754200305879),(161,1582191373794258791633498526580740),(171,7600927848764735201414),(174,9335178533708785746077),(177,5192853998051396058752934149816464),(179,13208440776058034642985),(181,9445872508951535927484),(183,1153060059783069782),(185,1878024136908111907),(192,18777495616067495222860172620810403846),(194,174243349440283534292894544898145550409745),(196,732891939054749633958316810245),(202,792320313167227029267520266281),(205,10847144907794660253730),(206,14647174191377277050914),(210,140754200223945),(211,100067236446375),(212,126455515512999),(213,126456052433063),(217,252563344724350988826827685894),(220,9187455948034465660956),(231,75264155635145607010123828),(234,2596428236965589709277856065396753),(250,14093889002892973367358),(257,77380624486819679626985639),(307,1569465522324373196386951700897129790290414043008745267225),(309,104465886920854),(313,4989982852131919602931171549454470),(337,136905708200137),(348,864790092890742843),(349,135255433724015),(357,1135012663307706397),(389,15237474509734327803945),(394,118479416146543790589607942),(396,7822284224564619026457),(397,7600927858112328761478),(398,7600927858112060326022),(402,631424683268742807327069249670),(407,9408767324130752200838),(408,7600927850414539522182),(410,1144019321196298385),(413,98960409042969),(416,105565196328985),(417,75263048677372748853280825),(418,6715425574330449731609),(434,67),(437,1613958),(438,199),(439,1728646),(443,521353464569551745860305923001828443234352),(444,137455463710854),(447,11953940565911115702276),(451,116561924391109),(452,125358017413317),(453,125358554316997),(456,179226167279687),(457,125357211164736),(458,179227241136199),(460,117661167575174),(461,126457260597382),(462,126458200121478),(465,2810137),(472,74357424268861746726633622),(474,1157562001888510016),(475,141304224751728),(481,21103644608692609157716357112402395142),(482,11843386225900408070206),(484,115461492611704133262499902),(485,1679494),(488,1794182),(489,1925254),(491,128657491853447),(492,12544182333624384331796),(494,314470925933212749247818432560),(504,1080978823225868432),(505,136903694803078),(506,140204444491989),(507,792320013149394925804010790960),(510,111229994015636605253779504),(516,12396716465226405969936),(517,12396716473473078755344),(522,1008921229187940496),(523,136905775177862),(524,1080987069898653840),(527,5152341173534668555024111376777366),(529,123314344747336099095494722),(532,125908645748947),(548,1724930340235698246),(549,12617965620),(551,999917878962077846),(554,619035913110468662295442735260),(559,1008923978503233625),(566,117657945710681),(568,1026915276597567525),(570,123149664657433),(573,123155503849561),(599,9445881518899032973502),(600,121506639347867),(601,111225344855152483302383633),(612,7084369478402896764953),(624,1135030266232471708),(626,1753174),(628,17614238573116594006839822204813836294),(633,316951037510577733511146037321),(634,1121523314097307816),(636,1008928926708973726),(637,1144037465621479582),(641,871548477452536443168008896585),(651,1040449724912943272),(652,1121531563320549577),(663,115457138711694839778885671),(674,135255433986087),(678,1035937873579090025),(694,1914090322020622378),(700,2064469),(705,948300457066335173413345624089),(726,911162558709695625863010574377),(727,21103786620220644551435978661649580038),(731,13503521126143666995246),(735,77380661420849022000177327),(736,1121500773102297238),(737,1144046262788374702),(738,1144045712696983726),(742,316951037621289730848450134096),(776,140203907670214),(794,792319407653467450361688490009),(801,9372054006909886062790),(803,99517413433492),(821,9482702919763586662558),(822,636378258290456873903437832345),(826,1121517267924459668),(827,1035937876733272169),(828,9408965512753543889007),(863,141303418986592),(867,945850874260571286091856330806),(868,14499438098204019703812),(869,1825580282690812405835944039596036),(870,14647012050793696116740),(871,14794766178158820032578),(872,14610172612439680614406),(873,15089733908562725355524),(874,15089787958356128956422),(875,14351918195407746891782),(876,2892119),(877,126456656363687),(878,3547417),(879,15237402452140289875993),(880,193140408490553001469529890820),(881,3252489),(882,129660245848911147956273160),(883,14462598659850004201478),(884,1878061525001658410),(885,14794640053176776130566),(886,2892105),(887,30830781559934586322026502),(888,3481959),(889,3481969),(890,136905372737737),(891,2318615),(894,3449113),(896,138550679609398),(897,851279296425296021),(898,3219739),(901,3350811),(902,3416349),(904,76776087826073665461100736),(905,3514697),(906,3514711),(907,136905708282057),(908,1427420574925019663454537863461906768004874265),(909,3350823),(912,3449129),(913,2454429082889610845309049420251165),(915,3547433),(916,3219755),(917,1008892082800304153),(918,9076761955202617360536),(919,3416365),(920,3547437),(921,2271823009066154195719340926566406),(923,115457138711690440658657339),(924,1785000614852978234564148115701768),(925,2547993),(927,3449143),(930,3547447),(932,3383611),(933,17181909046),(935,3547451),(936,7),(942,1445725857653702718),(943,14499618272979467206722),(944,21268966437752622956329776669249503252),(945,3252549),(946,3252551),(950,3449161),(951,11843386225900206669886),(952,79),(953,8670825501939333480618),(954,14610298737421724516418),(955,8412679162495584509989),(956,15053020595190753755202),(959,136905774579766),(960,3416405),(961,3449173),(962,3383639),(963,103670111835338168452448288),(965,207),(968,139104127131760),(969,402935200049372491452959304843208031395848),(970,9445872513898734067869),(971,792320315454636805206386647065),(976,3514721),(977,1867876),(979,3416421),(980,3383655),(982,3137895),(983,1884262),(986,16711876807),(987,36574175444402937182748704),(988,9408965512754617630815),(989,316951035850154571552499540006),(990,144294679154193265947890597661805279051782),(991,1139539913710731452),(995,127006882062505),(996,95668115996806),(997,316951037621280721450104766512),(998,990909030103941254),(1000,8412471988114417819676),(1001,1148520721598988442),(1004,67103352950441143751065734),(1005,1080969475564830879),(1007,3121505),(1008,1130524467246309524),(1011,1860057023371788350),(1012,14093889002891899265055),(1018,911162559226249510770317238320),(1021,12148162581),(1029,136905372475575),(1030,633898145495674338618920665222),(1032,3407558715987607596069618431606788),(1034,1139516820744978580),(1037,115457138711699237825421371),(1038,7969898772232433631384),(1040,1736788),(1050,21103462037286547594430476937372811284),(1058,1724939137402593350),(1063,14093889002892973006895),(1064,1245208),(1066,129661463554701342867070988),(1069,2064596),(1075,1157564209032896693),(1083,1277980),(1101,1376296),(1117,1409068),(1132,1474612),(1135,11812544647),(1148,1490998),(1151,1736829),(1161,210015311880271),(1162,837764099160416317),(1163,1523770),(1165,756688304644497463),(1166,837765198806908986),(1170,9335178527112722612397),(1172,76473708526965699136913471),(1174,792320313167218022068265541673),(1175,139101174423733),(1176,1572928),(1178,12987084341976047935520),(1179,2596448044912322200130085217181728),(1185,1157562001754292288),(1188,7822284272946888998961),(1190,1638472),(1191,732891939054749633958585376776),(1192,1139541009463378020),(1194,119310501748820),(1196,100615582834774),(1198,1835104),(1200,1139514621720625180),(1202,140754334720216),(1204,1966192),(1205,316946806048780591182765228040),(1206,2031736),(1208,1139514621720789020),(1210,2080894),(1222,954858789118541908),(1228,10330573028833030774791),(1267,6715425574330449731608),(1268,1116998272919068729),(1269,16577429685),(1270,792320314938127972792055300141),(1271,8265105215405815439414),(1272,8449599696438547857609),(1273,110512261349529),(1274,1008923977697927257),(1275,871548476862213607912668135453),(1276,871548477452536439868466921501),(1277,12618009843965538787359),(1278,115457101755155197662519358),(1279,106115020243117),(1280,3416373),(1281,1139527815861256349),(1282,1876077),(1283,139104798384309),(1284,9445872513899807908021),(1285,9445872513899808170197),(1286,2150158270771006118228631549427716),(1287,16980517093),(1288,1396198901773959223),(1289,3547457),(1290,1582191371073917402547305542893572),(1291,871548476862227120360885231648),(1292,97020134199069293020495880),(1293,3088705),(1294,3383607),(1295,2629943),(1296,1157564209166024768),(1297,14093889002889550372911),(1298,96768365895825),(1299,7379490355936701775896),(1300,117110136520857),(1301,1153058410315030681),(1302,3416445),(1303,3121473),(1304,17181958393),(1305,16175112365),(1306,631422265417103579717450276998),(1307,11812544551),(1308,871548477895258300936769241117),(1309,117110606307481),(1310,959370086871089309),(1311,1121518367436087494),(1312,3137857),(1313,1126035161471426738),(1314,3449175),(1315,3137879),(1316,1108012515215204521),(1317,3137847),(1318,9335178530960543547549),(1319,9187478466586318905494),(1320,792320315454636805206386778153),(1321,792320314347832162433349648413),(1322,140204444491977),(1323,871548477969045276132096270368),(1324,1860038329056813078),(1325,792320314347832162433282539549),(1326,3449209),(1327,1139545959749345458),(1328,842273747377660054),(1329,12617965749),(1330,792320314347832162432544219161),(1331,3383679),(1332,136905708183705),(1333,136903493574809),(1334,693273020766173429488393814033),(1335,1157564207287672980),(1336,77682818935635853102719124),(1337,871548476862227120910640881693),(1338,871548476862227118711416299549),(1339,16711876823),(1340,14161453204),(1341,990910679572979860),(1342,16711876791),(1343,139100771754162),(1344,139100771770549),(1345,1445725857653833790),(1346,1139515171880214682),(1347,21270224078386015646231827495866728489),(1348,9372054006909684719814),(1349,9076770979996407218326),(1350,2892097),(1351,17181909223),(1352,9335065929424987373716),(1353,1153061709319864508),(1354,9445872513898264363165),(1355,9335174021313602404500),(1356,8302007727800892956829),(1357,140754200232147),(1358,972894631594459205),(1359,140754200355032),(1360,1153058410315129045),(1361,16577372308),(1362,75264709109544105174016169),(1363,12282405012),(1364,17181909171),(1365,140754199945364),(1366,2150158270771006118235229424582662),(1367,217896187330714006963292913684),(1368,7379472288206509449257),(1369,140754200223957),(1370,1112506218566819993),(1371,3137889),(1372,316951037510550711913650258000),(1373,1153060607593250942),(1374,115759369887351677789798432),(1375,140754200232119),(1376,316951037510406579131240611888),(1377,9335119940178143903772),(1378,9482581286284998475860),(1379,9482437169997410730036),(1380,7859218298441441656968),(1381,22747373683368936593759046381184870805990331957273),(1382,129757741752521),(1383,77380144799410671918325920),(1384,977391630326628436),(1385,139104932790465),(1386,139104932864216),(1387,139104932995288),(1388,140754200109209),(1389,12617998517),(1390,8449581680389965529224),(1391,16980418733),(1392,15369674953),(1393,11843079942089057009684),(1394,106114751733872),(1395,127008023060646),(1396,9335119948974236925996),(1397,9408839395470833500310),(1398,594278926672802243065335120008),(1399,972894629648302214),(1400,8412688191692790612104),(1401,9445872513900143411373),(1402,139101174407346),(1403,1876102),(1404,136351522267188),(1405,31133049917339089525587993),(1406,118761148981384),(1407,125356406153316),(1408,11342512263),(1409,869295345141883030),(1410,609128765760427308884987871366),(1411,693275741144415474181533311001),(1412,9372067517708566831302),(1413,1474645),(1414,118760745795718),(1415,9187491964736656031880),(1416,9187451431788307284032),(1417,954862638751514776),(1418,9335025397028340605076),(1419,42040669190286039179738243678131847200),(1420,9335119953372283437108),(1421,139104127590512),(1422,2596448042192239105996070062522400),(1423,8523368657784919367830),(1424,139104126632036),(1425,15302557749),(1426,136353670398072),(1427,1153061709319864540),(1428,139104932864153),(1429,139100369076397),(1430,127005875314824),(1431,1153060609606656197),(1432,12148162621),(1433,125908377215085),(1434,9445872508950931800237),(1435,9445872508950931742893),(1436,139104396026052),(1437,140204444623064),(1438,136905372664001),(1439,139103590449325),(1440,12617996332616766644249),(1441,15302557876),(1442,136354743648309),(1443,1135001668459929653),(1444,16913170485),(1445,138550545391668),(1446,138552693653556),(1447,1085463728806477960),(1448,9445872497403911602276),(1449,140204713124056),(1450,4989982851225225242723798423306374),(1451,9445872513900143747292),(1452,871547570758171728897123156000),(1453,837764093053476917),(1454,9445872513898264404125),(1455,116560313131060),(1456,14228553849),(1457,9445872513899069669533),(1458,1474681),(1459,609136322764451669309830652057),(1460,255046175757382102974789427241),(1461,1736825),(1462,65289853292827638014066824),(1463,1582191373794443236556237485244420),(1464,9408947465916824043670),(1465,9445872513898734117021),(1466,14093889002891899494462),(1467,9335025397028340605081),(1468,2832533594851367322388595146304011338166771737),(1469,1148524020133937302),(1470,9297996750854388424749),(1471,2596309379608474481973849087016980),(1472,9408979025753261441212),(1473,343041848540445060772246176438953424961568),(1474,6490688024206155622705044373545001),(1475,7822266263500544508056),(1476,1148557009039663292),(1477,111225861386506744732852297),(1478,1085478024068276377),(1479,11437553315291949621270),(1480,131403384955016),(1481,8892258491165993844870),(1482,110512731136153),(1483,127008023060591),(1484,8892258482369363951750),(1485,69823436044575708728975513),(1486,96720005997258559044681784),(1487,1108018015256764614),(1488,16980467941),(1489,9445872513898734166197),(1490,1139531116543770772),(1491,12953542837),(1492,9445602264932320223377),(1493,9335174021313602289812),(1494,136905708413121),(1495,792320012706673068034981552176),(1496,170436516577287),(1497,11437445230550160171049),(1498,1121523315238314150),(1499,812122821504678280811744927752),(1500,113643749955250748094226488),(1501,2629913),(1502,3514649),(1503,11437247068867953811497),(1504,9445872497405053075629),(1505,16980598910),(1506,792320012116377258776055971865),(1507,1720497661793001534),(1508,125908645748885),(1509,84627943648315082530856985),(1510,1153058410315129033),(1511,9076766462650871070873),(1512,102762421346446116274118676),(1513,17181925625),(1514,89464347826477860678557704),(1515,1135039612617457708),(1516,74356907868128918665355417),(1517,139104933036225),(1518,221519075162676594288500897901043367037336191871688712),(1519,792320313167227029267520135193),(1520,871548477452536442068228710432),(1521,2695489),(1522,51509167028041400507472871286997385220),(1523,21269757464108379263739997547701469192),(1524,9482770507296993689696),(1525,139104933036273),(1526,1139547611433148632),(1527,21269757464107774800830190233114116104),(1528,139105067278529),(1529,2454429082889721525773491677560861),(1530,9076838520244908998825),(1531,96768364961801),(1532,2271830445472209030955562512285702),(1533,1139547611097522392),(1534,1139547611433017560),(1535,11843273600171770306601),(1536,959370086871089305),(1537,108203546837467972772749385),(1538,2048741265551575773503484044935176),(1539,9371810779537410039833),(1540,7600927850414807957638),(1541,13208337187767973388326),(1542,13208332675371313209382),(1543,11437373172956122243097),(1544,89466672332408328712167432),(1545,138005421367489),(1546,6346436628220253446184),(1547,8264992624863697272860),(1548,792320313167218020417991286801),(1549,140754200305865),(1550,11843201542577732378649),(1551,215421214094099937019488895001),(1552,9187383881097264046233),(1553,5152044032257279188555372718964752),(1554,8302007727799416561821),(1555,812120101421584147896101642248),(1556,9335025395928627650708),(1557,140754200232151),(1558,1135044009791553622),(1559,21269432945554116374103402128552935432),(1560,102816485318804),(1561,93998705134288352645152800),(1562,2596363850481581705682712344657945),(1563,11342757937),(1564,16711999704),(1565,93997229354213564211183624),(1566,17181909175),(1567,9445872513900143673549),(1568,2596388618048186536256526413439001),(1569,14093889002892570378287),(1570,14093884498192760553534),(1571,12618009845614873600070),(1572,9076770979996205047831),(1573,968378385771675807),(1574,1736884),(1575,15839567941),(1576,9076798002144061571095),(1577,131403452113065),(1578,911162558709718157057434591277),(1579,1026913077574344741),(1580,135255433986159),(1581,792320315454636805756142608425),(1582,9076653868811560542377),(1583,1876037),(1584,316951037621258180359069556777),(1585,8523395679932774949014),(1586,316951037621258178709802115113),(1587,8855464037671833509925),(1588,8670825501389309190301),(1589,3137913),(1590,17114800321),(1591,14130597807717716779033),(1592,9297983240055506313275),(1593,316951037030890310757058535449),(1594,16711868617),(1595,316951037621262701552493666351),(1596,130306356609221),(1597,15369666760),(1598,1932092624492609558),(1599,136905774383190),(1600,1400667868462891030),(1601,2810167),(1602,136904298799287),(1603,9187564039927376715936),(1604,9445818439364506919072),(1605,12282404885),(1606,693301737034178025466791927816),(1607,316951037030890310756991311897),(1608,14093889002892771991639),(1609,2892057),(1610,77078097811945552831226054),(1611,959369537115234457),(1612,31133049917344037797814313),(1613,132504104542374),(1614,1107986125795147926),(1615,68916889258320926755881160),(1616,2941239),(1617,11474370266987869290534),(1618,8302007727800892760217),(1619,9445746396616224137249),(1620,102816485359789),(1621,12550840493),(1622,11437553318590484504598),(1623,1121531563320549592),(1624,128654404575399),(1625,3023169),(1626,97021019899522999416127536),(1627,21269940112270350113942758598828752928),(1628,102262970523709),(1629,837768495126552637),(1630,792320314347832162433349648415),(1631,65289927305007552445276183),(1632,9445872513899271094469),(1633,140754200232115),(1634,2596462900193605475110503699898416),(1635,9335178538108174639292),(1636,126939609415521811590152224),(1637,140754200305817),(1638,2941271),(1639,2596403464562838819836560381648928),(1640,15237587135461891694654),(1641,693275741697817783197606526996),(1642,1148557009912217778),(1643,139104932864215),(1644,232759326963668701521337565204),(1645,21270224078382086305182106632646238228),(1646,38387564200831634429632553),(1647,792320012706673068034981552169),(1648,9445602263832808628369),(1649,38387453524891685003911241),(1650,1153058410315030729),(1651,1153058409308397769),(1652,911162558709727164258098479149),(1653,911162558709727160407928733737),(1654,106692426240241958711066656),(1655,23386869882630504855048780392859421664717190856736),(1656,111528092841407652844724286),(1657,948300759297790077069833871385),(1658,21103462059576117614963155579156242454),(1659,633902075796053851399306125517),(1660,792301272474878625566500921376),(1661,792320314347832162433081147409),(1662,990910679707459780),(1663,972865490711019543),(1664,1139510223473713300),(1665,76776124706047714859458758),(1666,5152341173534668555024111376982166),(1667,97021019827457707723063328),(1668,573052787643808667111727447779723027095560),(1669,2576145825246207174060566898851862),(1670,1400671167065022486),(1671,15495841552493825417278),(1672,11474298200596664598550),(1673,115457138711699236349001777),(1674,3936255769394267463172507241813347695681806344),(1675,871548477452536443167740338208),(1676,13245185631672781553686),(1677,792320315380849830560816037933),(1678,316951036920214365308530966550),(1679,972894629648343174),(1680,345767762934076717123223858090724856053910),(1681,1589822351414583366),(1682,136905708282009),(1683,316951037621262706499624878118),(1684,8449599696438682099913),(1685,136905708200149),(1686,871548477895258300936769216537),(1687,21269432945554720984623190829835665416),(1688,15237582630762752753726),(1689,136905708183753),(1690,136903493492919),(1691,21103644591356310488466182758950109190),(1692,732894659137843769623208861734),(1693,1153058408100192409),(1694,12618036865563303157782),(1695,316941969976585270539126964294),(1696,136904298922177),(1697,1148554808472903833),(1698,136905372737752),(1699,140754200223897),(1700,17114800369),(1701,15237587135462965567550),(1702,124826313813712613929656407),(1703,8117540287062857719961),(1704,8302007727798946734237),(1705,136904701427878),(1706,67103352950441143750934551),(1707,136905372737751),(1708,9187446939738518765720),(1709,316951037030921854098539528224),(1710,174245675325565214130391337595144587362312),(1711,125357211492416),(1712,136904298913985),(1713,12961311734122568021084135179107221508),(1714,10367462016680968249369),(1715,16711868629),(1716,172881887523589297107181947861687311925254),(1717,17114800353),(1718,1612345848115896367),(1719,7969817686545936883848),(1720,871548477969045275582340005917),(1721,959366238379024541),(1722,619044377214654560521313239220),(1723,84628386370172851560062996),(1725,8523373143789608837271),(1726,135255433863337),(1727,792320313167227029817074647065),(1728,1135039056150536257),(1729,9372081028506978361440),(1730,864791187838902313),(1731,864791195288018997),(1732,864783497632882741),(1733,14093884482798926438462),(1734,110512731136145),(1735,9187591021383972823097),(1737,100059920670745),(1738,138552693669942),(1739,42706500251623559529192562392533835945),(1740,7896026217641687851033),(1741,1008923978503487577),(1742,9187442435586047811648),(1743,2596388618048038957799237598027801),(1744,9482747966749674209344),(1745,138552828133462),(1746,8412724210042904772660),(1747,9482747973346744074304),(1748,1121451838525669401),(1749,9335174015257965756441),(1751,11437553315291882373142),(1754,8855256909476329365529),(1755,141303955857520),(1756,2596462895357311810759188038287389),(1757,2596462895357090445326703896297501),(1758,141303955193920),(1759,8486322025807276744840),(1760,9718521679076708409672455066170872341268152265855979628711999788435275801),(1761,140204713124086),(1762,8264961099116549971993),(1763,7822239241346715426841),(1764,9371810780636921667609),(1765,9482747973347549380672),(1767,990910679573217414),(1768,115457138711699237825372215),(1769,9482747966750479515712),(1770,547208187676275645208037146656),(1771,15302295677),(1772,9371765743541136334873),(1773,9482747967849185853504),(1774,9482747976645279006784),(1775,1157562008532287552),(1776,7896071249241727221809),(1777,9482747966750479745108),(1779,200569863074252423991845265412),(1781,9482747973347549511776),(1782,102816619602077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec2b686ff01a1 0x13461186e10b4e 0x3ec14e804b009e 0x12e4ce81110226) (w 0x109c285800f1bcd 0x1bf43c1879b01a2 0x294025870f0e1a 0xbdc17e82fb04de)) (q (w 0x23426089d901ee 0x245c4468d7d119e 0xab416b82ed05d6 0x1a6c0a98461035a) (w 0x8fc41e8973133a 0x1dfc6e4871114c6 0x171c056839f16f2 0x12e13f83370686))) (q (q (w 0x1363bf8717138d 0x1274027ca631209 0x1c02068c9eb0c52 0x183c482849d15aa) (w 0xf141a640f784fe 0x1cac17f89bf01f7 0xbb448289171afa 0x18a4388849d05ae)) (q (w 0x1a2c06882ad01ee 0x171c056804b009a 0x12e13f83370686 0x182431286a712b9) (w 0x34616a8250809b 0x1824312869d0011 0x1392025c04b0bfe 0x267a025c04b18ea)))) (q (q (q (w 0x208207bcd8f1a66 0x2c5c48241119a66 0x5142fe890f0d62 0x94c483809d10de) (w 0x125c3158ae1049e 0x183c3bf89010d16 0x12c07b81110bd6 0xd0c63a80ad04fe)) (q (w 0x13044b8864e8097 0x25c412740f7896a 0x24ea089c4ed1882 0x44a0ebc5eb15ea) (w 0x2bd449e40f781ee 0x127431081d701ee 0x3de2f385eb18ea 0x93c08984c112e1))) (q (q (w 0x18ac5698a211276 0x36742f588f901ee 0x3de0258c750842 0x245c3f6830d16e9) (w 0x13b45a08ba7148a 0x12746a041139372 0x251c08989c503af 0x12c47c8c7501ee)) (q (w 0x16044ff88cc81ef 0x27f43f786f30b9e 0x119c2a38d0b04b6 0x35046cb8dcb139e) (w 0x125c20b85ab0c56 0x251c41d89d7015e 0x17ac63a89b91356 0x173a14ec60b0bd2))))) (q (q (q (q (w 0x342c2c0825b19e2 0x2c44433893f0a8e 0x2bc24b85ab0c56 0x24ec49c89411172) (w 0x2cac63a8dab0c16 0xa7457a85eb053a 0x23e405685eb01ee 0x24c207bc3430096)) (q (w 0x44c4a3425b97b6 0x374c24e8dcb04b6 0x3dc69986250c52 0x3de0258c7511f2) (w 0x2b846af41138bfe 0x51c5c1425b9272 0x26c214ec87d1342 0x2b2c6d284671b52))) (q (q (w 0x93c1ac81c3031a 0x34cc31585eb15c2 0x96c0eb8821092e 0xd0c63a82470226) (w 0x241a07bc0f70096 0x31b44ba41138bfa 0x3dc025825b9262 0xbee3048dc281ef)) (q (w 0x37243478af513c9 0x2bd46c142fd938e 0x182417e8689127a 0x18ac312849d0bd6) (w 0xd0c2e380f70cf6 0xbf653180f78096 0xdf64d085ff1b95 0x16ac2218a470cb9)))) (q (q (q (w 0x17fc4dc89d709da 0x101c37543c58cf6 0x131c18783111572 0x21f414e84ed0b56) (w 0x267c4c5881f134a 0x2941be83c51356 0xd546be891704de 0x2f6c17e82e1059a)) (q (w 0x34cc11f834318ea 0x116461e867b0c1e 0xa643a38a7d093a 0x12c30e80f704b2) (w 0x1e6214cc247035a 0x35f428389411a9a 0x183c4b884c1028e 0x24e449e8a6309da))) (q (q (w 0x195414c893b0e22 0x12c1a185c718ea 0x30f433d860f1a66 0x3dc53e849d08b2) (w 0x12e428804b04b6 0x106207bc49d15a9 0x167c0f0425b87c2 0xc1c2da865e8533)) (q (w 0x151c2d58cc4853b 0xc3e38b895c85fb 0x12c6e281d70991 0x4d4335431190a2) (w 0x68c29e826d04e2 0x23a414589408687 0xc44307830e86fb 0xc4618c88e0861f)))))) (q (q (q (q (q (w 0x44218cc2311b19 0x2f6c2bc41118c1e 0x21441a081110c1e 0x8cc6da41118096) (w 0x324443685ab1b82 0x1e6423386551b3e 0x2d0452287ed0f0a 0x17ac5f888d109da)) (q (w 0x2a3c47488ef17b6 0x370413343c58bfe 0xf143448db50466 0x2f6c5f88a8f0bd6) (w 0x1e642ff88ef158e 0x195430e8b410f0a 0xbf2133c4ed11a2 0x36d447382fd8afa))) (q (q (w 0x1aec5638d9711d2 0x18ac2f4860b0cf6 0x238424b8d3307e6 0x201463a8d9904ce) (w 0xd1418780ad0c3a 0x214402581110992 0x36d417e890684cf 0x1aec4878d971212)) (q (w 0x2b4c2f4860b0cf6 0x125c69983f30c56 0x181c6e342fd9012 0x240a17ec27b05fa) (w 0x99c13d82fd18ea 0x2b418781110992 0x3762056c8510096 0x214402584c918da)))) (q (q (q (w 0x17fc4704111815a 0x4443078d3304cf 0xbf602588ef0096 0x251a187cc3d0221) (w 0x1aa418883458bfe 0x183c699804b061e 0x214417e828b0222 0xc3e2ff89e485fb)) (q (w 0x34cc05682fd135a 0x301a17ec1110c1e 0xbf45ed86250d3a 0x214405681110c1e) (w 0xa2c49e404b8096 0x1aa41a040ad91ca 0xbf666684448223 0xf163c187fb17a1))) (q (q (w 0x2c4a1f9c6a512d1 0x1a7442d4407847e 0x15b62fe87a288c3 0x118421880090a4e) (w 0x8fc314869d04a6 0x1f7c32044618c12 0x169e0a384c70a16 0x32e5ac80cb084d)) (q (w 0x1184310cd931261 0x9c2088c6a90222 0x2142230c025004e 0x4e427c41118222) (w 0x28c232ec6710cde 0x1a3c2d341118222 0x14ca2d3c4790802 0x19ae1c780af1a32))))) (q (q (q (q (w 0x1a6c0a98401196d 0x240413f89388e1b 0xd7419181568e1f 0x5cc3d5432386c6) (w 0x65c0e8817d0a6e 0x23a413d890882e7 0x23ec13d88da82fb 0x1c4610081aa83a3)) (q (w 0x8cc101851106c2 0x243a288c2330386 0x1e420a474784f6 0x1dfe2f085e307c2) (w 0x1764101c2030385 0x1d1e3a388648bb3 0x10543c1c0751b7d 0x179462985c5079e))) (q (q (w 0x16c3c145d98bb2 0x17842f183e1082a 0x30f428885d98bb2 0x1aec119862b151e) (w 0x1762288c1110096 0x1766088804b187a 0x1e0e42b860310b9 0x180c49f827f120d)) (q (w 0x144461e87830e1e 0x1c3e31585d90926 0x21323c1c3870a4d 0x1c3a264c4c913ce) (w 0x124c101840d0f06 0x18ac088804b0bb2 0x4e422b4203951e 0x80c11381aa8273)))) (q (q (q (w 0x71a113cc3d151e 0x12c1138045808a 0x1fda0e3c203046a 0x80e407880904fe) (w 0x89e1ba837b1419 0x302a11ac09d04ad 0x1b64223437b8a92 0x1c3e20185088bb3)) (q (w 0x1e0e20181550a15 0x1e8a022c0730089 0x1abc2bc40738a4e 0x183c6958821038e) (w 0x1f7e3c284408f57 0x13b4696838f1a45 0x253443b87af0ff7 0x25d455284e512ba))) (q (q (w 0x2a9c307867b013a 0x2453e84590d72 0x12c53e84a70d5e 0x21440e386b90222) (w 0x183c52447ab8f56 0x21365168640907b 0x1eac42885110681 0x23e413f8dbc8a23)) (q (w 0x21bc13f88728f57 0x219e120891690af 0x71c42885110f55 0x108463d41c78b8e) (w 0x14942188c788a23 0x1eae3158aab0a4e 0x22e62a785ab19c5 0x36623a3c74711dd))))))) (q (q (q (q (q (q (w 0x182c306817d1172 0x9ec147889292e3 0x2344141889092e7 0x8940ab497392e6) (w 0x1d1a0abc35d06be 0x25c42648bdb0c02 0x17fc6e3499d818a 0x5f445c8d991ace)) (q (w 0x25c42648bdb0e8e 0xf4c321417d818a 0x31642e649d98caa 0x171c40289d88b9b) (w 0x17fc6e38d670732 0x1d1c4ce880502fa 0x314264897117b6 0xa1c468417d873e))) (q (q (w 0xa4448644c991da 0x742264c4c904f6 0x25cc264804b02fa 0x12c4a6417d818a) (w 0xa3c46d41d1818a 0x17c422644c9913a 0x22bc2ff88a0889b 0x18a45ed84970e8f)) (q (w 0xa3c0628d890c1e 0x25ce53e817c92e3 0x23842ff8ac71879 0x22441498973092e) (w 0x18740e884c912e2 0x13b468b41d182fa 0x13b42e688e88993 0x359c47183991172)))) (q (q (q (w 0x239c2ff857d11c2 0x1594200839f0d12 0x2f6c477880503a2 0x183c147829311aa) (w 0x316447445cd82fa 0x25c634488b91922 0x99e4718d6704cd 0x1db45db838d12e2)) (q (w 0x17543e187c514ce 0xe420084790d12 0x2f6c47781d10aca 0x5f4307829311aa) (w 0x1e740654973851e 0xebc3b5876d0f02 0x313c25f840108f2 0x159401c8d6711c2))) (q (q (w 0x23bc2ba85cd03a2 0x183c14988d517b6 0x23a2065c28f02fa 0xe6445c897106ee) (w 0x1a244b980cb11c6 0x15942008479073e 0x5f4307880503a2 0xeba065c5cd051e)) (q (w 0x190c389858f189e 0xe6447489710fe2 0x171c32a843f1172 0x99c4028401073e) (w 0x173406582131166 0x159446a8bdb11de 0x183c01c8293051e 0x32e0e8847902fa))))) (q (q (q (q (w 0x90c0cf832704d9 0xc7462580628427 0x99e014839880c7 0x1392193c601115d) (w 0x26c21bbc7af1172 0xddc0e843998c0a 0xddc133883c86ef 0x7460e8839f02fa)) (q (w 0x1e8a1bbc02715ed 0x12fe46c83af8c0a 0xd043078bdb1691 0x23640be81d11ace) (w 0xc72065c0cb1136 0x32420bec15719c2 0xa444b641d1948e 0x1942065c0cb11b2))) (q (q (w 0x12c432842918532 0xa661688633054e 0x4f22c7c7850889 0x1d5c1a7413d8526) (w 0x25fc45c89b08b9b 0x236c45c88e28ed7 0x25c62f48ca4907b 0x1be24b9c60912e9)) (q (w 0xe3c23580d30b1e 0x21362c2884c8b1f 0x16602c803d0185 0x2bea061c0311429) (w 0x30cc12f499d8326 0xed61da862a93b3 0x279e200854f0751 0x2836057846719a5)))) (q (q (q (w 0x1932347c68f0c81 0x126c5694a158b22 0x28c60408a9c9443 0x2a76052813b01d9) (w 0x2bca552c04115e1 0x35940694aab8d5e 0xb8c0b54ab985f2 0xe6e014839a958f)) (q (w 0x105a1cec0290739 0x1ad409944178052 0x25464a88ae88267 0x2082565c09710a1) (w 0x377c6d34ae9813a 0x25c624a897095e3 0x1bba588c7911175 0xad463846ef8042))) (q (q (w 0x1c5e30587169627 0x1cda40dc68b1035 0x182c2a147378d1a 0x2d0630d8bd88a87) (w 0x26722dfc6ab0b7d 0xa4c53646ab8506 0x29b61498c18933b 0x300a5acc68b18ed)) (q (w 0x8342d64b798a8e 0x16b62468b66841b 0x2042582c4611609 0x186c05e48118ffa) (w 0x2d9e3458b84817b 0x75249bc295126d 0x2bf457641d58d36 0x41e1f6810695db)))))) (q (q (q (q (q (w 0x20d2064c69b0191 0x9f4667483584fe 0x36145800c95fb 0x336a054c01d0151) (w 0x1a245434b838d36 0x2e1600f8d62950f 0x2aba274c3ed09d1 0xfa40c0427b84f6)) (q (w 0xfa61f785ae8303 0x19aa1e1c3ed0785 0xd9c11345af88d6 0x19ae2768cf4844f) (w 0x34220c2c5650309 0x1a3458b4aaf851e 0x2e9e1418be4962f 0x344a38cc68b0e31))) (q (q (w 0xa429f4bb78d12 0x18dc48b4bd1804e 0x2f9630c8d7c97b3 0x32ba548c41b1521) (w 0x186c2d64c03882e 0x2d9e1448b668b5b 0x32249bc697126d 0x11e45c140c98526)) (q (w 0x16562ca8cf69707 0x1c620c2c21d0309 0x8fc47c471984fe 0x302e3458d0e980f) (w 0x188a60cc03d01d1 0x12846a24c2392e6 0x162c2dc85729867 0x1cec13241dd83ba)))) (q (q (q (w 0x157c4a7458b81ae 0xbe45ec86728b73 0x1c84664467385ee 0x34604b80d08e77) (w 0xde41e983d10c79 0x253e3078d248c7b 0x53427684631ab5 0xa545dc4c41898e)) (q (w 0x312e6f186229773 0x313e5e28d310ea5 0x314e4e88305120d 0x28f262cc30511f1) (w 0x31de16a8c718482 0xa9a3b9c5710ee5 0x95263cc63b0202 0x219c12a4ca58482))) (q (q (w 0x327e20d8c9e84ab 0xf862f183e10bc1 0x27c22f0c4d71575 0xc3412f4abb892e) (w 0x22ac45c88b0996f 0x309e01b8c26998b 0x244648886a71209 0xf9e32683e70c9d)) (q (w 0x34a664c69d0c5a 0x128c1334ccf8152 0x5145bf4cd3891e 0x157c4c14cdb8116) (w 0x15944bf4cf19396 0x22a2678ccf10ab6 0x33d645388ab0a8e 0x33de2a5855b13a5))))) (q (q (q (q (w 0x33dc4e485511395 0x1b1c4824cf599ea 0x23ac0fa88e88d8f 0x228c66288a899ef) (w 0x3472662c8a5113a 0x13b41c7867f015e 0x22bc44988a91086 0x3426452889d1146)) (q (w 0x171c6788559114d 0x229410d89c09a17 0x23ac10d88909a1f 0x34663198a949a27) (w 0x319e4558c6711d5 0x170a0cec19d018d 0x312433041fd83fa 0x170e50e8a67195a))) (q (q (w 0x361446a827d11a1 0x34c650e82649a3b 0x268a6a6c6ab1305 0x99a6afc5ff0bfa) (w 0x99a6b1c49d0912 0x55a6b2cd671a66 0x55e1678ce10636 0x26f2167c4931845)) (q (w 0x2d8a3b5c9c90ed6 0x26746674b638d62 0x8440bf81e4933b 0x333e0a28c1e83cb) (w 0x338613b830504bd 0x116406b80a504dd 0x35e6307802b0c52 0x2eca6c1c52d0355)))) (q (q (q (w 0x184c05f427984f2 0x184e0cb86c8817f 0x9426c2c19304c9 0xafc5294d8d85ae) (w 0x363e17c8a5a94a7 0x9425e7c61b179d 0xe1c2954d91847e 0x365e1828c4e870f)) (q (w 0x28626ccccd10ea5 0x2942234a19831a 0x367e5208d8a9b3b 0x29926d2ccb30ba5) (w 0x345468b4da7983a 0x86c14785650072 0x25c6c84d1582a6 0x36ae10d83489b53))) (q (q (w 0x11020b6c16d04c5 0x6042844dad871e 0x1b4e36987668303 0xd223b3c2bd13d9) (w 0x36a24f6c28105f2 0xac44f64db185da 0x41a6d9c697042e 0x87c10785770afe)) (q (w 0x15fe6d2834e8aef 0x29a2686c4ed1a19 0xabc1a54da58c16 0x36fe12182709b6b) (w 0x26aa6dac2ff1b69 0x21da6e0c9b90cea 0xf6c2844dc389b6 0x136c4f043db8a0e)))))))) (q (q (q (q (q (q (q (w 0x21ba6e2c9a91112 0x371e487890109b6 0x136c32686af110d 0x1c2407e4dc992a2) (w 0x23342cb89dc9b97 0x90c52f459792a2 0x2f42568dce9b9b 0x3766357864a9ba7)) (q (w 0x269a6f1cadf1185 0x1ae46154de58c06 0x271424489b89857 0x18cc4924de793c2) (w 0xabc15e89171196 0x180c4104de9855a 0x37c61b58cfc9bdf 0x1fc07e86f7016d))) (q (q (w 0x1bde6f289ca816f 0x231a62fcc5f0755 0x175c2924de582fe 0x120624089f08baf) (w 0x7224f8c38d1515 0xde26f9c07500f6 0x37de3198df588c2 0x330421a4df98486)) (q (w 0x34c6248d169983 0x346616e8d189bf7 0x245a6fec69d12e9 0x21da15bc873056e) (w 0xf5c1bc4dff96c6 0x222c16088729c03 0xb0400442cb8596 0x380e27a87ae90e7)))) (q (q (q (w 0x251a369c6d30729 0xae648b82af0572 0xc6a4a3c78b1469 0x1e2c5c9431b8f16) (w 0x107e3c5841e946b 0x2d52582c78b1609 0x1e2c1974b558f16 0xc763c5831c865f)) (q (w 0x20325c9c78b1811 0x1e2c5cc480d8f16 0x5ae3c5816a9733 0x3412093c78b024d) (w 0x1e2c1924c098f16 0x5f63c5817c864b 0x9ca031c78b00c5 0x1e2c19142738f16))) (q (q (w 0x2b1e3c58ac68647 0x55a198c78b0661 0x106c24041578f16 0x14ae216852a8903) (w 0x1e2e31682ef1529 0x34160a98d070695 0x152e2af854b1301 0x152c44e85491151)) (q (w 0x260423589b28a97 0x38162688cc09a0f 0x381e0a9869b06a1 0x69463d4e09842e) (w 0x383634889c09c17 0x2712707c12f054d 0x2792708c69d0d4e 0x13925f4ce1117d2))))) (q (q (q (q (w 0x9c1b54e119ace 0x274435389bc9c27 0x2f8634d8be09c2b 0x9aa70bcbc31529) (w 0x114a70cc025004e 0x2c7270dc0250052 0x37146f44b1d8ac6 0x2d5a6f4c63f057e)) (q (w 0xabc44a4e1d8d3e 0x18dc12185f29c3f 0x388e05280d69c43 0x276a58ec21b1639) (w 0x13446944e25941e 0x1c0c28a4487890e 0x11fc2688a910c9e 0x13de350862d09ee))) (q (q (w 0x2c9a381c24316e1 0xdaa548c4d90b3a 0xe161c28b7187ae 0x2b9e573802706dd) (w 0xa9a694c3850a4d 0x370c0044e2785ba 0xcac12182749c53 0x38b63c886509c57)) (q (w 0x2da717c69f0c9d 0xabc48f40b7824a 0xabc48b41259272 0x38ce2d081e09c63) (w 0x21c271acbbd01a5 0xade15b82bf055e 0x14ea15cc2470571 0x29444654e378bae)))) (q (q (q (w 0x38e616e82ef122e 0xe1271dc2ff122d 0x150271ec62f0c62 0x86c6754e3f99a6) (w 0x267c231897899d7 0x116c237897a9c83 0x2a341a84e419c82 0x43e1b6810e9c87)) (q (w 0xcbe230832f16a9 0x353a33cc6790ba1 0x2e640e54d4f89b6 0x391616d864c9733) (w 0xefa723ce1b06d5 0x5643e44e4986d6 0x9cc0e44e4b82be 0xdb460442738346))) (q (q (w 0x2ee62b38bb89c9b 0x141a2d6cae70b59 0xafc43b4ae7896a 0x24ec14988a29c9f) (w 0x394e3578c3c9ca3 0x2c1272ac09d1629 0x1d4c52d4e5782b6 0x396e247896c9cb3)) (q (w 0x1cda3b0c2110ec1 0x397e52d8e5d9482 0xde2730c49b11fd 0x90c30c8e638c66) (w 0x90c2308e610012 0x38472b4e618c32 0x2d9c30389a69caf 0x399639b87f31426)))))) (q (q (q (q (q (w 0x3994733c607133d 0x39945f58b489ccb 0x126c30c8e61122e 0x399630388a09cc3) (w 0x3992734c5ff115d 0x126c066849b1cc2 0x2fac5848b429cc3 0x23842ff8e6591de)) (q (w 0x126c66986191cc2 0x181c4d64e6192ba 0x398624d8e6111e2 0x2742735c6071341) (w 0x1a242814e6d8c06 0x396c730896c8a07 0x68c30c8e3e9cc3 0x2a9a71fce6112da))) (q (q (w 0x180c3d14e61812e 0x2dd452384429cdf 0x17fc4dc4a4789da 0x334c5848e6e9ce3) (w 0x22fc59589aa9ce7 0x1bcc2ea85810afa 0x10040a68d170f3e 0x21f42768cf10436)) (q (w 0x267c45089a71346 0x123c11f84591ce6 0x128c669849b1612 0x1e7e251894d0d1a) (w 0x2c243cf8e6d1359 0x39844ae8cd30936 0x1e7c1c989388f3f 0xe4e24d8cd31612)))) (q (q (q (w 0x38da3cfcc411355 0x273a71bcc3d0c32 0x26aa736c5ff0c06 0x38dc7368d5f9abe) (w 0xe4c6698e530936 0x38de15682568727 0x1cda736c6330c99 0x232c48b8211157a)) (q (w 0x1a3449482eb05ae 0xe4c4b64929855a 0x35ec64e43939c7e 0x38fc1c98abd8346) (w 0x2d9c48b43938c32 0x22426bdcb1b11b2 0xae44774e1f9c3e 0x50428342b99976))) (q (q (w 0x38c671888d89977 0x38fe44882c1115d 0x2d1c47782c51165 0x39ce27d8456968f) (w 0x39d614682951121 0xe4a73bc59b0d89 0x1cda73cc8d90bf6 0x1cdc45b4e7b94ce)) (q (w 0x17d44774e7d9182 0x26e439b892a9cff 0x39fe2fd8e7e9d03 0x1b44063820b069d) (w 0x3a0e17f8a5a8417 0x3a1643f873710e1 0xbfc30f8a1b14b5 0x3a1e2fa888a9437))))) (q (q (q (q (w 0x3a265338d8b12ad 0x11020d9c3eb0365 0xc2465e43eb89da 0x142410c8bf8997b) (w 0x249258ecb1d07b6 0x52c3874bf985b6 0x1c3e66887ce8297 0x37da668ce611cf1)) (q (w 0x296c48b4df7847e 0xa5444d4e6190ee 0x9bc17b8df71cc2 0x5344354e8b847e) (w 0x3a361a4834b0422 0x39ca747c2ad05a6 0xca41b683d106de 0x8fc05d826f08c2))) (q (q (w 0xd2c0a68e868653 0xca431e4e738d0e 0x11843eb8a131d16 0xca6343823f0176) (w 0x18f64a68bb91135 0x3a462fa85f91355 0x257434383290c79 0x39e42468cd10726)) (q (w 0x17e44d643298c32 0xca61c984850652 0x18f645187371129 0xbdc6fb8e61052a) (w 0x1a6411f861904de 0x1f5c50987cf14ce 0x3a5610883509d27 0x53431e8e97852a)))) (q (q (q (w 0xbac16b8e7d1d0a 0x3a4c06e8d91055a 0x284c3e78a670d32 0xb1c739463d8fae) (w 0xe4c14a88770012 0x9bc17b87d71426 0x39ce73c823f0c32 0xbdc7398b751145)) (q (w 0x1a6411f861904de 0xca431e87cf14ce 0x18f61c98e7919a2 0x18f4739c0dd04a5) (w 0x267a31ece79047e 0x299c6c5897b0932 0x159c2fc8e610ea6 0x1a6422c82950c3e))) (q (q (w 0x1fcc5098e8a9d27 0x3a4c45188950e6e 0x186413782f71bee 0x8fc7398699047e) (w 0x159c24c89869d17 0xa5430f8e910bea 0x22ba749c69908b2 0x3a2c7498e998bea)) (q (w 0xca46688e790c7a 0x37dc73043298726 0x8fc30c826f05ee 0xbac74b88ce8c7b) (w 0x18f406e8d91055a 0x22340a682950d32 0x18f42fa89e48c7b 0x26b231ec7d71426))))))) (q (q (q (q (q (q (w 0x159c2fc89890932 0x22c414a863d0c3e 0xe4c22c86990652 0x24c44ae8cd11cf2) (w 0xca430c8abc8653 0x7fc0d443299cf2 0xd220ffc275054a 0x23821c9c2bd0422)) (q (w 0xafc435463d8bf6 0x21b2458c393111b 0x3a3445888b30586 0x233e2fd886c9163) (w 0xd2c15bc2b711a5 0x9ba55ec14d14b6 0x15544d246db8db6 0x22ea668c61f0bf2))) (q (q (w 0x13926fbc8d90726 0x17ec4714e619b16 0x39e439b89169cf3 0x3a3673b864e9d17) (w 0x37de3eb8a131bed 0x22ec46c82bd03c9 0x37dc17b82a5039a 0x193c2ba86c50b36)) (q (w 0x136c31982dd0ca2 0x267a0e6c7d70e62 0x17ec47441e58bf2 0x7401084468b37) (w 0x37de1088bf28e63 0x3a6e442838f10f1 0x3a763e78a671b15 0x13b44428dad10f1)))) (q (q (q (w 0x193c2c986c49d3f 0xfac4ab4ea18ca2 0x13b42724ea386d2 0x3a9e2fa89aa9d4b) (w 0x267a0ffc24303fd 0x21f2754c9b70936 0x3912755c8890936 0x17fc4c34e458c66)) (q (w 0x25b424d88209d5b 0x1b6c6df4eaf8c0e 0x2d947574eb18486 0x18943578b4a9d5f) (w 0x126c41e88e111d6 0x23a4247860f0946 0xca475788ed11e2 0x250a478c95d16ca))) (q (q (w 0x24e445c86250bfe 0x126c49d8eaf9266 0x3ace247860f0946 0x1b6e05d86db1939) (w 0x3a0c4904eb5847e 0x36c45408eb510fe 0x1a3466887d71426 0x3a0e22c8421052a)) (q (w 0x53474b8b2b1181 0x474741861b10fe 0x1f5c5098db1047e 0x108414a868d19a2) (w 0x53474b4e8388b2 0xbac16b8e7d1d0a 0x3a0c21f8a63055a 0x1f3c3eb8a671426))))) (q (q (q (q (w 0x1a3422c829519a2 0x1b6a741cdb10842 0x1b6e11f89b70c36 0x53436d8929049d) (w 0xca46d88e831112 0x3ad236dc8f1047e 0xca42fa89b90c36 0x17fc4f04e8391e2)) (q (w 0x1b6e36d85f91d6f 0x286a75cc211117d 0x26cc43f89210aaa 0x1a3422c8a811d6a) (w 0x230250dc2951b62 0x2fcc6c8821105d6 0x267c43f85550136 0xa5450d861b1366))) (q (q (w 0x286e08e8db108b2 0x3ad64db84851351 0x26c4104a1b9436 0x3af615682511d77) (w 0x269445f85551bed 0x36c443b4df7852a 0x8445338e7c9d7f 0x187c5f98ec18f9e)) (q (w 0xb5c6fb84990cee 0x3afc75d8d9105d6 0x3af43468459052a 0x24a46c84677847e) (w 0x26a4755809b029a 0x36c450d843f0cee 0x286e2fa89b88cef 0x23c436d86771d05)))) (q (q (q (w 0x3a0e36d8eb50652 0x26ac1638da910f9 0x8fc1568c01055a 0x1cdc16a89169803) (w 0x23341698e809b53 0x3a1c0a68e971472 0x3a9c04d8d911b52 0x299c50987a11802)) (q (w 0x3a4c3e787d70faa 0x13b421f868d08b2 0x36a622487369803 0x13b416a8eb5922e) (w 0x5346918a389d7f 0x364475f8eab1a47 0x26a44c2809b071e 0x30044ea89e115a2))) (q (q (w 0x1b6c33b8e8309da 0x1a34478832908b2 0x142c2d883c28cef 0x299c3d0829d0cbe) (w 0x8441a687530eb6 0x356c53182eb1182 0x25ec43f814d0982 0x47441189571366)) (q (w 0x128c247868d08b2 0x2a0448b82ff1b62 0x2b460a68db88db7 0x1fc438a83eb1d36) (w 0xbfc36d84ed0e6e 0x11646d88a81122e 0x39c236dc4a30d1a 0xfaa600c6db091e)))))) (q (q (q (q (q (w 0x275c4c38715071e 0x245c39b85ff0fe2 0xfaa6dcc23f01a2 0xe3c0a684c10f0e) (w 0x275c4c3888b1d07 0x30042768db90bfe 0x128c34684590db6 0x5341088b168db7)) (q (w 0x36c4175887d117e 0x8fc0688eb49803 0x348c43e4db989da 0xe3c60089ab1b72) (w 0x298c4bc89a509da 0x128c24d86db1d52 0x116433b861d091e 0x19de34688f10652))) (q (q (w 0x1cdc44a82d71d31 0x3644276838f0892 0x126404d88a3113a 0x11642fc88a1090a) (w 0xca433b88a911e2 0x245c54087468db7 0x110452287ed0e6e 0x228c44e84ed071e)) (q (w 0x22b424784a30936 0x116433b88a90db6 0x19de4ae88f10652 0x8fc2fc8a291271) (w 0x251236dc67711e2 0x24f44a086db1d66 0x95a33bc3290cee 0x17e44f146db85aa)))) (q (q (q (w 0x28a44d647478cee 0x19dc478823f0e8e 0x20fc11f83788e8f 0x26b4187860f1786) (w 0x23c433b87470936 0xdbc09c87c8861f 0x395c10080e9007a 0x186c230826f04e2)) (q (w 0x16c408341398176 0x41e346865f053a 0x115e273836f08ad 0x19de21085f91649) (w 0x20823a3c28d11b1 0x56c07448f1890a 0x176c46f4c01807a 0x3fc32886c50f92))) (q (q (w 0x298431982dd152a 0xdbc3e640ff89b6 0x29861c78da88f9b 0x2a5646d88d311c6) (w 0x3fa691ce3b1579 0x2ab207fc0991802 0x1e641ed8d710296 0x19843c2814d0612)) (q (w 0x11042d885b510da 0xe3c67180ff0892 0x154c24288e3152a 0x237447488db11c2) (w 0x11642fd880311ae 0x19dc346830f0652 0x19dc4788e7881ff 0x19dc4aa80ff09da))))) (q (q (q (q (w 0x20f45cc88ea81ff 0x18f2478c5fb11d2 0x2e407188f10932 0xca407f80250176) (w 0x112207fc677061e 0x3fc73f48f1871e 0x2ab42d88c9081ff 0x35c40a583db060e)) (q (w 0x284c3cc834b197a 0x13b4346878d0f0a 0x13b41c78441029a 0x2556276838f0892) (w 0x25b2530c4ed14c1 0x4e207fc93101fe 0x35a209cc23f012e 0x52c29a8d6d023e))) (q (q (w 0x1e84378834d0666 0x12ec1568a811426 0x1fcc3f887ef098a 0x19846ad8a631356) (w 0x21f42a9814d0bea 0x262c40f895312f2 0x1a3422c85f9134a 0x80409c845705ee)) (q (w 0x9c4137839b031a 0x186c242848d08c2 0x4e611f830f0652 0x9c62fa85f7139d) (w 0x299c6228d8b1371 0x8fc51484a4861f 0x222a09cc0ff0272 0x12645b544578bfe)))) (q (q (q (w 0x8fc739896d0272 0x3fe4ae893101fe 0x21fa09cc76b1395 0x313225dc8e3057e) (w 0x23aa262c0ff0936 0x13b4741483d907a 0x238c46d88e110da 0x123c2724a958d1a)) (q (w 0x208456888769733 0x25c06e85c105ee 0x2a9c346849b08b2 0x3abc4a040dd89da) (w 0xca42628b9901ba 0x3fc24d84a30c1e 0x279206ec97512ba 0xaf474a40ff97d6))) (q (q (w 0x17c41b68b408653 0x285e2758a16898b 0x3a5a568cdc310f9 0x22ca5a0c14d0586) (w 0xb0c32786511cee 0x4b40754b99855a 0x10e425683b309f6 0x106c1cd8451086e)) (q (w 0x3ae05d861b1516 0x119439b8c6b0c3d 0x118c4aa412d8d1a 0x13ee30088ec8767) (w 0x2d9c71c8e2d1195 0x1cdc3f98a1314a2 0x37145bb87e1136e 0x26a431f868d1112))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc07589b692ab 0x41455e875314ce 0x26a4476868d12aa 0x19424aac91705fe) (w 0x300626d82ef0fc2 0x3bc07680711609 0x19da582c61b0176 0x3932622c821048e)) (q (w 0x2d7a635c61b0176 0x363447682431b1a 0x31ac4714b5f8486 0x39d44698555025a) (w 0x1c8a635c0dd1122 0xa5466888771d82 0x1c8e346852d0aaa 0x228c17f814d1b75))) (q (q (w 0x1a34391889510d2 0x22846fb887c8e47 0x117c15682eb0e46 0x8fc6d88b0504a2) (w 0x117e29680dd18d6 0x22244db814d1251 0x8fc6d88b0504a2 0x2d7c22f88ad11da)) (q (w 0x26a222fc0dd188a 0x117e22f8e911d6e 0x17e42fd8ebb11c1 0x2e6222fc96d08be) (w 0x17ec436814d15ce 0x13b43ea87a10c66 0x1a3430f81cd1cf2 0x374582855508be)))) (q (q (q (w 0x1c8e1218d8d1cea 0xecc0a68b1d17e5 0x32f42fd88dd10da 0x13b4398872318b6) (w 0x284c3d08e791d46 0x1f5c3ea81cd0f0a 0x117c346861f0f9e 0x363473a80dd160a)) (q (w 0x39e20e6c5550486 0x37458281cd08ca 0x73644d82431b1a 0x53451c8e971199) (w 0x1e8450d84ed1d0e 0x187c3eb87d51426 0xece14a85550d1a 0xb4c1d984651435))) (q (q (w 0x39fc12880d1055a 0x3a6406e8243160a 0x2d92068c96d039a 0x25b4068845f0136) (w 0x22442aa812c81a3 0x7362fd88e311a6 0x3740758aa71cea 0x3ae068845f0a5a)) (q (w 0x9ba1d9ca511181 0x2ec20d84c51a42 0xacc15b44c58c36 0x39d426281cc856f) (w 0x117c06e80eb0136 0x13ec4f040eb81a2 0x1084476828912aa 0x73655380dd0a5a))))) (q (q (q (q (w 0x13141448e5f136d 0x26c04c88ed1112 0x22b448b82ff039a 0x1a3422f80d101d6) (w 0x27dc55640d181ba 0x34449840eb87b6 0x16b44bc40d192ba 0x158c58c8acc839b)) (q (w 0x131616988cc88bf 0x13ee121825316c9 0x39fc06e8b7716c1 0x234c39b88e28b5b) (w 0x233c2d68e8a8e47 0x16b63e78a6709f6 0x1a342d681051a45 0x1f5c50984fb052a))) (q (q (w 0x1d741a545ad954e 0x53415b84e705fe 0x2e6c43b84511232 0x17e40e68b150836) (w 0x186c3468bb9052a 0x3742cd8e7f0176 0x3462d684fb01a2 0xe0c5098d7b0a45)) (q (w 0x1c8c46d88e70fe6 0x1a345dc85fb0bee 0x34473f85f90c7a 0x226c55385ad09f6) (w 0x233c5098abc81a3 0x198a0e6c68d0fae 0x13b44d944518b4a 0x2d9404d8b6a89f7)))) (q (q (q (w 0xe4a068c96d01a2 0xa2415e817f15c6 0x34606889308b37 0x136c60087e11d19) (w 0x25722d6c09905de 0x22e446440d181a2 0x302231ec8c1117a 0x181c4d248cf8176)) (q (w 0x86c1ee492991d2 0x183c06e862892ab 0x104c1e040d181a2 0x221c45c88788827) (w 0x2646004aad910a 0x26cc4aa89b495cf 0x2c6616d88b2960b 0x29d2573c79115cd))) (q (q (w 0x18f44634a7588b6 0x2c760f289b68c7b 0x2c6c5afc8b91299 0x2e6e31982dd0c9a) (w 0x249c5f9c28d0259 0x2fcc48c492793b6 0x2e6c49388b9130a 0x246658e89290d8a)) (q (w 0x26da493c83d11d1 0x298448b4b1d96c2 0x39045b08a61930a 0x2c6a494c929163a) (w 0xb74326896d0a9a 0x1b1448c89290c66 0x16341c2454d924e 0x10dc3f0841d0c96)))))) (q (q (q (q (q (w 0x153404c84db1a9e 0xe6c4678a0f0d8a 0x2bfc4e6454d81ba 0x36fc199454d8a9a) (w 0x9c02e805f1c32 0x10458646c5804a 0x1b1406e854d0fc3 0x17ec4b6454d81a2)) (q (w 0x52c18480ea9233 0x16c42da87990cc2 0x23c40a68ce30fbe 0x21b44fa8553071e) (w 0x235c46e88e911b6 0x13b434688ed1006 0x233c27289190297 0x15343f080dd0736))) (q (q (w 0x153606886c501ba 0x2be2467c51d1685 0x1f822a6c54d0c0a 0x26461446c58d8a) (w 0x19140ae83868fc3 0xb745cd89db1d42 0x26144db8a611172 0x2d8472089d5139a)) (q (w 0x17a43f0861b0bce 0x39220aec0dd0a9a 0x1f845b048f1906e 0x10447880dd0bd2) (w 0xe7406880dd02ba 0x3ba0aec54d0c36 0x233c0ae40ef8046 0x15342f480dd0fc2)))) (q (q (q (w 0x17ec0a588e282bb 0x2b7457f414b8c36 0x3745b5814b0082 0x153430d839d01a2) (w 0x22e4712414b82ba 0x233e0208adc82bb 0x26dc592815d130a 0x3740a589d5139a)) (q (w 0x153430d839d01a2 0x3445f2896d0bee 0x8c1b5414b9262 0x25b40a58e7e82bb) (w 0x52e06e8a7d12ba 0x268a2a6c60f14d1 0x26a2478c9cd0bf2 0x23c647886030bee))) (q (q (w 0x1b14068492998f6 0x27ca362c92901ba 0x186c1ce83bf1c26 0x37406889290d8a) (w 0x8fc0688a29165a 0x10463d46c58296 0x28a406886c511e2 0x37453e814b047e)) (q (w 0x17e445640d192ea 0xc2c3e740dd9142 0x1b162fb89068297 0x23c64a285f91271) (w 0x23ca530c2ed1d6d 0x243a56ec30505fe 0x52a57fc90d0bea 0xac448b4b0d860a))))) (q (q (q (q (w 0x6341e44b1d9176 0x25b2592c25f0793 0x2c45c24b2d96d6 0x39125cdc25f04c2) (w 0x320c1f54bf38b3e 0x297a600c38f1766 0xf2465b4a5f8482 0x30261088d1a8793)) (q (w 0x245a614c4f5137d 0x14043304c458c66 0xeac1d481af069e 0x48e3c181230dde) (w 0x25b2280c6771041 0x1a144a246778bf2 0xbb412b46ef8d1a 0x302432388be8f07))) (q (q (w 0x17e43c18ea698b7 0x298412b4c6b812e 0x140404b8c6b1352 0x1b6e04b86da8a03) (w 0x24324d4c2411b19 0x2512530c27d052a 0xa1653088f5050a 0x25163058beb1611)) (q (w 0x242c2c986af0c99 0x23ec4a289091172 0x23a43058e6494c3 0x139430388db1932) (w 0x2e6a635c63f060a 0x6f44fd80370062 0x61c390873f148a 0x33c44d1821b1816)))) (q (q (q (w 0x182c5f58b09134e 0x267c4bc8c99134a 0x31ac47089531316 0x1e0a605c30508b2) (w 0x123c6058c6b812e 0x302e47c8cd30946 0x275a641ce6711c5 0x17fc4c38c0109ea)) (q (w 0x2d244704c01860a 0x30066418c0119a3 0x2dd43f98a1318b5 0x25c6d185791356) (w 0x23e41828c0b1802 0x128c24784590d1a 0x31ac46a4c0199a6 0x14040688c01019a))) (q (q (w 0x3446008939068a 0x1c02066c89b0a02 0x9f404b89010f06 0x344066889b1a3a) (w 0x25c3c183448a03 0x361c280893911aa 0x3364ae80d1019a 0x26da1a2c60b17d5)) (q (w 0xe1421d45019cf2 0x3a843df85ed0c62 0x23562fd8b448877 0x10ec46a8af911cd) (w 0x121424d850095f3 0x245c72e8e38968b 0x159c0964c0185ba 0x30042fd88db11a6))))))) (q (q (q (q (q (q (w 0x1bbc57c82dd168a 0x126c24c809909b6 0x1e0c44d8d1d019a 0x234e066809901a2) (w 0x2be673f860113c1 0x39fc4764b458936 0x23ca5a2c49b168a 0x23ec2b3812d18ee)) (q (w 0x121424d890d1206 0x286c4db4c018932 0x302e242849b1437 0x1c3e182870f1d25) (w 0x245c4ed82b519bd 0x27324edcc311466 0x232c4e6c9db0bfa 0x2dd43f98a131812))) (q (q (w 0xc14605870f13c2 0x1bbc04c8b451802 0x3a6445649db8936 0x2d1414289da968b) (w 0x33424d80d111a6 0x17ec47248d39262 0x126c4e180990f06 0x27124edc8d3019a)) (q (w 0x234c4e189db0bea 0x23e2066c0cd0936 0x7c13248d381a2 0x28cc75c49db803a) (w 0x24dc50989a7069e 0x268c5dc814d0fae 0x17e42fb897910fa 0xa143468459091a)))) (q (q (q (w 0x794469830501a2 0x6c430f41e5819a 0x1d1452e834f04be 0x362c3f987ed1426) (w 0x7942fc887d029a 0x344142868d08b2 0x25b406688d3060a 0x326427a888483cb)) (q (w 0x21bc43f8879060a 0x123666984a3091e 0x240a49bc4ed1ab5 0x53434689011b76) (w 0x22fc55589a69803 0x84410d82ad0c66 0x296c1a7834b122e 0x2b7c4604c0b829a))) (q (q (w 0x25144d98afd0422 0x180c6ad84ed1362 0x2bf60a6868d0982 0x2bf44cf8d9f1815) (w 0x241a57ec68d1802 0x234416b8a610c06 0x240448186330c0e 0x123457e830515ba)) (q (w 0x334c251848f08b2 0xe3c27a8908891b 0x29d43cc878507d6 0x21bc48188fb09da) (w 0x1164246827d1202 0x334c251848f0d1a 0x115e22b8eaa891b 0x13042ff89371371))))) (q (q (q (q (w 0x25e2530c14d0d1a 0x1a34530899f0f3e 0x123422b8d95060a 0x79430e848f0946) (w 0x796066845901a2 0x37424789371145 0x21a418284c1029a 0x1a340f288931142)) (q (w 0x376066845901a2 0x14da0f2c24114fd 0x155c1f58457999a 0x13d44a08193071e) (w 0x128c669893b1266 0x23d444b88f1091e 0x37622c80d101ba 0x123610882c30691))) (q (q (w 0x52610c8149069d 0x3744d085f91385 0x27046f5816a8f3f 0x2b6c49148978c7e) (w 0x225e13e889718ca 0x654478ca1f196d 0xb5c17589231186 0x26f247ac27d060a)) (q (w 0x64c47a88970c06 0x23d61208e62912f 0x26fa44bc8971851 0x27044e283451932) (w 0x24ce182868b0d02 0x24cc2ff88971389 0x26bc4be8e6b11ca 0x1e7c24784a319a6)))) (q (q (q (w 0x2414452893d1342 0x2ee206ec0d101ba 0x21e4182879f9d3a 0x21bc755886910fe) (w 0xb5c21d86c4912f 0x234425a890f0136 0x1e842fd85071472 0x2ee409687d511e6)) (q (w 0x240c47d84ed0ace 0xa140a686ef121a 0xafc3198b98825b 0x12d4509834b157a) (w 0x13b46c58d5b0fe6 0xc140a686ef0a02 0x86c6768d168a03 0x13943cf896c8d8b))) (q (q (w 0xd2a3cfc3050dde 0x12d4509843b055a 0x356c4bf89338fe6 0x25ec27685f71b16) (w 0x140404d879f130a 0x4b41828285029a 0x33421086ef112e 0x37424d84850932)) (q (w 0x2782280c0d108b2 0x286c38789851882 0x116409683050a02 0x126424d86ef112e) (w 0x33406e8421090a 0x24cc453412d81a2 0x26c2fb8d8b1ab6 0xa0427685fb1122)))))) (q (q (q (q (q (w 0x22b44518b45060a 0x225c0a6812d1126 0x1084066845901a2 0x126c3778499090a) (w 0x64c1bd40cd81ba 0x2574066893081bb 0x4b62f5844c819b 0x318a035c06b0a15)) (q (w 0x3144130444d9422 0x1132377c5f10a03 0x13b453a444d943a 0x2edc39a82208e1f) (w 0x5aa02ac06d00aa 0x1f9c3cc416b8d5e 0x88636a84230a06 0x882281c0971351))) (q (q (w 0x5040aa8b590b52 0x15943628401150e 0x88613e83050d1a 0x198c3f786f102cd) (w 0x13d20b3c3050b56 0x140c46c473584ce 0x8840e745038c0e 0x86c46b88dd11d2)) (q (w 0x88604b80ec839f 0x73c5da846f11b5 0x2d40d941cf91d2 0x238c22d83eb1736) (w 0x88446b88dd039e 0xd3c09d814102aa 0x1c4c509821b16ce 0x2efc4ed87f10e2a)))) (q (q (q (w 0x6345c780a51766 0x19843f98745196e 0x2d613e83050d1a 0x50617682ef1165) (w 0x73e4748bfb11d5 0x73c3cfc09704ad 0x2ecc05a86070282 0x1fcc509874514a2)) (q (w 0x33428189170cc2 0x234c13e83050d1a 0x2aac46240b5965a 0x1fc00347e79396) (w 0x225e61c839a800f 0x9420caca830329 0x25c6804933812e 0x24ee63f8628926f))) (q (q (w 0x13b413e868d18ca 0x24dc0e7493d922e 0x73e30686ef1766 0x29440a0879f11b1) (w 0xc140e78a1d0ea6 0x1abc66141cf84fa 0x238c4da82ed1266 0x140c48b893d039e)) (q (w 0x2d427384ed0c0e 0x2cb4469868d019a 0x2a7c47440b59042 0x140e36d88d8839f) (w 0x1bbe65b8a4b0cc1 0x1bbc48b86db1695 0x9f4182868d0326 0x250661c89d6927b))))) (q (q (q (q (w 0x334303893d0bfe 0x24f605a88d3165a 0x13b46d180cd14ed 0x24f605a8b2d127a) (w 0x2d2447080970c8d 0x1fcc5098c09117e 0x26ac13e83050d1a 0x261653b899e812f)) (q (w 0x2d449e809716ea 0xc143468b2d019a 0xd3a04bc87711a6 0x2d610d85ab0ede) (w 0x240c48b860d11e9 0x1e841a6870f0566 0x198c3f987f11426 0x534346821b0b56))) (q (q (w 0x2b5c485476f9012 0x30e4484476f8ede 0x79456e476f8ede 0x1c0430388d10ede) (w 0x40a3b7c0d1019a 0x29dc48141038262 0x344480876f09da 0x4c604b8b2d019a)) (q (w 0xd3a0b3c16712d1 0x534346821b0eba 0x274a3aec27d060a 0x2b5c0b3875d1872) (w 0x396448b41678d1a 0x946c288f5143a 0x1d76306827d014a 0x23d448b88f114b5)))) (q (q (q (w 0x18343ae844f0052 0x64c63088eb136a 0x139c13e83050d1a 0x181c56b893b09da) (w 0x13b44c2816709da 0x1c3c616416782ce 0x9f42ff830b0f32 0x17fc4a0868d060a)) (q (w 0x1dbe61c89a48ebb 0xd2c3a98a1d1766 0x59c3ae89ab058e 0x534098830504fa) (w 0x1a3459680cd012e 0x1a346ad40979136 0x982098c4c1029a 0x25c49841679a1a))) (q (q (w 0x1d763058d02812f 0x3122478c5fb1219 0x275465686610c2e 0x1d4c0c98a1d14ce) (w 0x37a40a6834b13b2 0x1a3421085fb1112 0x2ddc47883050836 0x3446c38097019a)) (q (w 0x26165bb8876927b 0x22b249ec93d11a9 0x24f649e89c38bf6 0x2be2091c1910245) (w 0x24f649e89d5848e 0x232c0a685ad1111 0x1fcc50983930696 0x17ec6f489b716ea)))))))) (q (q (q (q (q (q (q (w 0x108406888f1060a 0x25c06688d50d1a 0x270c49e80d11b0e 0x13341c245ad93aa) (w 0x18cc4928b3903ba 0x23a40e688b11a26 0x7363eb8a130d1a 0xab40e6809b04a9)) (q (w 0x284c52d834b069e 0x5345bb868d0fae 0x23a428b88da839b 0x13c43b2820a83bb) (w 0x244c33080210722 0x1d4c3f685370292 0x287439f814d0de2 0x2ecc5dc88770e82))) (q (q (w 0x1a340c98555161a 0x386c1e94021860a 0xe141c189810c2e 0x26c21b8439099a) (w 0x1a340e68bb903ba 0x844c287a30836 0x25b42fb88f9060a 0x10fc2d680d1050a)) (q (w 0x226c04b80cd16ee 0x233415a88b68043 0x7365088b1e8293 0x1e84130812304bd) (w 0x28745338a130e26 0x52c3e787d70faa 0x261c23b85671772 0x10e425a83710706)))) (q (q (q (w 0x9c42fa809b086e 0x48e182868d1cfe 0x25b20a5ccbf0cc1 0x3441428aff0246) (w 0x25c20d843f019a 0x371a010c89b0042 0x30c475088b51682 0xb5c319890d0c7e)) (q (w 0x29444a88acc8247 0x187c47988fb0ac6 0x284c52e81231772 0x1a3421087f30fda) (w 0x241c04d890d052a 0x371c3d08a7283bb 0x48c750875b096a 0x1cdc479863305ae))) (q (q (w 0x26c2fb890703ba 0x240c46889ef09da 0x1084068890d1126 0x842d6868d012e) (w 0x136c21d41238c7e 0x117c46d41dd85da 0x1fb452e8bb90c3e 0x1a34471846516ea)) (q (w 0x11946ad420b860a 0x3a8425a84e509da 0x21dc0a6863305ae 0x398212ac68d03ba) (w 0x245c52d875314ce 0x26c0ee887704aa 0xa14182868d0416 0x33ea0eec5f701a2))))) (q (q (q (q (w 0x187c0c881b30362 0x2ecc4fd84411772 0x1d1438a8a5d04be 0x1fcc3f887ed1426) (w 0x646276846516ea 0x17dc0ee89b11056 0x842d6868d012e 0x3441428123060a)) (q (w 0x6c63468e5e8247 0x48e44d812312d9 0x17d441c81911371 0x6463468aff060a) (w 0x3024465809b1399 0xd2a0d9c3050d1a 0x6ca0eec14d058e 0xc145ba87f31426))) (q (q (w 0x24344f089b711da 0x2d1434682850322 0x3442d680210246 0xc142e14021812e) (w 0x1d4c52989848247 0x34447c83050246 0x84306841b0d1a 0x48e46c8097019a)) (q (w 0x26c3138a6f0ce9 0x347409141918c1a 0x25c06680d10322 0xdbc3f041238042) (w 0x1d4c53386c68323 0x6442c883d68367 0x19441f287e1083a 0x353c31982dd09b6)))) (q (q (q (w 0x255c00880948323 0x32b46c581e700fa 0x63c50e8a670e5e 0x1eec3a98755003e) (w 0x5fc1c982bd0b36 0x15d40c888bb0422 0x41426d82dd0ca2 0xc143468421018a)) (q (w 0x40c15440118c66 0x31fc15d407d854a 0x2dd432f818d1366 0x28745338ce11766) (w 0x21da04ac3050d1a 0x4404a875314a6 0x3762008c3050d1a 0x2d9c57388c912a2))) (q (q (w 0x181404a87530726 0x1a343f084db0bda 0x2212081c917060a 0x13b45fd86ef0326) (w 0x294c5b3887f110e 0x245c08180950ea6 0x33446983050022 0x48c010868d012e)) (q (w 0x25604d89a88023 0x31ac437410391b2 0x64648188d10362 0x287427687530765) (w 0x1a340c98bb30dde 0x17c449b88d88417 0x31fc53442558fc2 0x21ac5098a5084e3)))))) (q (q (q (q (q (w 0x9c439b81b10fe6 0x95a138c68d0416 0x238c14ac09b05d6 0x6c414a886c8577) (w 0x64412a82710576 0x44081891715ba 0x8404b80cd01a2 0x259455540118246)) (q (w 0x22d448582eb0d5e 0x284c1a682110436 0x21bc3f9814d0566 0x245c56e8c6b0e6e) (w 0x9f468e8903012a 0x33406881230022 0x226c010868d012e 0x3f41e381da8023))) (q (q (w 0x40e3008008812b 0x183453441238022 0x202468f88d08323 0x25c0c8802083b7) (w 0x64c377891684ab 0x23bc4a084ed0db6 0x30e446342719372 0x252105c3050416)) (q (w 0x2e3c14f82a10162 0x1ca43a2874f031e 0x1b9c3f986ef0e0a 0x200c46e872309da) (w 0x191c182868d11c6 0xd2465e82190416 0x140c48b82b5125a 0x9c404c81051812)))) (q (q (q (w 0x25c0ed830504aa 0x84008812301a2 0x24ea04ac0cd0d1a 0x28745338b751766) (w 0xc1404a820b8ea6 0x1a3406680d103b6 0x25609180970042 0x123448b8c971199)) (q (w 0x956477888b14b6 0x21b2138ce8f1949 0x386c12a81dd1a3e 0x140212ac60d0836) (w 0x2874533866109ce 0x106c30682550ea6 0x3440ed83050d1a 0x26c138891684ab))) (q (q (w 0x26e4477888b0362 0x2a741a542958d1a 0x245c65c8745171e 0x26c5ba82710fe6) (w 0xa540ee886d10fe 0x95410583050d1a 0x48c04a81db060a 0x1a3404b80cd01a2)) (q (w 0x23e204ac0110042 0x256068809504fa 0x48e45786011121 0xd2c052813b0441) (w 0x1b6c48b8cb9171e 0x1fcc50987450246 0x3340c888a316ea 0x22bc010868d012e))))) (q (q (q (q (w 0x25444983050022 0x139c527412381a2 0x2dd433080a51146 0x1d4c50e8a6704c2) (w 0x334091886903ba 0x22bc010868d012e 0x25444983050022 0x118c6d6412381a2)) (q (w 0x10e41c1889d03b7 0x229c61c88a914f2 0x2dd43f887150bfa 0x3340c888a309da) (w 0x4445780210d1a 0x224404d8893060a 0x25406881231b0e 0x76a008c931012e))) (q (q (w 0x2563f880218e2a 0x3182008c01112b9 0xd2a04bc27d060a 0x48e0a680cd8586) (w 0x198a02cc15b00b1 0xd320c8c3ef07da 0x82e10b8be1151a 0x25b2110c1d30785)) (q (w 0x1b428542558502 0x152036c155069e 0x1561a7850b03e6 0x1eba0aac4f11975) (w 0x16420c42718a86 0x10461083c107be 0x23a44a28b4280b3 0x123c2518cd3152a)))) (q (q (q (w 0x2adc3874295820a 0x4b412742bb93fa 0x139c27684e5091e 0xdb43cf88770262) (w 0x234c1828b2d1616 0x39041ce805886e3 0x116456b8a7708b2 0x21e463a887e80b3)) (q (w 0x11bc22d80590723 0x238c63a88da80b3 0x139463a894c8727 0x2cb41b8845b08de) (w 0x16042008c5486e3 0x239c47583b38ab2 0xe3c4748945068a 0x1fbc38a86f307d6))) (q (q (w 0x50416e87230fe2 0x1a3443688e311b6 0x220c1d988868283 0x1bcc74f8945068a) (w 0x3a143f887ef0e2a 0xb5c4b0887910fe 0x334c303814105da 0xece346848f0946)) (q (w 0xf1e596837114ee 0xf7c20c815b01e1 0x308452383c1014a 0xbb40a088e30082) (w 0x33fa0a0cad70d1a 0x21e4523813b0082 0x258410b88b9162e 0x21fc4368887110a))))))) (q (q (q (q (w 0xf1c1ce86070282 0x2cb41d98ad71872 0x234c182868d0022 0xa74110414186e2) (w 0x1e743f6829f0a16 0x1eac4d883c50e9a 0x2fac35785eb18fe 0x255c4bd820b136a)) (q (w 0x13b448b88c11046 0xa5409882d705d6 0x1304156848f0946 0x1a34182814d0c0e) (w 0x82e2c087ca82b7 0x238c47582bb11d1 0x85c07d42218d1a 0x23044da89b3052b))) (q (q (w 0x88409882eb09da 0x56c56b8c3914ee 0x2cb40a0814d0c0e 0xab446983050d1a) (w 0x378407d413186e2 0xbac53b89b51366 0x1640a686070726 0x116c2378ad71872)) (q (w 0xdc4156813108b2 0x234c068868d060a 0x1664988b2d0022 0x106402d81ab1be5) (w 0x5066cf8a528263 0xf7202cc0591041 0xb7417789171292 0x25b20adc2ad1272)))) (q (q (q (w 0x88600481ab8bea 0x2362096c36d0259 0x1642bc42bb9956 0xc140a040599042) (w 0x4c20a0c68d04ee 0x10461083c10702 0x23ea177c49b0263 0x242448589031172)) (q (w 0x126c53587e086e3 0xece55684e48727 0xf1624d8ad71b4a 0x2b5c4d981f51369) (w 0x9dc529875314ce 0x299c6c5868d060a 0xe4c1e28a530ea6 0xbbc1b8830504ee))) (w 0x369456b87b514ee 0x4406889190936 0x1c9c0590d1a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544757697216952384430357348476),(3,17613609697087759711067297850243203076),(4,2064508),(6,2596366326361586457937370323034117),(8,9371954901325375021183),(11,34896852982517152109782214274942659366641993908230),(16,15827770339337037340745),(29,9740205152083120300036),(33,75264524615074624495222936),(34,109962505535640),(35,65289373713512167852130448),(37,1121506819476488249),(38,17114800224),(39,1008909682771492918),(40,316951037621073529475745308713),(41,1153058409308496087),(42,1287482273827652491676708413333347963723849989668900957720472105238534),(44,76775054641742658860474465),(49,64986884071755370049175686),(51,96718788228421268019486729),(52,1008911880453062808),(53,871548476862218111508604395529),(54,58492522502551436845083440972464324625),(55,89464679944441726964629529),(57,1605732),(62,75565907353110007013261468),(71,693273021061321341265286209541),(73,99136086609449551411879961),(74,14130669884555758592073),(75,38690312209626242920931369),(84,1764762774112797123438590556241924),(86,8265006135112823676953),(90,21270224078383899915236427015643275296),(91,3320801272524366372887),(94,628941247846624910751009652919),(95,633902377437122862257838407832),(96,117658348617879),(97,106180229023547274675281792488792834252806),(99,119688341966159519812812806),(100,279803768023152512159233417241),(101,6641399885817031630873),(102,792320313167227027617514520605),(104,1144037463540818073),(106,3300891446510956675535726170888755348957765640),(110,108202661339699891323461673),(111,6494015113553058668695),(117,2157849512194005692042353814227879173568668012131656007686),(119,972861642219094151),(122,17181909207),(123,139104932864201),(124,1736757),(125,2596462900193347027015595561713696),(127,9372067521007771959420),(129,2064437),(131,519972560238955435970054583752681536487430),(133,871548476862200092713994657813),(135,118211795673241),(136,140204443893817),(137,125356540403766),(141,234972378682401629920674220171352545369729375154601990),(142,12282404925),(144,51510160895823749418672850371321397252),(145,792320314347832162433081122845),(146,7822284280641524047925),(147,77380661164108104548483206),(148,130869688240410236721250326),(150,122060287959219),(151,117658147291287),(152,338961118958637128353045748582636823322777),(153,1139543211641413805),(155,74356907868128918665347224),(156,594280740504334594718378745956),(158,792320314938127971691268382745),(159,140754200305879),(160,38386973832963681350492189),(161,1582191373794258791633498526580740),(164,9297996777242667491372),(165,63475018331581814569512828184115527703),(170,871548477969045276132096090143),(171,9445602263283052814470),(173,42041135712960041258125250315202232376),(174,1613961),(177,5192853998051396058752934149816464),(179,314466089676631048810945503254),(181,1139547611097505980),(182,11437233557518107828246),(183,1153060059783069782),(185,257522661737771761182796259363),(190,77378373745326065670398086),(192,32154463422797814247196951712164522093834888527878),(194,2596428236965552775253462702432273),(196,732891939054749633958316810245),(200,1720445434923180094),(202,2596462899285250696242573336748073),(205,10847144907794660253730),(206,172880391634971897449285331096375063085062),(210,140754200223945),(211,100067236446375),(212,126455515512999),(213,2031741),(216,314466089639638481471925583901),(217,794825212963138744776158330934),(220,9187455948034465660956),(227,1121528809709043769),(230,6288118970720094982118748662988855),(231,9445854480805841911860),(232,12655042965143426965591),(234,279807698175895012607900786705),(235,136904298799297),(237,12618036870511575359561),(238,792320315380993947398562054173),(242,16980074677),(250,14093889002892973367358),(254,1144046262788374705),(255,5071211536932491250450796930990230),(257,864791194214916153),(261,2596462900193384091661969431855149),(262,111225898279992141828972585),(265,1107988324952694953),(272,2064632),(275,2150185509078721673959301611405318),(282,117110606307485),(298,136343804387383),(301,1080994217730908304),(307,14362935495),(309,104465886920854),(312,1121527162387873894),(313,609136321915757304187905441926),(316,11437445230550093045801),(317,217896187293811511616619069460),(322,1116998272918429737),(328,626473226376236005192010940587),(330,2596462900193347027015595561689120),(332,626468993623058681417635709084),(334,14093889002892301967407),(337,136905708200137),(347,58035302341031319535329309),(348,9298023806544730660925),(349,12550774836),(357,1135012669683114037),(359,1153058408905744510),(375,41377089716630508721424395568151863449),(381,17114833145),(382,1616840650576674838),(389,15237474509734327803945),(391,1022614642672138302737669955646),(392,7822284277342989131801),(394,118479416146543790589607942),(396,110513871986833),(397,869299743993495686),(398,869299743725060230),(401,77380661164111953040482438),(402,77078208348279411299393670),(403,138549739823144),(404,792320313167200004370482929696),(407,77078097622773474673238160),(408,869292046204256390),(410,1144019321196298385),(413,98960409042969),(416,105565196328985),(417,636375537653852316441526026409),(418,139104932995303),(434,67),(437,1613958),(438,199),(439,1728646),(440,594280739987717656666369171510),(443,1876135),(444,137455463710854),(445,13208332683068834390054),(446,8486367063997740949529),(447,11953940565911115702276),(450,1053968221517553861),(451,1062975420369567944),(452,125358017413317),(453,125358554316997),(456,1121482074894172188),(457,5152358504694332827365807521013813),(458,179227241136199),(460,125358687567925),(461,15436677319),(462,15436792007),(465,2810137),(471,1867829),(472,74357424268861746726633622),(473,594280739987717642372718010396),(474,1121515062927687744),(475,141304224751728),(481,2576128492272047016320048250077190),(484,63476924954843184466416524972635127863),(485,1679494),(488,1794182),(489,1925254),(491,128657491853447),(492,12544182333624384331796),(493,106390194929471083827011616),(494,314470925933212749247818432560),(496,1153054011731583152),(499,1153060609606656188),(500,2576145827663652890332513010057222),(504,1080978823225868432),(505,141304358969456),(506,140204444491989),(507,792320013149394925804010790960),(510,111229994015636605253779504),(515,954863738464469144),(516,12396716465226405969936),(517,12396716473473078755344),(521,8892303531561723240584),(522,1008921229187940496),(523,16712130759),(527,628947897159993720095179522198),(529,123314344747336099095494722),(532,125908645748947),(548,1724930340235698246),(549,12617965620),(550,8377207161709642681213404863463479),(551,999917878962077846),(552,14094388903002306756670),(554,619035913110468662295442735260),(555,1544791853705510950),(560,135252212596871),(566,117657945710681),(568,1026915276597567525),(570,123149664657433),(573,123155503849561),(576,1031445275377049801),(579,9335083949321189236937),(599,9445881518899032973502),(600,121506639347867),(601,111225344855152483302383633),(605,7896017197248293642301),(607,1867956),(610,9298010296295671955500),(612,7139725131523009220402489489694752),(624,1135030266232471708),(626,1753174),(628,2150175607069896720337866078683142),(633,316951037510577733511146037321),(634,1121523314097307816),(635,77078356066362034874646680),(636,1008928926708973726),(637,8486466114052485292127),(648,15369568341),(652,1121531563320549577),(661,1062975420973654229),(663,115457138711694839778885671),(673,1121527164602728614),(674,135255433986087),(677,1035937876733141093),(678,136903493345433),(694,1867901),(699,21103786615272209641360240988515606534),(700,2064469),(703,21269940117222110271084279698156814368),(705,948300457066335173413345624089),(709,1785005566613209172068741805162504),(711,255041944922841808748360679444),(714,77380624486821880127070413),(715,8744788083430233243692),(717,38688024583650032807649300),(723,309519165960682791220285775897),(727,272378244514546306219145355289),(731,13503521126143666995246),(732,732891031327367254858969456648),(735,9408965512754818982063),(736,1121500773102297238),(738,1144045712696983726),(742,126941933718786997387395104),(747,141303419363557),(748,13023824702788266934294),(752,9445872500152691040382),(776,140203907670214),(777,973052003153381909922811265028),(784,105565330546713),(794,792319407653467450361688490009),(798,594280739987717651168811032620),(801,9372054006909886062790),(814,633902378359595186578265948374),(821,2576106206327918440218564139098134),(822,636378258290456873903437832345),(825,77380661402821417538936887),(827,2031701),(828,500938018321198596926175571954483218481200),(839,114852565058374337016070204),(853,3800421132487614603289),(863,141303418986592),(866,174243349176587446110611796819024030277664),(867,945853897755955138313851486262),(868,14499438098204019703812),(869,1825580282690812405835944039596036),(870,14647012050793696116740),(871,14794766178158820032578),(872,14610172612439680614406),(873,252565762539074205341745987588),(874,15089787958356128956422),(875,14351918195407746891782),(876,2892119),(877,102816485187737),(878,3547417),(879,15237402452140289875993),(880,193140408490553001469529890820),(881,3252489),(882,129660245848911147956273160),(883,14462598659850004201478),(884,1878061525001658410),(885,14794640053176776130566),(886,2892105),(887,316951036920097256324116963366),(888,3481959),(889,3481969),(890,136905372737737),(891,131956697890928),(894,3449113),(896,138550679609398),(897,1148553157460549782),(901,3350811),(902,18777536198219978401174215792364224537),(904,126456656478375),(905,3514697),(906,3514711),(907,136904701649097),(908,21103786506321093292463018965465268249),(909,3350823),(912,3449129),(913,945850874408379425862156034100),(915,3547433),(917,1008892082800304153),(918,9076761955202617360536),(919,3416365),(920,1540282755513507847),(921,2271823009066154195719340926566406),(922,9187518997882446725288),(923,14093884482798926438459),(924,1785000614852978234564148115701768),(925,89765140462371964467937312),(927,3449143),(930,3547447),(931,98964167204921),(932,3383611),(933,17181909046),(936,7),(942,76776124719558513741570246),(943,14499618272979467206722),(944,2596309379608474481972200155119636),(945,3252549),(946,3252551),(947,792320314938127972791786840109),(949,569521335108098185618378334308),(950,3449161),(951,1121515068698968148),(952,79),(953,8744815141316982169778),(954,14610298737421724516418),(955,8412679162495584509989),(956,15053020595190753755202),(959,77380144857959665224777889),(960,3416405),(961,139100368904340),(962,3383639),(963,103670111835338168452448288),(965,9445881522746786422941),(968,139104127131760),(969,402935200049372491452959304843208031395848),(970,9445872513898734067869),(971,792320315454636805206386647065),(976,3514721),(977,1867876),(979,3416421),(980,3383655),(981,1153058409174073525),(982,3137895),(983,1884262),(986,16711876807),(987,36574175444402937182748704),(988,9408965512754617630815),(990,144294679154193265947890597661805279051782),(991,1139539913710731452),(995,127006882062505),(996,95668115996806),(998,120960574455942),(1000,8412471988114417819676),(1001,1148520721598988442),(1004,67103352950441143751065734),(1005,1080969475564830879),(1007,1860038329056813126),(1011,626473226929633806206383194156),(1012,14093889002891899265055),(1018,911162559226249510770317238320),(1021,21270224108094460968869614591945187353),(1029,136905372475575),(1030,77380144655277889642823814),(1032,415961757322706005379592093700),(1034,1139516820744978580),(1037,14093884491596093202491),(1038,7969898772232433631384),(1040,1736788),(1050,2576106205723455516897699810164756),(1054,594275903767840261855075115060),(1058,1724939137402593350),(1062,126035239624320043111120941),(1063,14093889002892973006895),(1064,1245208),(1066,129661463554701342867070988),(1067,7084369465202381651993),(1069,2064596),(1075,12148170810),(1081,138542827675701),(1083,1277980),(1094,6346382558636177530924),(1099,136903694811335),(1101,1376296),(1116,4685981958111478079561),(1117,1409068),(1127,69218973125754597615673497),(1129,1144037463540572214),(1132,1474612),(1135,11812544647),(1146,1139545958205792390),(1148,1490998),(1151,1736829),(1160,9482747950257939415094),(1161,210015311880271),(1162,837764099160416317),(1163,1523770),(1164,2031669),(1165,756688304644497463),(1166,837765198806908986),(1170,9335178527112722612397),(1171,594280739987717655566857543732),(1172,16644735176),(1175,139101174423733),(1176,1572928),(1177,846776247694631065),(1178,12987084341976047935520),(1184,1135044009791553638),(1185,1157562001754292288),(1187,77077913200375880677007494),(1188,7822284272946888998961),(1190,1638472),(1191,136904298651801),(1194,314470925933212749247818432553),(1196,100615582834774),(1198,1835104),(1200,1139514621720625180),(1204,1966192),(1205,316946806048780591182765228040),(1206,2031736),(1208,1112512817314111641),(1209,16712130686),(1210,2080894),(1222,954858789118541908),(1228,10330573028833030774791),(1230,209528913956952157521741277855172460700482902417375236),(1236,139100771754132),(1258,16913465397),(1260,316932297389292600005908283424),(1267,812122821726079750339444654148),(1268,1116998272919068729),(1269,16577429685),(1270,792320315233275876871829381168),(1272,9076770979996406825031),(1273,110512261349529),(1274,1008923977697927257),(1275,871548476862213607912668135453),(1276,871548477452536439868466921501),(1278,115457101755155197662519358),(1279,106115020243117),(1280,3416373),(1281,1139527815861256349),(1282,1876077),(1283,139104798384309),(1284,9445872513899807908021),(1285,9445872513899808170197),(1286,693275741660924309344107044884),(1287,16980517093),(1289,3547457),(1290,9445872513899740758189),(1291,871548477969045275582340440096),(1292,97022458704999761054081032),(1294,3383607),(1295,2629943),(1296,1139547609218162841),(1297,14093889002889550372911),(1298,96768365895825),(1299,7379490355936701775896),(1300,117110136520857),(1301,1153058410315030681),(1302,3416445),(1303,3121473),(1304,972894631593811989),(1305,16175112365),(1306,1085473624947933318),(1307,11812544551),(1308,871548477895258300936769241117),(1309,117110606307481),(1310,959370086871089309),(1311,1121518367436087494),(1312,3137857),(1313,1126035161471426738),(1314,3449175),(1316,1108012515215204521),(1317,3137847),(1318,9335178530960543547549),(1320,792320315454636805206386778153),(1322,140204444491977),(1323,871548477969045276132096270368),(1324,1860038329056813078),(1325,792320314347832162433282539549),(1326,3449209),(1327,1139545959749345461),(1329,12617965749),(1330,792320314347832162432544219161),(1331,3383679),(1332,136905708183705),(1334,96718788228420167501291537),(1336,77682818935635853102719124),(1339,16711876823),(1341,990910679572979860),(1342,16711876791),(1344,139100771770549),(1345,1445725857653833790),(1346,1139515171880214682),(1348,9372054006909684719814),(1349,9076770979996407218326),(1351,17181909223),(1352,9445881522747860492493),(1353,1153061709319864508),(1355,9335174021313602404500),(1356,8302007727800892956829),(1357,140754200232147),(1359,140754200355032),(1360,1153058410315129045),(1361,16577372308),(1362,68916741666347340694626457),(1363,12282405012),(1364,17181909171),(1365,9335178538109248176301),(1366,594280739471010633980314312732),(1367,69952732866675862573834055676009324552),(1368,7379472288206509449257),(1369,140754200223957),(1370,1112506218566819993),(1371,3137889),(1372,14623272684219631126490564419997843476),(1373,9187509993982599512265),(1375,140754200232119),(1376,316951037510406579131240611888),(1377,9335119940178143903772),(1378,9482581286284998475860),(1379,9445872508951535820981),(1380,7859218298441441656968),(1381,99516339626008),(1382,129757741752521),(1383,77380144799410671918325920),(1384,1139532212229275676),(1385,139104932790465),(1386,139104932864216),(1387,139104932995288),(1388,140754200109209),(1389,12617998517),(1390,837769594772398143),(1391,16980418733),(1392,15369674953),(1393,11843079942089057009684),(1394,106114751733872),(1396,99516339626068),(1397,9408839395470833500310),(1398,72543814291110806080848008),(1399,972894629648302214),(1400,1157562000948854848),(1401,9445872513900143411373),(1402,139101174407346),(1403,1876102),(1405,31133049917339089525587993),(1407,138555109589046),(1408,11342512263),(1409,869295345141883030),(1410,39881505357633039453359989452458885161),(1411,693275741144415474181533311001),(1412,9372067517708566831302),(1413,1474645),(1415,9187491964736656031880),(1416,139104126631980),(1417,1135007715773882427),(1418,9335025397028340605076),(1420,9334903784443023360044),(1421,139104127590512),(1422,102266124640317),(1424,139104126632036),(1425,15302557749),(1426,7748648065776755916310610958549047),(1427,1153061709319864540),(1428,139104932864153),(1429,139100369076397),(1431,1153060609606656197),(1432,12148162621),(1433,125908377215085),(1434,9445872508950931800237),(1435,9445872508950931742893),(1436,139104396026052),(1437,140204444623064),(1438,136905372664001),(1439,139103590449325),(1441,15302557876),(1443,1135006073687121981),(1444,16913170485),(1445,138550545391668),(1446,138552693653556),(1447,1085463728806477960),(1448,9445872497403911602276),(1449,140204713124056),(1450,609123930057148854766536884358),(1451,9445872513900143747292),(1453,837764093053476917),(1454,9445872513898264404125),(1455,7379269648765816676439),(1456,14228553849),(1457,9335178538108174434461),(1458,1474681),(1459,96718751551107552183230505),(1460,255046175757382102974789427241),(1461,1736825),(1462,65289853292827638014066824),(1463,1582191373794443236556237485244420),(1464,128657491853509),(1465,9445872513898734117021),(1466,14093889002891899494462),(1468,108203546837467422882717769),(1469,1148524020133937302),(1470,9297996750854388424749),(1471,2596309379608474481973849087016980),(1472,9408979025753261441212),(1473,314470925711887851907893633044),(1474,1582191373794258791636246970105860),(1475,7822266263500544508056),(1476,1148557009039663292),(1477,111225861386506744732852297),(1478,1085478024068276377),(1479,11437553315291949621270),(1480,131403384955016),(1481,869292046472691846),(1482,110512731136153),(1483,127008023060591),(1484,2832539047512118589224023402527748147802177565),(1486,96720005997258559044681784),(1487,1108018015256764614),(1488,16980467941),(1489,9445872513898734166197),(1490,1139531116543770772),(1491,6287740115727710018373574700695556),(1492,9445602264932320223377),(1493,9335174021313602289812),(1494,136905708413121),(1495,792320012706673068034981552176),(1496,170436516577287),(1497,11437445230550160171049),(1501,2629913),(1502,3514649),(1504,9445872497405053075629),(1505,16980598910),(1506,792320012116377258776055971865),(1507,1720497661793001534),(1508,125908645748885),(1509,84627943648315082530856985),(1510,1153058410315129033),(1511,968378385771675801),(1512,15973802119),(1513,17181925625),(1514,89464347826477860678557704),(1515,1135039612617457708),(1516,17114816570),(1517,139104933036225),(1518,221519075162676594288500897901043367037336191871688712),(1519,792320313167227029267520135193),(1520,871543943390394556651951104032),(1521,2695489),(1522,15503646889),(1523,21269757464108379263739997547701469192),(1524,1157562001888608352),(1525,139104933036273),(1526,1139547611433148632),(1527,21269757464107774800830190233114116104),(1528,139105067278529),(1529,1153060608197222573),(1530,9076838520244908998825),(1531,96768364961801),(1532,9335178527112722604205),(1533,1139547611097522392),(1534,1139547611433017560),(1535,11843273600171770306601),(1537,1121528813467664583),(1538,2048741265551575773503484044935176),(1539,12148170806),(1540,792320315380849830560816013353),(1542,13208332675371313209382),(1543,11437373172956122243097),(1544,89466672332408328712167432),(1545,138005421367489),(1546,6346436628220253446184),(1547,8264992624863697272860),(1548,6235720156976914792593),(1549,140754200305865),(1550,11843201542577732378649),(1551,215421214094099937019488895001),(1553,140754200232062),(1554,8302007727799416561821),(1555,812120101421584147896101838865),(1557,1121528813467664599),(1558,1135044009791553622),(1559,21269432945554116374103402128552935432),(1560,102816485318804),(1561,136905372737689),(1562,2596363850481581705682712344657945),(1563,11342757937),(1564,16711999704),(1565,93997229354213564211183624),(1566,17181909175),(1567,9445872513900143673549),(1568,2596462903819903224015838022975517),(1569,14093889002892570378287),(1570,16980598842),(1571,12618009845614873600070),(1573,75264709041989007291842644),(1574,1736884),(1575,2576175533993502895218705243242521),(1577,9371972910221762240575),(1579,1026913077574344741),(1580,100064081485887),(1582,9076653868811560542377),(1583,99140366285608095958220808),(1586,316951037621258178709802115113),(1587,8855464075062946955301),(1588,8670825501389309190301),(1589,139100368904345),(1590,17114800321),(1591,14130597807717716779033),(1592,959370087273767069),(1593,316951037030890310757058535449),(1594,16711868617),(1595,117110539198621),(1596,8080529691580627828893),(1597,15369666760),(1598,1932092624492609558),(1599,136905774383190),(1600,1400667868462891030),(1602,136904298799287),(1603,9187564039927376715936),(1604,9445818439364506919072),(1605,12282404885),(1606,693301737034178025466791927816),(1607,316951037030890310756991311897),(1608,14093889002892771991639),(1609,2892057),(1610,77078097811945552831226054),(1613,132504104542374),(1614,1107986125795147926),(1615,68916889258322026468835528),(1616,2941239),(1617,11474370266987869290534),(1619,9445746396616224137249),(1620,102816485359789),(1621,12550840493),(1623,1121531563320549592),(1624,128654404575399),(1625,3023169),(1626,97021019899522999416127536),(1627,11437553315291949621286),(1628,102262970523709),(1631,65289927305007552445276183),(1632,5192923331760982463072209833967816),(1634,628946083992661255283329531944),(1635,9335178538108174639292),(1636,1148557009912176828),(1637,140754200305817),(1638,2941271),(1639,215421214094099937019488870425),(1640,138552693653588),(1642,1148557009912217778),(1643,139104932864215),(1644,232759326963668701521337565204),(1645,2596309379608474481973849086992409),(1646,38387564200831634429632553),(1648,11437553318590417379366),(1649,38387453524891685003911241),(1650,1153058410315030729),(1651,1153058409308397769),(1652,911162558709727164258098479149),(1653,911162558709727160407928873001),(1655,23386869882630504855048780392859421664717190856736),(1656,1080989268317118505),(1657,948300759297790077069833871385),(1658,1080990369708310633),(1659,945858734049520399990001221684),(1660,792301272474878625566500921376),(1662,990910679707459780),(1666,21269615559049534883946869228933939225),(1667,8486466154184659640345),(1668,2810206992015150592083740743505054497895858216),(1669,8412616109903590531145),(1670,11474446824332237398038),(1671,8855446054062535483441),(1672,11474298200596664598550),(1673,8855247895676850700337),(1674,21269940085032647230299291603280666649),(1675,871548477452536443167740338208),(1676,1153060607123480733),(1678,864791196093325353),(1682,136905708282009),(1683,316951037621262706499624878118),(1684,128658230165717),(1685,136905708200149),(1686,871548477895258300936769216537),(1687,21269432945554720984623190829835665416),(1688,15237289858851003482134),(1689,136905708183753),(1690,136903493492919),(1691,21103644591356310488466182758950109190),(1692,732894659137843769623208861734),(1693,1153058408100192409),(1694,12618036865563303157782),(1695,316941969976585270539126964294),(1696,136904298922177),(1697,1148554808472903833),(1698,136905372737752),(1699,140754200223897),(1700,17114800369),(1701,15237587135462965567550),(1702,594271669280497854515320791065),(1704,8302007727798946734237),(1705,136904701427878),(1706,67103352950441143750934551),(1707,136905372737751),(1708,9187446939738518765720),(1709,316951037030921854098539528224),(1710,174245675325565214130391337595144587362312),(1711,138553767657556),(1712,136904298913985),(1713,136904298930375),(1714,136905708183751),(1715,16711868629),(1716,172881887523589297107181947861687311925254),(1717,17114800353),(1719,7969817686545936883848),(1721,959366238379024541),(1722,619044377214654560521313239220),(1723,84628386370172851560062996),(1724,5679691240592760579824047595192345),(1726,135255433863337),(1727,792320313167227029817074647065),(1728,1135039056150536257),(1729,100067236438119),(1730,93695551328666912121233430),(1731,864791195288018997),(1732,864783497632882741),(1733,14093884482798926438462),(1735,792320314347832160783813763101),(1736,103366375415956),(1737,100059920670745),(1739,2576175533993502895217605463171097),(1740,11843386225899334197310),(1741,1008923978503487577),(1742,12618253041644019048518),(1743,11843381705806361141310),(1744,9482747966749674209344),(1746,136904701550745),(1747,21269615541711422346365438363305320473),(1749,792320314938127972792055300137),(1750,12618036868861905264713),(1751,11437553315291882373142),(1753,96718530190178667668627501),(1754,792320315454636805206386843680),(1755,141303955857520),(1758,141303955193920),(1760,76171514105143635567362132),(1761,139103053717532),(1763,8154280603887161753628),(1764,42041906585659817973001683965430824988),(1765,14757800599428658323474),(1766,1139545959749345463),(1767,990910679573217414),(1768,115457138711699237825372215),(1769,42207532678108844387468964806379626630),(1770,547208187676275645208037146656),(1771,15302295677),(1773,9482747967849185853504),(1774,9482747976645279006784),(1775,1157562008532287552),(1776,7896071249241727221809),(1777,1139536614839287852),(1778,8486276949120951590949),(1779,9298136362446528184406),(1781,9482747973347549511776),(1782,102816619602077),(1783,1736805),(1784,990910679707459718),(1785,114910307860625),(1786,137455463751858),(1788,139104731226295),(1789,2157963264886895717932710352490859353611458948096508239892),(1790,141304224751742),(1791,9335178538108174434332),(1792,9224480051020600803506),(1793,1121505171081592934),(1794,5192923331760982485590207970820296),(1795,792315780876008606474164371481),(1796,792315780876008606474164346905),(1797,1153058409174196436),(1798,8855446032624005152833),(1799,619034704184649047666267979927),(1800,16711852118),(1802,9482747975546706886752),(1803,9445872493555621273726),(1804,12752183431),(1805,1108004270019068039),(1806,9408979025752724644060),(1807,6862999535716219199528),(1808,1148553159004086455),(1809,84630378686081858195890184),(1811,76473782318448895560229018),(1812,121510330073116),(1813,9408947465916823945366),(1815,9408979025752724570300),(1816,102266661511229),(1817,9335119983065339117739),(1818,129660541032845124865015828),(1819,12147916861),(1821,102263104741439),(1822,1139548709803696325),(1823,9297969753445880012840),(1825,106692426240240859199438880),(1827,1108004270019068101),(1829,869290396399902854),(1831,85766269542453),(1832,7896071247040891789337),(1833,139104932995255),(1834,9335025397028340801693),(1837,119311441272952),(1838,11843381705806361141307),(1844,138549740085288),(1846,1153060608666992827),(1847,1867861),(1848,138552827101269),(1853,15237582615368918638651),(1854,945850874408343397065137070124),(1855,16912908409),(1856,945862360236710454566627057729),(1858,945850874408271339471099142172),(1860,124829486653684493463330878),(1873,12618536786563089236035),(1874,117656267792479),(1875,138552693170260),(1876,8006850782430895980628),(1878,138551887568968),(1880,9076834014996014104726),(1886,815249399357276221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3af415982411241 0x283c4da43c590fe 0x187c2ae85611362 0xf141a5875714ba) (w 0xa04635887f029a 0x116475488e312f6 0x1a346cc834a878b 0xe4c46c43c7860a)) (q (w 0xfae04c878287cb 0xfbe43b805907ca 0xadc3198dd51731 0x41427683050d1a) (w 0xf141568a3b029a 0x34422c88f9060a 0x1a341c984850932 0xade1f780590842))) (q (q (w 0x95420cc14d078d 0xc141e283ef056e 0x344242849911f2 0xe4c02c868d0842) (w 0xab451d88d8856f 0x26c0ae80f2878b 0x28a42f58e4682bb 0xfbe04d841b0872)) (q (w 0x16940c6853f1365 0x25ec32f825f0aa6 0x99c4fa861f0832 0x29743a98a67143a) (w 0xc140a6834b0eae 0x6c448b44198d1a 0xfac43b8419136e 0xe4c1e288f9060a)))) (q (q (q (w 0x26a415b83ef01a2 0xfae1f280590136 0xd2c3a98a1d04c1 0x3cc052813b07df) (w 0x1a341f580411592 0xe4c1e288f9060a 0x26c00882b701a2 0x23e412a83e500b2)) (q (w 0x352c4da42b781a2 0x296c0d887531366 0x29c451543c58d1a 0x26c51485eb0be2) (w 0x1ed453b82ef124e 0xadc24d8da515ae 0x16400880d10726 0xe4e46c89d5056f))) (q (q (w 0xf961e085dd1729 0x1d4c04c8b9d01d9 0x59c187888b014a 0x1a344c384630282) (w 0x26e42768277060a 0x1041f282ee8133 0xe7424d809915b2 0x234c43986011b4a)) (q (w 0x4415b8d6701a2 0x26646c80590726 0x138c256812d1451 0x5741f182570232) (w 0x121420d8439086e 0x30dc4f641198136 0x1fcc3778a13031a 0x222c36d8e811256))))) (q (q (q (q (w 0xa0427683c7029a 0xc1434689e11372 0x2bfc04d8e370356 0x5065518a68825b) (w 0x26404d8119025a 0x16400880d1056e 0xf72008c95d1262 0x14bc6704059842e)) (q (w 0x2661828a1d14ce 0x2e12008c01112e9 0x281432040d1806e 0x13ac3304119945a) (w 0x5760088850825b 0x197c27885b30dd5 0x132c3c786cf0cc2 0x15432f412d825a))) (q (q (w 0x13742d0865080ab 0xade27883e88357 0xbbe25e83ff0a15 0x31a471381011c01) (w 0x18cc0d5860f0486 0xc3e45d88f90357 0x299c1ed812d0a0d 0x4b63ad87a10ea6)) (q (w 0x3621c9c0af02cd 0x287437e825f17ee 0x19821e3c7530eae 0x2dca15bc65f056e) (w 0x16a43ba43e38c66 0xfae540891687cb 0x232a1ffcacb04ad 0x28cc45d44198bf2)))) (q (q (q (w 0x10ee10885b8883b 0x1dec3af8c430dad 0x152204c4090efa 0x1cca02ac68d02aa) (w 0xadc20441559446 0x8fc5954409874a 0x116e622864e8883 0x109c1ec83670811)) (q (w 0x11cc4cc819101b2 0x1a342788d5a87b3 0x6c00f858a8813 0x1bf41ec401b803a) (w 0x1d543ab8a670f02 0x11cc2858a170ea6 0xf6664980d8803b 0x95a002c0050235))) (q (q (w 0x1e8400e811b8102 0x11cc6ad84f10eb6 0x1fac0ec86e888bf 0x204444c80550ef2) (w 0xbbc2e485cb0daa 0x13ac1f6820f0436 0x142c1a78d5b09e2 0x4745e241d98d1a)) (q (w 0x83e346815308be 0x76406c800f084d 0x1fac05386dd0f02 0x224c02a88350fe6) (w 0x11cc6ad83ed0436 0x1563468153069e 0x76658885251cdd 0x7c432f8a4b196d)))))) (q (q (q (q (q (w 0x762177c73303e6 0x245c22f820f00aa 0x54c3468adb0236 0x1394245844e80ab) (w 0xbba0ecc36d129a 0x20d405281d90802 0x1540d68a6311f2 0x13c41f684e70a16)) (q (w 0xd3c2398d5b09da 0x245c346815308be 0xea02acadb0236 0x3c10d83e906e6) (w 0x48447c403b86ce 0x1b8c531803b0e66 0x7cc00783670da2 0x1e0432f80d9084e))) (q (q (w 0x1e6c50e8a670dba 0x46c02a87990f4a 0x356c27884eb07da 0x54c22f834f08e6) (w 0x1d4456d89170d1a 0x1e8403580d8801f 0xee3ab875b0dfa 0xec03383d900d9)) (q (w 0x11cc346800f0236 0x19dc212800f82a6 0x245a02ac15d189a 0x2fdc65b406795b6) (w 0x1fcc36e874501b2 0x23e400d8365056e 0x81c10d811d1136 0x11cc3468bc5069e)))) (q (q (q (w 0xc002406b82a6 0x213c4cc85a907d2 0x1bf40c887e90cbe 0x1d4c3ab874914ce) (w 0x54c239868d00d6 0x1abc0d2877e8007 0x197c2d288c91cfa 0xedc32940058d1a)) (q (w 0x32da002c0050f22 0x1b743a280d9035e 0x298c47c80050fe6 0x54c346834f040e) (w 0x2cd2035c89b0536 0x1843ed82390d5e 0x299c002807702d2 0x44000806b0ea6))) (q (q (w 0x1614d868d0c7e 0x1cca035c19102a9 0x1e8465b893503e2 0x1ac3f987f10e8a) (w 0x54c00d868d069e 0x1bac6e5801680d7 0x197c33081f7020e 0x1d245338cb70322)) (q (w 0x29c0358753143a 0x23e441a801b0156 0x140d68a6306ca 0x1a3402a80670006) (w 0x130425a815308e6 0x19dc00784b7097a 0x762001c15d189a 0x3640698035014a))))) (q (q (q (q (w 0x2dd433084e7084a 0x1d4c3ab8a670dfa 0x11cc346821f069e 0x1bf42e6400582a6) (w 0x12d41db864e802f 0x2cac5f588c88037 0x1400d85ef0bce 0x574626800f0006)) (q (w 0x298c47c40038cee 0x31340018005860a 0x3e0c88ba68007 0x11cc34684090039) (w 0x6e3ad87a102a6 0x252a00ec1a30f5d 0x100c02ac95718ea 0x1c2428586cd0dd6))) (q (q (w 0x21c07e84250e0e 0x2dd43f481910122 0x285c3ab86fd1332 0xa84239875b0f42) (w 0x5c4533865f03ee 0x23e414f8a1d196e 0xac41a587530e92 0x108a033c1530d1a)) (q (w 0x1bac01d803500aa 0x3f406c87090e16 0x7dc0e98067014e 0x2e3c65b829f0542) (w 0x6443a48a1d11f2 0x299c32f8b750fd2 0x1d5c37e89990ea6 0xd2c3ad87a1142e)))) (q (q (q (w 0x54c34684730562 0x15656d891714c6 0x48c00dc03b0035 0x15404684c100cf) (w 0x140a984730d1a 0x19dc0ae8c4d0006 0xc53186208007 0x2222001c15d189a)) (q (w 0x1a3403340058bf2 0x1304046815308e6 0x1417584191c76 0x2432002c2ed05ae) (w 0x1413f8297080e 0xc176815d0022 0x6e43134005989a 0x464686490072))) (q (q (w 0xb5c176863f10d2 0x16444240018c1a 0x45f58be5110e 0x1d5c37e896105da) (w 0x245c17f82ad0696 0xea000c60d05ae 0x1b3437584230122 0x3f438387090e16)) (q (w 0xa840fb817103a6 0x2e3c65b80a7053e 0x197c50b800110de 0x299c3d087e91d0a) (w 0x1d4c3ad8a1d0e92 0x54c239868d0696 0xb5c48b82ff055a 0x1fe443a887b12c2))))))) (q (q (q (q (q (q (w 0xa54442400185da 0x183c5f58be5110e 0x4149885710d2 0xab40a9868d12c2) (w 0xb5c48b82ff05da 0x1a3400d8bde8003 0x23417f815308e6 0x101c310401b8982)) (q (w 0x1448b80010036 0xc17682d700d2 0x2574626815d0022 0xbfc1f589048003) (w 0x17fc4324003860a 0x23ac0e38890800b 0x15e200dc0cb0526 0x195419b84210002))) (q (q (w 0x6e00d88468003 0x24d201dca33168d 0x2adc68b40558f42 0x19e05386ca80b3) (w 0x211c00d829711d9 0x1a635781a48037 0x1ae50e8a670791 0x332036c18d196d)) (q (w 0x243a03bc8810e56 0xc14043cadd03ca 0x2ae16b84c48123 0x2065c61917e9) (w 0xb5443440cd929e 0x333429c40fd912a 0x41e22e838f088a 0xbfc48b82d70011)))) (q (q (q (w 0x21c11f85ff049e 0x2162043c3050bfe 0x153c08386290912 0x6340d1885f0b56) (w 0x9bc1368853014a 0x71c307804b10c2 0xa346c4824310c6 0x419b88471096)) (q (w 0x46e04382ff05ee 0x48e1ea863908a9 0x46c066874712d9 0x41a043cc59010e) (w 0x14ca083c5ab0a9e 0x46e1c785ab0a9e 0x55643086b90c49 0x40aec6b11879))) (q (q (w 0x2941d885c082d3 0x17fc0b488648373 0x29f46b187c682d3 0x94c56580a083b3) (w 0xa34423823f0842 0x178a0b4c16910c6 0x36b20f8c7c9040a 0x3340b441f388ba)) (q (w 0x22ba066c5f912da 0x33a20b4c8ef0512 0xf4079420f842e 0x87e48d884881e7) (w 0x243a11cc2851159 0x2b542ff88af04fa 0x2242146c0010942 0x224a14acd871a3a))))) (q (q (q (q (w 0xa3414282390502 0x8e60668337043e 0x349c3f8825d18f9 0xa161c7825d83ea) (w 0x153c22c848910b2 0x12c42981c710c2 0x216422e8284851b 0x153c14686290c1a)) (q (w 0x71c025886110a6 0x212442f828110c6 0x8e406680870002 0x42508a76850b) (w 0x241c3788b78851b 0x11740fa825d0fde 0x108463d854f071e 0x180c4e5425d873e))) (q (q (w 0x31ec12e80011866 0x272212ec421073e 0x139463d825d0c06 0x976210839f051a) (w 0x10841ce8aa51299 0x1284314860d0942 0x8ea12ec25d0002 0x93c1e081eb0822)) (q (w 0x105c02089f303f6 0x31ec5ca85250bd6 0x7ae61984a10c52 0x4210833704ba) (w 0x23bc13b890e83f7 0x2b5406685ff0477 0xa140fd80010942 0x21e04380cd0472)))) (q (q (q (w 0x21c0fdc25511f1 0x1ac40024087819a 0x21241408863151e 0x21c30580cd1a4a) (w 0x21e06681fb0002 0x336665860f02a9 0x55610f81c710c1 0x55433d8ccb0001)) (q (w 0x1a2c33d8001019a 0x21c343896d010e 0x2c246b18c38810f 0x5561498e68819b) (w 0x41a0fdc5ff13b9 0x170413680a5031a 0x349a083c23f0c1e 0x153c1c7810705ee))) (q (q (w 0x13f42ff89d71bce 0x183c31481d9052e 0xcdc3108045031a 0x31400081550096) (w 0x5540e381fb010e 0x2772083c087018a 0x3ab20ecc6810d16 0x71c02581d9020e)) (q (w 0x57404380c502aa 0xcdc04386210002 0x41c19d8086820f 0x21e043829712da) (w 0x1a2c17f82b301f5 0x17942c485c481f7 0x2cbc1c541078bc6 0x32a46f6886a82bb)))))) (q (q (q (q (q (w 0x2eec09e421f8486 0x17f44e542399796 0x53c01a8c2e84ab 0x1c843c980ce84bb) (w 0x29b401987570dfa 0xe40dd40cf829e 0xa16608853c8503 0x66a146cd631611)) (q (w 0x14f20cdc29f02e2 0x35215bc52507fa 0x3563ab86fd0e42 0x22d2177c6ab120d) (w 0x300c021433b9466 0xf3c2ca4043893a 0xdce305854486cb 0x13f46f38c2b1371))) (q (q (w 0x5fc5eb438b8c3a 0xede34580968763 0x135c1f143c191d2 0x15e459488508793) (w 0x14c39a43d58002 0x21dc16188ba80a7 0xab415f8dfe87b3 0x25fa1f1c2af188a)) (q (w 0xa3454f43ed8c0a 0xff61088b68851b 0x101e5e58bbb0f2d 0x2e1a204c4d51781) (w 0x104616b82410792 0x1a2c3ab8cf91191 0x5145e584070dfa 0x2554442440785fe)))) (q (q (q (w 0x245c2038419910e 0x108e17682d705d6 0x2c6c43b868b0471 0x8e631983c90c9a) (w 0xe1e2cf8409070d 0x2c6c10d83dd0f5d 0x101c20c84d70ca6 0x108c11c8917070e)) (q (w 0x108432a86b1051a 0xf661e483d88473 0x1ac41568387163a 0x337461e88fa870f) (w 0xa3411c89811306 0x19542108387141e 0x39bc46c82398d62 0xf540008579010e))) (q (q (w 0xf5650787a2851b 0x1f2146c6070519 0x1f62d185710482 0x73e4758955039d) (w 0x23a2203c9eb0c4d 0xa32204c8eb19ba 0x15e400086b11836 0x10663078bfc851b)) (q (w 0x2de2146c28d1135 0x220a211c1f50f5a 0x109e44584258bfa 0x2d8a12ac25513b9) (w 0x179c0ae444585da 0x127420785190776 0x1444737415d8d62 0x32144a643bb873e))))) (q (q (q (q (w 0xcdc0f58004889f 0x1c02002c8d90842 0x7d20f5c44f060a 0x21c380845598de) (w 0x39c40f581d903f6 0x39bc1dd844f000a 0x18a2002c001051a 0x4002860d0912)) (q (w 0x1ac407b87aa800b 0x400288d9010f 0x1bd43d540059cde 0x7ee5a581eb8d72) (w 0x283c00080051cde 0x1d9a002ce6f000a 0x181c002428d8d16 0x195406687ae800b))) (q (q (w 0x3360008e6f000a 0x181c0008e6f03f6 0x673780cd141e 0x25e45180971205) (w 0x25b2066c2b512a9 0xeee2fc81fb8002 0x300a227c2d71631 0x1af4665445d9ac6)) (q (w 0x11961cf8d0a88bf 0x165a20bc4171ac9 0x1854381446f8a3a 0x121630a8e2a88ef) (w 0xae2244c4d112b9 0x57c60c42b9866e 0x128e33f8b74891b 0x35f225bc6151c41)))) (q (q (q (w 0x18cc71344bd8bd6 0x13163168e2e8983 0x333a01fc03f0825 0x1a6c67544138566) (w 0xca6144832889ab 0x20820d8c2ff0361 0x1a4c0ee44d79a32 0x6ae16e81aa83bb)) (q (w 0x336a280c61b0cd9 0xaf43b04503857e 0x144618686ee8a0f 0xf62187c2dd061d) (w 0xc4c02843d997e6 0xc4e34d8d1480a3 0x271a1e2c2ff0789 0x18641a140038006))) (q (q (w 0x145e13f8da68687 0x3aa297c4671ab9 0x1ad456340eb926a 0xcbe30a832e8a73) (w 0x141a281c28b0a05 0x19fc62042898512 0x9de13b89d88a0f 0x9ca189c4790625)) (q (w 0x1a3429742738c32 0xb7416d886a8a5f 0x66e0cd8cb68a7f 0xfaa2a2c14510ed) (w 0x2e5c33143eb85fe 0x2242226c44d09ce 0xd422aec2930516 0x158e0a2813d182a)))))))) (q (q (q (q (q (q (q (w 0x1f022b3cbff14a1 0x15ac0cd85b70e36 0x32dc14f865f03ee 0x66e50e874914ce) (w 0x10620fbc09d154d 0x1a2c105456b8926 0x15c61758aaa8417 0x162e1c7854f1a4d)) (q (w 0x17522cac1fb1041 0x1bcc29081bd074a 0x1d5c3ac87a70e42 0xe962c081830eaa) (w 0x21442ca809b0281 0x4643aa414192da 0x148625080108233 0x2aca2cbc6b9153d))) (q (q (w 0x179c66045a18d62 0x180446c45ad8bd2 0x23622dbc1410b67 0x17260a085c38c0a) (w 0x2ff2018c03101a1 0x1ac426880f70b5a 0x3de2e487a281a3 0x16b665785e716ad)) (q (w 0x1d4c50e8a671649 0xc1430585c987ee 0x17361c284348b97 0x17762f686390c76) (w 0x261a30bc3b711f1 0x20421c8383181a 0x25c41d882cb0496 0x1bc4657838b0bd2)))) (q (q (q (w 0x1cf43a089dd1402 0xc140c98279076e 0x5a4457854d121e 0xcdc00885210b6e) (w 0x165407b88d90caa 0x2aea0b4c14110a2 0x13443588bcd0bd2 0x1d0437885368717)) (q (w 0x64c13c8557071e 0x242c4c189b5060a 0x16b635885ac8763 0xec644d86170761) (w 0x34ec1c585a10b5a 0x14840b486b109a2 0x236432a83370022 0x504428859501ee))) (q (q (w 0x26cc2e5890282d3 0x37c44dc45b78436 0x99c54446199076 0x275c3058619087e) (w 0x1f6230cc6550c02 0x2942a082670836 0x287412f8261031a 0xc145d7850d0ea6)) (q (w 0x275c487860b153e 0x134c16586011076 0x195419b80110c32 0x19542908ae10436) (w 0x143619b829511b2 0x14342a0c60113b9 0x38f4294450d91b2 0x5fc463859f1416))))) (q (q (q (q (w 0x2c40598031037a 0x2874390825f04c2 0x15943a987571366 0xc1410d8baf0b42) (w 0x258c48489d31302 0x1ac41c58a9f132a 0x44290850d07c6 0xcdc14a88d90caa)) (q (w 0x2ce26885ac8063 0x1ae454f860113ae 0x195400885210062 0xc9a018c33711b2) (w 0xc44548a9f0d62 0x236400881690a9a 0x19540a088510a42 0xc607b8595066e))) (q (q (w 0x1fbc378811b11d5 0x234446d830519ee 0x180411d411b91c6 0x634651825e82d3) (w 0x1d4c5d782070386 0xc142a7838f1a96 0x180448789871372 0x19ec53e8d670b56)) (q (w 0xb2c0b485410c56 0x29f46b383370236 0x275a08dc62b0cf6 0x233c08d88e90c02) (w 0x446198b2912e2 0xc46d28629082e 0x2144290859501ee 0x25b40a08655066e)))) (q (q (q (w 0x3de183819c8063 0x357a08dc63317f1 0x2ba461841418002 0x634022416990fa) (w 0xc14057852e833b 0xa5657482568477 0x441042cb85d2 0x183c2498628864f)) (q (w 0x11e423589ae8a1b 0x14be2768c4e8a43 0x220460b823f1479 0x12b464f454d91ca) (w 0x106c51f80bd079a 0x124c2cb40bd8906 0x12b62418a7c879b 0x255c47b823b12b5))) (q (q (w 0x23ac54c88868b2b 0x313c65f8d2e8b2f 0x16b616a8a3c8b43 0x2b7430ccc7710dd) (w 0x2bc3354639860a 0x23444728647860a 0x3544434464991c6 0x13b413f8d968cc7)) (q (w 0x19ae45288a31126 0x1f7c75886f91c45 0x1bb41d6466d8a5a 0x12e43c346758a12) (w 0x35cc43f44b9988e 0x21e233bc2411182 0x1ae612088bd1ae6 0x2204368c0390475)))))) (q (q (q (q (q (w 0x1b56149886f10f2 0x99236dc2ad18e1 0x8ec6868517035e 0x24c5f18a64835f) (w 0x343460740938436 0x54c34085a08dc7 0x1ba61088bee8b43 0x2200bc01701ad)) (q (w 0x52c5c746eb8ada 0xeaa0a5ca67143a 0x1bf43b68d771462 0xd2a376c4790072) (w 0xa2c0a2808b15c6 0x26641d187308ddf 0xb04145852e8747 0xa2c054858e8e03))) (q (q (w 0x100c69b458f860e 0x1fc40a980548e07 0x15634089131322 0x19b22d0c4790b41) (w 0x183c2768479071e 0x1c163a9834a8cdb 0x55614981551141 0x2692383c00111c1)) (q (w 0x86c3408cdd0b96 0xb1c0b488be8e13 0x24044d38709058a 0x1baa0b4c00111c2) (w 0xb54440470998f6 0x28fa385c8e514c6 0x1434384470f89ce 0x185e30b87ae8a1b)))) (q (q (q (w 0x165c18581450e09 0xc1457d89b50836 0x260c4e9890b0326 0x364c24986810c2e) (w 0xb5461246179136 0x175420280f68e0b 0x5d439086f30376 0x4f45f787570eb2)) (q (w 0x1594382886f028a 0x23ec47e88070072 0xa1207bc21b060a 0x1c8401c85650b4a) (w 0xd243ab894d1582 0x14b4340858501ee 0x17742f940f78436 0x30c4293842b0866))) (q (q (w 0x172c45a41758482 0x364c340821b01ee 0x3de249860b02ea 0x63420d8d5504c9) (w 0x14ec29e8bd104ce 0x198432f84e70b4a 0xd243a98a1d14ce 0x242c46483050422)) (q (w 0x5d46c9868101ee 0x172207bc4930c16 0x22ac4498217060a 0x182c0ba80f7111e) (w 0x364c24986810c2e 0x1d5c3b68c5e81ef 0x11ac1c7814506a2 0x240c43780390aae))))) (q (q (q (q (w 0xfda132c8fb1212 0xa16182821117fe 0x2bc01c8145185d 0x31fc4c08d07110a) (w 0x1a041088265050a 0x1aac46042659b26 0x99446388b5117a 0xc140a28c3484cb)) (q (w 0x99444988a310d2 0x32bc2f48a331532 0x1a0407b83cd1aae 0x102207bcd930926) (w 0x22444688d451872 0x165a07bc49301ee 0x1aac33b841b1aae 0x21aa142c493076e))) (q (q (w 0x124c3058175184a 0x1ebc142889a82eb 0xab447c86b902ea 0x30e41e088ea82eb) (w 0x5d471f88d11a8a 0x143407b82c5058e 0x1c2424986eb0062 0x6ec0c682b681ef)) (q (w 0x14443878b0482eb 0x242c4c181930d56 0x992142c39b1b26 0x32bc2f48a331532) (w 0xa12132c4931aae 0x364c15a8681019a 0x16dc63f8a8a819b 0x28745c78c0f014a)))) (q (q (q (w 0x274c10d83f70ea6 0xe6c13280cd1212 0xad417f84930d02 0x15940ba42659b26) (w 0x5d610d860b0072 0x1bcc0ba85cb11f5 0xd243ab87590e42 0xa166c986810436)) (q (w 0x1e5c4648d51110d 0x242c03587531812 0x99430583cd050a 0xad417f84930d02) (w 0x1e5c33142659b26 0x1fcc10b8a13111e 0xa1617f81f507ba 0x2874434875317bd))) (q (q (w 0x228c2f48c0f1532 0xade2498d57195e 0x85c4348d51111d 0x1ac3a983f70f2e) (w 0x22ac14288a90c16 0x1a041328893056e 0x364c15a82ff0926 0x30e406688e884cb)) (q (w 0x143413288911a8a 0x1bac01880f7122e 0x112066c7090926 0x2a2a07bc0c506ee) (w 0x3dc06642658c1a 0x2272066c6eb0062 0x260207bc54f0aa2 0x3de07b88a90aca))))))) (q (q (q (q (q (q (w 0x2532066c6010199 0x1a043958c2f0072 0x176469642858526 0x22a4276838f014a) (w 0x3944137889d114a 0xade34083370526 0x230c1bbc2110509 0x22942e08cab014a)) (q (w 0x13b40ed43c191ca 0x1e1446d88e311d2 0xd4405287530b82 0xa163958681050a) (w 0xe3c1fbc7df0df1 0x230401c80d709da 0x32ac4a680a5118e 0xfec6b444098b82))) (q (q (w 0xe3c69f8ce30972 0x238c474855709da 0x102440188d711b6 0x1a0414282190422) (w 0xc1c18482f700aa 0x1fec45444098e56 0x131c204889d1146 0x1a0416382b70782)) (q (w 0xade17b82430c1e 0x87c14982110509 0x1c2c4368869023a 0xbdc2418459056e) (w 0x157407e8a3c843f 0x16b207ec1050526 0xfec38142858486 0x338c25c86750b62)))) (q (q (q (w 0xe42ab84ed071e 0x236c44888e311d2 0x54c142880311ae 0x1a0410f81050e16) (w 0x87e22c848300aa 0x394444e85071149 0x323215bc3370526 0x25f447284098072)) (q (w 0x15a414e83c28857 0x190428589b312f6 0xb1c2638e890946 0x1a04533865f0cc2) (w 0x10cc21588a48867 0x28b437e87a11332 0x1d4c3aa87570eb6 0x1a0416382b70696))) (q (q (w 0x474149852e8857 0x10ce436886910fe 0x1164395842b0e16 0x19b210fc21f0906) (w 0x238c47481530072 0xa1438588db1122 0x120c10f810501fa 0x34b210fc2430536)) (q (w 0x10ae2768c91156e 0x23041bbc0a506ed 0x228c4718cab0b82 0x41416383c10856) (w 0xddc43543c18d02 0x21a408e8cab0b82 0x236208ec45910da 0xbdc1e0811d050a))))) (q (q (q (q (w 0xd2a08ec48308b2 0x51416382b71506 0x28cc47542b78d02 0x13b462786c5168e) (w 0xa1446d889111c6 0x1c2c0a9843301fa 0x14ec2d2811d056e 0x99c22c8681043e)) (q (w 0x90c307829b0906 0x100c6b440fd8c02 0x12e433a8ce307f6 0x476276838f0aae) (w 0x15bc2f9863b0709 0x14ec29284290a4e 0x54c08e89090c16 0x240c48282410072))) (q (q (w 0x234447d88f7100e 0xc1418483071126 0x120c02a82670d02 0x1aac4df421f88b2) (w 0xa164be89af120a 0x26cc1bbcbff1789 0xb1416386768783 0x364c48188e30782)) (q (w 0x3f4142821f0783 0x31c446843fb8906 0xb1c3a286d5181e 0x362c62787f3055a) (w 0x364c14283fb09da 0x342407e821f0906 0x13d422c80c5043e 0x1804241826701fa)))) (q (q (q (w 0x5140dc8d2e81fb 0x183c15a82ff0d02 0x6e611f80390526 0x153410880d514a1) (w 0x26fc01c85570372 0x183c340897d11ca 0x35da06ac6010526 0x1bf44bd88e31916)) (q (w 0x2f14627875709da 0xad417f860101aa 0x6542a640d58526 0x10244bd419585fe) (w 0x299c37e87370e46 0x54c5e287530eae 0x180414982ff032a 0x35429d85a5056e))) (q (q (w 0xad417f82670d02 0x26ca06ac89b0c1e 0x13b450e89031766 0xa145e28c4f0ea6) (w 0x13d40cac2b505fe 0xad406a8d930cd6 0x120c13380fd122e 0x1c24375803108b2)) (q (w 0x119c4bd40d5819a 0x3f6290897d0a42 0x242401c81530239 0x23dc4038903120a) (w 0xc24183889311f6 0x3f402a8681060a 0x34241e08284823b 0x6e607e80c5023a)))))) (q (q (q (q (q (w 0x1d14607833b06e1 0x362c62787f3058a 0xa146c981b909da 0x3f4062811d1a12) (w 0x175c361411d8c02 0x6e63058a9f0a76 0x195419b8267023a 0x225c6ac411d94fa)) (q (w 0x31453e811d043f 0x386c6e98a3e823b 0x239215bc60f0836 0x65219dc8db08f2) (w 0xcdc133866b0372 0x6566c982b50caa 0x230c035875314a1 0x6e617f8905114a))) (q (q (w 0x224c47d80390b41 0x6e45e2875300d6 0xe6c54f86c31466 0x106c3068d591c36) (w 0xad453e8d93032a 0x35408e891705fe 0xc40628655066e 0x33438486810dd6)) (q (w 0x29f45e48aa681ab 0x324401a8d68823b 0x1e643f680d707b6 0x1e343c28a450dba) (w 0x13b41c784b9088e 0x200c46b88db11d2 0x9bc052860111c6 0x1a0417b8309060e)))) (q (q (q (w 0x1560a980550486 0x238c276803b189d 0x139201dc0c5038e 0x47402a803b0e02) (w 0x11640e387c712ba 0x29f43618d67082e 0x195419b860f187a 0xb5403b403b818a)) (q (w 0x904655824f1186 0x634698875280ab 0x1804472804500aa 0x26bc4828305015e) (w 0xcdc3108681018a 0x1de5e4825280ab 0xc141c941958482 0x18e2129c8d111c6))) (q (q (w 0x1d5c3208bc5098e 0x36437d86fd145a 0x15d42ed81cb0056 0x9c57780810a4a) (w 0x90459881950d86 0x180412987ab008a 0x195407e805502a6 0xec3108681018a)) (q (w 0x1804472402b866e 0x6561b68d5880ab 0xae062803b0056 0x1d4c3008a670e45) (w 0x71c08e895d178a 0xcdc61e86c31ace 0xac65c80c50caa 0x1b4022403b85fe))))) (q (q (q (q (w 0x1d4c2768a1d1206 0x3144ae8bc5189e 0x359c19b862105fe 0xac48b8cb90076) (w 0xc438480cd01aa 0x1bcc0ba402b8dd6 0xee3ab87590e42 0x2a22015c02b0011)) (q (w 0x14da036c60b079a 0x1e6406b8509074e 0x1e243c286dd0de2 0x63405284470f1a) (w 0x54c17b826d04de 0xe3c27684790d1a 0x196c6ce8274819b 0x1ea41bd8533031a))) (q (q (w 0x35617b838f0f0a 0x94e36b877b0815 0x94c10c814f17b9 0x1da41d583ad06ea) (w 0xa4c06a86f90e3a 0xe3c23580390abe 0x356183830905ee 0x1ba2015c02b12d9)) (q (w 0x14188414f8306 0x32c358837d1542 0x90c2ae801b11ca 0xa2c6c9860f07d6) (w 0x1617b80c5066e 0x86618283eb11f1 0x53c1e4814510d9 0x23942af80390d62)))) (q (q (q (w 0x2a82129c89111ce 0x32c413a426d8d62 0x1944152812f0ee6 0x18cc26d82dd0982) (w 0xe40a743118486 0x53e44888e70abe 0x229c44182110a05 0x53a1bec60518ae)) (q (w 0xc441be825302a6 0x1417b80c51686 0x94e30781e30432 0xc441bec50310f1) (w 0x236c4bc821108e2 0x3143078253113a 0x78c10c800105ee 0x241c30288d084a7))) (q (q (w 0x86418282530757 0x4f450c827484a7 0x21b44758d13025e 0x157c0d58aab054e) (w 0x113c30782430072 0x234444888e71166 0x116a1e0c633018a 0xfae16d86b109a2)) (q (w 0xc421fdc8c1135e 0x23120d5c60f0356 0xc4630289bd07d6 0x13b416d83130fcd) (w 0x181445389b1118a 0xf045a186330622 0x260c10d85028623 0x6ac16d8aab10f2))))))))) (q (q (q (q (q (q (q (q (w 0x25fc47d88bd030e 0xc4444e88db12f2 0x31410c800104a6 0x18cc18282ff05ee) (w 0x6ac4364253800a 0xaf416188d111c2 0x23641878e4e8623 0x86406280010622)) (q (w 0x23a21e0c30505ee 0x183c12180d5079a 0x238c47088e511d6 0x224447388dd1006) (w 0xfae000830511a2 0x221c06a83cd1109 0x22c441887b1102 0xe6423583a30e72))) (q (q (w 0x21bc121860f0072 0xe6423587390116 0x2d0c68c889b0072 0x1964002830518ae) (w 0x19ec10c83eb067e 0xf04129868d0d16 0x11c416d87e681ab 0x11ac0458739030e)) (q (w 0xe45a183fb10ee 0xfac06a889b061e 0x18cc18282ff05ee 0xcfc345868d000a) (w 0x3561e082530432 0x23ec4be860f1541 0x1a3400080d512f2 0xc141e082530cf6)))) (q (q (q (w 0x3e41dd88e081ab 0xcfe6e688d084a7 0x35da1e0c4db1b9d 0x1f4437e89bd0116) (w 0xd445f78757030e 0x38121f5c0390e56 0x86c1f544098d62 0x373444943eb88ca)) (q (w 0x272a205c41b0c1a 0x10ae35784298c0a 0x106c204840b07d6 0x102e55986330906) (w 0xf0620d8e1b0781 0xf0420d840b067d 0xcfe30682530906 0xe3408586ed0f39))) (q (q (w 0x2f467884011706 0x239419d88eb10da 0x120c32a88d11122 0xf0419f8e4f0836) (w 0x106c2048ab30d5e 0x18cc18282530906 0x35410c860d000a 0x22c500824a817b)) (q (w 0xf240de887d0e3e 0x26840c3855f0072 0x447089a31142 0x1a3419c833d1566) (w 0x86400280bd0cf6 0x86c1be40bd81aa 0x19ec35789830782 0x44bc84831566))))) (q (q (q (q (w 0x227446d897f030e 0x3543068219017a 0x35607c88e0817b 0x42e10c80f98002) (w 0x32c493826d11c9 0x2344307824317d6 0x264c05489b0837b 0x62c0bd803512be)) (q (w 0x22c28180d901a6 0x22045f28aac82f7 0x5ea125c87f10de 0xd4400687570dfa) (w 0x18f4461417b842e 0x4bc15382db0673 0x18cc1218be504de 0x241a19dc6af0d62))) (q (q (w 0x183c19d433d8c0a 0x3f4062817b067a 0x1ac4357824b0e56 0x2f9406689d282f7) (w 0x37ac485860f0486 0x1ac4357817b136a 0x6f400283070c7e 0xc1405e82190216)) (q (w 0x2a6c20440cd85ee 0x30f419e417b8926 0x86408581bd019a 0x33617b8305017a) (w 0x31406681ab11f1 0x33617b83050216 0xc3c4358aab0495 0xab418882bf07c6)))) (q (q (q (w 0x31408581bd019a 0x4319830505ee 0x2382066c0bd0432 0x30f4480410b837a) (w 0x5ec61e8904837b 0x33433d868d037a 0xfb418280010c66 0xc1417b80010216)) (q (w 0x140a05ec0bd0432 0x94a066c2170316 0x2f610c80bd1ace 0x163a085c08b0511) (w 0x16ac0c2800d02ee 0x26fc15f808b0a06 0x1cac4d7895b1102 0x2e0a0c2c21b0d16))) (q (q (w 0x25ac0c283b30116 0x86c34580fd0072 0x2a437e80d2830b 0x3406781770eae) (w 0xafc0458503027a 0x25dc4a5897b10f2 0x1a2c10d80f7030a 0x1cac07e830705ee)) (q (w 0x362067c655198a 0x13b41c7808b07ee 0x274c44389c10072 0x33140678983136a) (w 0x183c13386551612 0x33e39580fd0486 0x2fb42c9852b16ad 0x6ac13680cf0d5e)))))) (q (q (q (q (q (w 0x1431980c50c1e 0x2f410c80f911b2 0xec4484400585ee 0x1ac42498d45153e) (w 0x1418280f911b2 0xac17f89170432 0x14ac31540cf8062 0x1abc07bc59316ae)) (q (w 0x241427683131216 0x224c47d8903019e 0x86407c88d9000a 0x245c05e8633060a) (w 0x16018802b05fe 0x33e20d860d1b99 0x87a0c2c39b1ab1 0x86407c8483019e))) (q (q (w 0xbfc48b80c5000a 0x782002c0310056 0x4bc0f182ab1742 0x84c61e826f0676) (w 0x18cc062860f0486 0x33c0ca418b91f2 0x1410c818b04a6 0xbfc1828917017a)) (q (w 0xac01880c505ee 0x3143588410800b 0x13b436289a6817b 0x26845fd81530d1a) (w 0x11ac4d280bd094e 0x267c48089790d56 0x2a046c980011142 0x1b1205ec0f9018a)))) (q (q (q (w 0xa141db815309f6 0x62e07e8655198a 0x13b40408c310eed 0x86c3628b8317ce) (w 0x228a0cac1530072 0x65623281950726 0x65445586d11369 0x5c51e872a8427)) (q (w 0x343c4d78039015e 0x3f433d8213114a 0x90453188f91b26 0x18cc16b80bd198e) (w 0x122434581948427 0x193c266807d0f22 0x84c68c83e70c9a 0x298c47c8d9301fa))) (q (q (w 0x18cc16b80bd198e 0x86c345851680fb 0x22744bd898312fa 0x331c53188f900fa) (w 0x1f631982d7017a 0xe40578211002d 0x1394588868d129a 0x193c39584891136)) (q (w 0x171c35784d70c9a 0x298c6c988f900fa 0x18cc16b8cc701fa 0x5ea03ec0bd0842) (w 0x113a0bdc6330d62 0x53e156855d029e 0x53c1f58605114d 0x157415682dd0e56))))) (q (q (q (q (w 0x238c26488e4829f 0x65412483ea832b 0x1d6c37e87a101b2 0x1cac1a78be70eae) (w 0xe410d84650aba 0x13b40a986c48427 0x92647188e50433 0x61c557870d1379)) (q (w 0x86c1a78be70eae 0x18144de424b8072 0x924125815304a7 0x84c26d86510aea) (w 0x2242109c4650aba 0x53c10988a70c0a 0x10a4475414f8c66 0x92e33d814f0427))) (q (q (w 0x140c5f380330259 0x61c276815314ca 0x260c4be8cf10436 0x252c40b897f12f6) (w 0x92c44e88db12ee 0x1574210863f0cf6 0x2f403e817b01fa 0x9b615f86ee8497)) (q (w 0x53c63388eb110e 0x1a3434589c0829f 0x21e40c3826c8513 0x2274155c8db12fe) (w 0x92c68c8289029e 0x2f403e817b01fa 0x220c21d853e829f 0x11c43ab86ef0e42)))) (q (q (q (w 0xe415682db0696 0x11c41368dc28497 0x18cc125864f1556 0x226c357842109ae) (w 0x135c395855d11b2 0x5ec0a786af0842 0x1ce2125c0bd00fa 0x1a344ae430f8116)) (q (w 0x2f40bd824b0623 0x61c346826c8497 0x236c4bf897d10f2 0x1abc26b824b113a) (w 0x108403e817b029e 0x44d3407d817a 0x84439d85b8817b 0x5ee0008978829f))) (q (q (w 0x267c4d082930431 0x86605e80011142 0xfc2125c0011341 0x144c5d583df00f2) (w 0x36427380810a2a 0x1d5c53386fd0cc2 0x124c358834f0ea6 0x86c2a2807989a2)) (q (w 0x34ba189c0391b26 0x221c05781450566 0x364c18989b51216 0x11ac27243138072) (w 0xc4e2b583130677 0x124c22285ed1531 0x1d4c50e8b8e867f 0x21a44498797015e))))))) (q (q (q (q (q (q (w 0x10341c4437d9146 0x139c04085131756 0x299c37e866101b2 0x124c35887530eae) (w 0x2f7c43b43b189a2 0x1aac44243b18762 0x240a1efc87f10de 0x11ac6838a1d1766)) (q (w 0x5143cb83b10ea6 0xe418983cd07be 0xcfc2b58d9306fa 0x30ec5c74313864e) (w 0xe423580af028a 0x22ac4da890b110e 0x26c40a788c08763 0x241c0a788b487c7))) (q (q (w 0x307c10888c687ef 0xacc1f183f70d56 0x226c01c83df028a 0x1a2c1d883cd166e) (w 0x13446c9833f0626 0xc4e19386b10ad6 0x343c4da81b1110d 0x43428543cd8436)) (q (w 0x101437289af10fe 0xec43638143015e 0x32340dd80130b2a 0x1c843d0819101b2) (w 0x1d5c3ad8a670dfa 0x2f9c1a780170ea6 0xa4c144872b079a 0xbb411a40138072)))) (q (q (q (w 0xc9c67880130287 0x1620c8c31301fa 0x2294276873702a6 0xa240c888a31156) (w 0x241202cc31301fa 0xacc0d88d2f015e 0x1cac72984e50daa 0x64601c829301fa)) (q (w 0x23e44ae823b09c9 0x8ee176809d1b22 0x53c4618489166d 0x1a344de88810566) (w 0xe411d872b0322 0x1ef20a7c6af0526 0x338c62384470b62 0xd14454854b071e))) (q (q (w 0x100c158834d0412 0x2cdc28483db111e 0x12d450987150f42 0x1cdc6ad87f30fe2) (w 0x22940a9868d09da 0x227c3fe88991146 0x164357814f114e 0x166193831301fa)) (q (w 0xcfc47d841310f1 0x33cc39b414f8ad6 0x1a2c10d814f12fa 0x53c59b8ab08323) (w 0x280a0a7c6af09a2 0x23ec43c8209847e 0x25f43468c8f0362 0xa4c0c88983029e))))) (q (q (q (q (w 0xc9c02c889d12f6 0x26c430288e280b3 0x10042768d04829f 0x16602c84be8477) (w 0x236a189c5830e6d 0x16448b43cd87da 0x14015803100fa 0x331c11c882080b3)) (q (w 0x1aac4e9407d8526 0xa141b8818b136a 0x99c32a8a630eba 0x5ac03e82890526) (w 0x86c28b88fa850b 0x25ec4c1897d14c6 0x5ac03e8289050a 0x23a203ec63305ae))) (q (q (w 0x1bc2e785ab1bca 0x1d5c3ac87210de6 0xa4c2b2821b0692 0xa160bf86ee80df) (w 0x1bc4758ac308de 0xf6e2ba851d0c7e 0xf8e045817f0e71 0x2b0c237846b028a)) (q (w 0xf6c34588eb136a 0xa4c28e863f0072 0x22f4345828487b7 0xf6c46d898310f2) (w 0xf645f98a9f16ae 0xf2424984d11416 0x1b4a1ecc6330d62 0x5404281770b56)))) (q (q (q (w 0x3245c18be70afe 0x26bc0a984010126 0xe414989571046 0x241200ac21b0aca) (w 0x370c08d437186e2 0x5d4045833907b7 0x1bf439086f301b2 0xd3c0bf87570eb2)) (q (w 0xe407e829317ce 0x11d4144821b0aca 0xa2407e82930492 0x100c09643ed87b2) (w 0xaf41948d050dde 0x3722096c1530526 0x232408d82db04da 0x18cc28e863f025a))) (q (q (w 0x265c41889670842 0x23246ea811a825b 0x54c276812d02fe 0xfb447589b51382) (w 0x4b61ec80fd0512 0x9b64718a5711c9 0x22c43f8a571101 0x1bf43d080d904da)) (q (w 0x1cac1a587570eb6 0x22041f188c284db 0x1cac136868d11ca 0x135c5f982ad096a) (w 0x4b4357816b16ae 0x108414986330072 0x1142096c3d901fa 0x1d4c29d826d94ce)))))) (q (q (q (q (q (w 0x86c05a8a651302 0xca634681530526 0xab443c82851179 0x1abc0b584d717e6) (w 0x23ec30783291306 0x25f4346839309da 0x3f409688db12f6 0x1f407c842107b2)) (q (w 0x1e6203ec2670526 0x331468b853b04da 0x227413386551156 0x4b645188a509da) (w 0x269203ec07d1135 0x2c241c3826d92aa 0xa161338655017a 0x51407d8d0700f1))) (q (q (w 0xec41ef868b0436 0x260a03cc2930072 0x1e447d8981076e 0xa142b5833f0eba) (w 0xa4c11c82670caa 0x2ce24980b280f3 0x5ea03cca0f00f1 0x3ee14480fd0432)) (q (w 0x36443ae818b06e1 0x159400982ed013a 0x3f414982670caa 0x4e03c80fb0512) (w 0x31cc44382091215 0xa244da89c10362 0x4c0c8897a8317 0x1e414980fb0316)))) (q (q (q (w 0xfe4084850a8027 0x177c15089af10fe 0x1b1c06c85a5015e 0x299c37e87a10cbe) (w 0x1d4c3ab875b0e92 0x366395834b1a5e 0x230c48282110825 0x23ea07dc9af1102)) (q (w 0x287474489770242 0x1d4c01c8033005a 0x3ec3468bc501b2 0x30f415682eb05da) (w 0x4c357859302d6 0x4e149807901fa 0x2f4584812504d9 0x4133833711c2))) (q (q (w 0x18c42e6402d8caa 0x282a03cc5ed0c5e 0x124c26880791636 0x1bc4c040d98d62) (w 0x167c06c868b12aa 0x331c50582ad0aea 0x124c2688a9f00f2 0x283c3588293005a)) (q (w 0x26fa016c01300fa 0x1c843798d8b02ea 0x1d4c3ab875914ce 0xabc5b3801512aa) (w 0xc4a00ac2930492 0x23ac4da89c1055e 0x25f472e8b6680df 0x1bc00a88db12f6))))) (q (q (q (q (w 0x5607e82930512 0x1b2c05b818f04ed 0x23c255807f0116 0xa8433087e91aee) (w 0x1d5c3a48a670dfa 0x54c5e28d2f0ea6 0x255c41188e3135e 0x257203fc0390526)) (q (w 0xa4c03f80b78626 0x2d5a03fc16b055a 0x2e7c21683850c62 0x1abc3058bfb1672) (w 0x1d4c73d897a81b3 0x25743468bc500fe 0x3f400a816b055a 0x4e1498013005a))) (q (q (w 0x15ac19f8d9306f9 0x4b200ac0011142 0x229466281530c16 0x228c44e846b0caa) (w 0x3052016c8ab0d16 0x22a450583dd0b3e 0x2a7c03c855d1c3e 0x1ac424984d1002a)) (q (w 0x1f4455868b005a 0x5600980011142 0x356c25a8bd316ad 0x22940a9868d09da) (w 0x228400a86af0166 0x2274451846b0002 0x16403e89170026 0x4e002802b0062)))) (q (q (q (w 0x1a00ac3bb12f1 0xa840c48bd50fea 0x1c843798b8f053e 0x1d641d28a1d0e92) (w 0xe45d787530eae 0x1e14980510436 0xb60098cd70055 0x13c427584b307d1)) (q (w 0x15fc1ba851f0de6 0x3243ac8be70d8a 0x29940a984790802 0x268c40f89531342) (w 0xe414983bb0436 0x33c400a80bd00a3 0x386c47a40598512 0x1f6241860d0836))) (q (q (w 0x183402c841b14bd 0x5402886f680ff 0xfaa028c28919e2 0xa4c4728881057e) (w 0x345c1c6870e8193 0x1e8406484790126 0xa4c10d834f0eb6 0x10ac47540c98e56)) (q (w 0x2acc1e082ab0192 0x183403f80510906 0xbac027407f8512 0xe9415988c3000e) (w 0x7c4de895b1102 0xd3c3ab87210376 0xa4c10d80390e56 0x32341c68d58800f)))))))) (q (q (q (q (q (w 0x1bf400384790126 0x31410d834f0eae 0x120c72a872b0526 0x27c437640078072) (w 0x296c6978757014a 0x270444384790566 0xa4c3068039000e 0x3954395841b0512)) (q (w 0x52c47d40078906 0x21e452d8753095a 0x395470d800712fa 0x183402c84830836) (w 0x1e1448cf10526 0x2e0c00fc25311c9 0x120c0648b150102 0x1c1098051079a))) (q (q (w 0xb4144807f122e 0xc400980050056 0x4c5598326800f 0x1e01580070d5e) (w 0x2282016c0011141 0x1c00980011ace 0x269c1db8900800f 0x2c244d2404f934a)) (q (w 0x54c2bf838d0b56 0x86c2b284010126 0x541dd89a71342 0xa4c00286550512) (w 0xac009800719ae 0x1c0158a0f0062 0x16644b82b680a3 0x5d4485407f8906)))) (q (q (q (w 0x1ac39086f311f6 0x2f143a987570eb2 0xe6c56f81b9122a 0x1f448b807f1ab2) (w 0x195472a8cd70512 0xc41498005018a 0xac028848317da 0x1f6009860d000e)) (q (w 0x2d9a03fc483043d 0xa4c04988e50076 0x299c5e387d88077 0x36d46978753014a) (w 0x23ac0a98479055e 0xa4c01c803b1382 0x18345f682891c36 0x245c1c6839b129a))) (q (q (w 0x335c03f80cf056e 0x144241841b00fa 0xac01880c50caa 0x1e0038013000a) (w 0x120c66b805900fd 0x4c00380011142 0xac01880c50caa 0x21f432b8bde800f)) (q (w 0x1c5422285330886 0x1d0c2f387530de2 0x303c31286df0e82 0x245c0de827f015e) (w 0x11ac2a4838f03ca 0x44cf89a3134a 0x1ac409f8a8f02f6 0x4e002802b0062))))) (q (q (q (q (w 0x267c4d288b91341 0x2b5c61c80bd03f6 0xc4062817b094e 0xb0c386403b8056) (w 0x15644a4858110fa 0x26844d388bf15d2 0x32ac4d480011346 0x15dc2e94051866e)) (q (w 0x1e843798d171716 0x16ac0fa87f10fde 0xd0a02cc5590802 0x1d4a03eca8f047e) (w 0x1fe3068bdf00d6 0x1fc43e82ed0529 0x5c42d4822680ff 0xa7c32f83a9014e))) (q (q (w 0x1db42758cb7171e 0x341450e874914ce 0x2f7c15987530eae 0x24e2ac840108f2) (w 0x1f4310807f1201 0x54c23c8059134a 0x207c4a989a1134e 0x14448b80011346)) (q (w 0x18345f580150512 0xc419b80130076 0x31ec00380050056 0x514045827a8027) (w 0x4e00980f8802b 0xee043849301a1 0x85c105870d137d 0xce42ac82b10b02)))) (q (q (q (w 0x99c22087c70ed6 0x139421187ae80a3 0xf9202cc2890ed6 0xe5432f89f90eca) (w 0x24c2758a670f42 0x240c68287530eb6 0x2f7c4c789571046 0x10040a981b10566)) (q (w 0xab411a887e80fb 0x6b447c871918e6 0x1fe0a983370c42 0x1fc0d8807d1361) (w 0x188402c852d12ba 0xa2407e833700a2 0x31cc47d40518076 0x85c1a640598c42))) (q (w 0x16422088bd0562 0x1cdc0a987f31426 0x245c028897b12fa 0x14018833703ca) (w 0x1c009803b0512 0x28c9690056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136897721180225),(1,76776124606936078403248191),(2,9187379338459872763967),(3,9187379361000331345985),(4,2064508),(6,2596366326361586457937370323034117),(7,520002966836493523649067391161442771271684),(8,139653010686105),(9,9187433421788045836353),(10,217897094246439658364829114390),(11,21269432945554720837013209443140288520),(13,54407270264867203918012468),(14,100616656707686),(15,125359359426656),(16,15827770339337037340745),(21,1135017065783951425),(22,9187433404195859341352),(24,69827041959960),(29,1139547610023633077),(31,8892303531561723437201),(33,9187564039926101377176),(34,109962505535640),(35,65289373713512167852130448),(37,1121506819476488249),(38,17114800224),(39,594280739913849585338782588969),(40,5050914271444790743411667596410945),(41,77380439974340196941873320),(42,123157382930528),(44,33234594567915662555332554295796523033),(49,64986884071755370049175686),(51,122512619338119789594256380648257753235460),(52,1139547611097391305),(53,8377244302627657313404411131134007),(54,76775977064535083055751366),(55,326708294968864254552408273560912628482073),(57,1605732),(59,1031443625975128242),(60,9335183030712350212309),(71,693273021061321341265286209541),(72,6715430064190141243455),(74,14130669884555758592073),(75,4340886316135364711461352035237953),(76,1022577162761897704512578576437),(84,1764762774112797123438590556241924),(85,851283146057941036),(86,8265006135112823676953),(89,9335174030110769291477),(90,21270224078383899915236427015643275296),(91,4543574214284487594157941662875673),(94,9187559529174681911361),(95,633902377437122862257838407832),(96,117658348617879),(97,106180229023547274675281792488792834252806),(99,119688341966159519812812806),(101,1040435979809603753),(102,316946805937996529653548032025),(106,14228553812),(108,76473745654668521815843014),(110,108202661339699891323461673),(111,6494015113553058668695),(117,263409364281494835454388893334736641538110714181451782),(119,972861642219094151),(121,7969754636150751002769),(122,17181909207),(123,77380587633874376429707477),(124,1121512867528433729),(125,37222724768294989764715703817113772057),(126,1008923977697665049),(127,9372067521007771959420),(129,2064437),(131,633902076238798224965972132014),(133,316932297057183644436845010969),(135,118211795673241),(136,140204443893817),(137,125356540403766),(140,11843841090013333520444),(141,1139536614571597997),(142,1121522215592321205),(145,71031402511887019873124508),(147,77380661164108104548483206),(148,130869688240410236721250326),(151,117658147291287),(152,338961118958637128353045748582636823322777),(153,1139543211641413805),(155,74356907868128918665347224),(156,594280740504334594718378745956),(158,792320314938127971691268382745),(160,9298280534815382954049),(161,139102516584605),(164,9297996777242667491372),(167,125358688338006),(170,9298113868633955835929),(171,9445602263283052814470),(173,42041135712960041258125250315202232376),(174,626472924403031017717413519558),(177,5192853998051396058752934149816464),(179,314466089676631048810945503254),(180,338961118593462137645365913759520077021225),(181,1139547611097505980),(182,11437233557518107828246),(183,1153060059783069782),(185,257522661737771761182796259363),(190,77378373745326065670398086),(192,32154463422797814247196951712164522093834888527878),(194,75264118741675603815481496),(196,732891939054749633958316810245),(197,2821370975909092773379184414777467323376140313),(202,479154795349444686486785171103290071875616),(205,562167740377466249357919448099724821192744),(206,109962505420839),(210,140754200223945),(211,100067236446375),(212,126455515512999),(213,5132066188548827254780361274794136),(215,1427420572267030234156165837579440953621684246),(217,794825212963138744776158330934),(222,1153058408032272438),(227,1121528809709043769),(230,6288118970720094982118748662988855),(231,2854834346530594336544846343790418167809343529),(232,12655042965143426965591),(234,279807698175895012607900786705),(235,136904298799297),(236,1135039056150782017),(237,12618036870511575359561),(238,96718677692073663508447261),(242,16980074677),(245,1121528813736173749),(248,633898145569452301115756511366),(249,12618036868861838139465),(250,14093889002892973367358),(251,117110270763165),(254,1144046262788374705),(255,5071211536932491250450796930990230),(257,864791194214916153),(262,111225898279992141828972585),(263,911162558709727164258098618413),(265,131956697628784),(272,2064632),(275,2150185509078721673959301611405318),(282,117110606307485),(285,1427420574925668769894960024868417477525569561),(293,9187487471580643852353),(297,125359358738485),(298,138554573095024),(301,1080994217730908304),(302,21269432965362668307553994996195704849),(306,9187451444438664528022),(307,14362935495),(309,104465886920854),(312,1121527162387873894),(313,69822587350208937536323718),(315,316932297389292599456018251808),(316,11437445230550093045801),(317,217896187293811511616619069460),(320,732891938021731965830582026265),(324,1080987064529313857),(326,792320012706673069134493163565),(328,626473226376236005192010940587),(330,103366241001556),(332,626468993623058681417635709084),(334,14093889002892301967407),(337,136905708200137),(348,1135009372758876221),(349,12550774836),(357,99517413433428),(359,1153058408905744510),(375,564555667839405557962009550873),(381,17114833145),(382,1616840650576674838),(389,15237474509734327803945),(391,1785000614852978234564148384178184),(392,123153960394817),(393,2576106206327918440218564340678681),(394,118479416146543790589607942),(396,110513871986833),(397,869299743993495686),(398,869299743725060230),(401,77380661164111953040482438),(402,77078208348279411299393670),(403,136903425777729),(407,9408663734191557648528),(408,869292046204256390),(410,1144019321196298385),(412,594280740356715598433968185388),(413,117653717458969),(414,125356539822133),(416,105565196328985),(418,139104932995303),(434,9445877012551230595277),(437,1613958),(438,199),(439,1728646),(440,594280740356715598434639274038),(441,136904701427751),(443,21103583761454730558000626610995535897),(444,137455463710854),(445,13208332683068834390054),(446,291311949429058520956806888870392656887833),(447,11953940565911115702276),(452,125358017413317),(453,9335174023513430991049),(456,1121482074894172188),(457,314466089676631048810945503257),(460,125358687567925),(461,15436677319),(462,15436792007),(465,28413003779744714541178887),(469,125356540854326),(471,1867829),(473,594280739987717642372718010396),(474,1121515062927687744),(475,4685981958109330333737),(477,8523522113),(481,2576128492272047016320048250077190),(482,4868347821976689435936078921400349),(483,53338843453410324028398424725557288980),(484,1153060607928787101),(485,1679494),(488,1794182),(489,1925254),(490,16980516964),(491,128657491853447),(493,9335083942722240094236),(494,314470925933212749247818432560),(495,569517102317941753621516615705),(496,1153054011731583152),(499,1153060609606656188),(503,316932297389292600005908234262),(504,1080978823225868432),(505,141304358969456),(506,140204444491989),(509,5132066188548827241219528103247916),(510,255046175868089589565036535849),(511,103366241001496),(515,1153058408301559989),(516,5132068675007560307133059528540360),(521,26296534919090384597655577),(522,1008921229187940496),(523,16711852231),(524,1139547610023657655),(526,16175112236),(527,628947897159993720095179522198),(530,125354795573276),(531,138553767198748),(532,131956697071669),(548,1724930340235698246),(549,12617965620),(550,562209945475960544902112132409505773715511),(551,1139514622123343916),(554,2596462900193347126094787095486489),(555,1544791853705510950),(558,136905372737735),(559,136904298733721),(560,135252212596871),(566,117657945710681),(567,1067479014090604588),(571,140200283398294),(573,123155503849561),(576,1031445275377049801),(578,1148520721598955670),(579,9335083949321189236937),(580,139103053717600),(582,7121204404911619604625),(593,14093884498192760496190),(598,136903627808951),(599,9445881518899032973502),(600,121506639347867),(601,111225344855152483302383633),(603,140201826934967),(605,7896017197248293642301),(606,127005875396777),(607,1867956),(610,1148557009375428796),(618,111225344864155832655814697),(619,1153060605378404436),(624,1135030266232471708),(626,1753174),(628,2150175607069896720337866078683142),(633,316951037510577733511146037321),(634,1121523314097307816),(635,77078356066362034874646680),(636,1008928926708973726),(640,77682892722613246647263385),(641,38688024543114886778167321),(648,38690312124033660141101094),(651,2596388615931570110639762074574873),(652,1121531563320549577),(661,1062975420973654229),(663,2576175533993244640801673309519897),(668,1139543212245393589),(672,138554572144693),(673,1121527164602728614),(677,1035937876733141093),(686,810740296265965593),(689,53172608821835005998837569461376229401),(691,21270224053613613153623836926723596329),(694,1867901),(696,9335178538109248118957),(700,2064469),(703,21269940117222110271084279698156814368),(709,316951037621258194104105812006),(717,38688024583650032807649300),(723,309519165960682791220285775897),(727,272378244514546306219145355289),(729,1474685),(735,9408965512754818982063),(736,1121500773102297238),(737,1474661),(738,1144045712696983726),(741,41376906922374988143807826809019883568),(752,9445872500152691040382),(776,140203907670214),(777,973052003153381909922811265028),(780,7859155248598292545564),(784,105565330546713),(794,792319407653467450361688490009),(801,9372054006909886062790),(803,314466089639638480372212621337),(804,37222724768297406546304162462880399385),(814,633902378359595186578265948374),(825,77380661402821417538936887),(827,64685390504630703008088092),(828,500938018321198596926175571954483218481200),(839,114852565058374337016070204),(853,3800421132487614603289),(863,141303418986592),(867,945853897755955138313851486262),(868,14499438098204019703812),(870,14647012050793696116740),(871,14794766178158820032578),(876,2892119),(877,959369537115103293),(878,3547417),(879,15237402452140289875993),(880,193140408490553001469529890820),(881,2576106206630961551859265562681366),(883,14462598659850004201478),(885,2064612),(888,3481959),(889,3481969),(890,136905372737737),(894,3449113),(899,9187433410792929108020),(904,126456656478375),(905,3514697),(906,3514711),(907,136904701649097),(908,21103786506321093292463018965465268249),(912,3449129),(913,945850874408379425862156034100),(915,3547433),(917,1008892082800304153),(918,9076761955202617360536),(919,3416365),(923,14093884482798926438459),(927,3449143),(930,3547447),(932,3383611),(933,17181909046),(942,76776124719558513741570246),(945,3252549),(950,3449161),(951,1121515068698968148),(952,79),(953,8744815141316982169778),(954,14610298737421724516418),(959,77380144857959665224777889),(962,3383639),(965,9445881522746786422941),(970,9445872513898734067869),(971,792320315454636805206386647065),(976,3514721),(977,1867876),(980,3383655),(981,1153058409174073525),(983,1884262),(987,36574175444402937182748704),(988,9408965512754617630815),(991,1139539913710731452),(995,127006882062505),(996,95668115996806),(998,120960574455942),(1001,1148520721598988442),(1012,14093889002891899265055),(1018,911162559226249510770317238320),(1029,136905372475575),(1030,77380144655277889642823814),(1032,415961757322706005379592093700),(1034,1139516820744978580),(1037,14093884491596093202491),(1038,7969898772232433631384),(1040,1736788),(1054,594275903767840261855075115060),(1058,1724939137402593350),(1062,126035239624320043111120941),(1064,1245208),(1066,129661463554701342867070988),(1069,2064596),(1075,12148170810),(1083,1277980),(1094,6346382558636177530924),(1101,1376296),(1116,4685981958111478079561),(1117,1409068),(1132,1474612),(1135,11812544647),(1148,1490998),(1151,1736829),(1160,9482747950257939415094),(1162,837764099160416317),(1163,1523770),(1164,2031669),(1165,756688304644497463),(1166,837765198806908986),(1170,9335178527112722612397),(1171,594280739987717655566857543732),(1172,16644735176),(1175,139101174423733),(1176,1572928),(1177,846776247694631065),(1178,12987084341976047935520),(1184,1135044009791553638),(1185,1157562001754292288),(1187,77077913200375880677007494),(1188,7822284272946888998961),(1190,1638472),(1196,100615582834774),(1198,1835104),(1204,1966192),(1206,2031736),(1209,16712130686),(1210,2080894),(1222,954858789118541908),(1230,209528913956952157521741277855172460700482902417375236),(1236,139100771754132),(1267,812122821726079750339444654148),(1268,1116998272919068729),(1269,16577429685),(1275,871548476862213607912668135453),(1276,871548477452536439868466921501),(1278,115457101755155197662519358),(1279,106115020243117),(1282,1876077),(1283,139104798384309),(1284,9445872513899807908021),(1285,9445872513899808170197),(1286,693275741660924309344107044884),(1287,16980517093),(1289,3547457),(1290,9445872513899740758189),(1294,3383607),(1295,2629943),(1296,1139547609218162841),(1298,96768365895825),(1299,7379490355936701775896),(1300,117110136520857),(1301,1153058410315030681),(1302,3416445),(1303,3121473),(1306,1085473624947933318),(1307,11812544551),(1308,871548477895258300936769241117),(1309,117110606307481),(1310,959370086871089309),(1311,1121518367436087494),(1312,3137857),(1313,1126035161471426738),(1316,1108012515215204521),(1318,9335178530960543547549),(1322,140204444491977),(1323,871548477969045276132096270368),(1324,1860038329056813078),(1327,1139545959749345461),(1329,12617965749),(1330,792320314347832162432544219161),(1331,3383679),(1339,16711876823),(1341,990910679572979860),(1342,16711876791),(1346,1139515171880214682),(1349,9076770979996407218326),(1351,17181909223),(1352,9445881522747860492493),(1353,1153061709319864508),(1355,9335174021313602404500),(1356,8302007727800892956829),(1359,140754200355032),(1360,1153058410315129045),(1363,12282405012),(1364,17181909171),(1365,9335178538109248176301),(1369,140754200223957),(1370,1112506218566819993),(1371,3137889),(1372,14623272684219631126490564419997843476),(1375,140754200232119),(1378,9482581286284998475860),(1382,129757741752521),(1383,77380144799410671918325920),(1384,1139532212229275676),(1385,139104932790465),(1387,139104932995288),(1388,140754200109209),(1390,837769594772398143),(1391,16980418733),(1392,15369674953),(1394,106114751733872),(1396,99516339626068),(1397,9408839395470833500310),(1398,72543814291110806080848008),(1400,1157562000948854848),(1401,9445872513900143411373),(1402,139101174407346),(1403,1876102),(1405,31133049917339089525587993),(1408,11342512263),(1409,869295345141883030),(1411,693275741144415474181533311001),(1413,1474645),(1415,9187491964736656031880),(1416,139104126631980),(1417,1135007715773882427),(1424,139104126632036),(1425,15302557749),(1427,1153061709319864540),(1429,139100369076397),(1433,125908377215085),(1436,139104396026052),(1437,140204444623064),(1438,136905372664001),(1439,139103590449325),(1443,1135006073687121981),(1444,16913170485),(1446,138552693653556),(1447,1085463728806477960),(1448,9445872497403911602276),(1449,140204713124056),(1450,609123930057148854766536884358),(1451,9445872513900143747292),(1453,837764093053476917),(1454,9445872513898264404125),(1455,7379269648765816676439),(1456,14228553849),(1458,1474681),(1461,1736825),(1462,65289853292827638014066824),(1463,1582191373794443236556237485244420),(1464,128657491853509),(1468,108203546837467422882717769),(1469,1148524020133937302),(1470,9297996750854388424749),(1471,2596309379608474481973849087016980),(1472,9408979025753261441212),(1476,1148557009039663292),(1478,1085478024068276377),(1479,11437553315291949621270),(1480,131403384955016),(1481,869292046472691846),(1482,110512731136153),(1488,16980467941),(1489,9445872513898734166197),(1490,1139531116543770772),(1492,9445602264932320223377),(1494,136905708413121),(1496,170436516577287),(1497,11437445230550160171049),(1501,2629913),(1502,3514649),(1505,16980598910),(1506,792320012116377258776055971865),(1510,1153058410315129033),(1511,968378385771675801),(1512,15973802119),(1516,17114816570),(1517,139104933036225),(1519,792320313167227029267520135193),(1520,871543943390394556651951104032),(1522,15503646889),(1523,21269757464108379263739997547701469192),(1524,1157562001888608352),(1525,139104933036273),(1528,139105067278529),(1533,1139547611097522392),(1535,11843273600171770306601),(1538,2048741265551575773503484044935176),(1539,12148170806),(1543,11437373172956122243097),(1545,138005421367489),(1550,11843201542577732378649),(1551,215421214094099937019488895001),(1553,140754200232062),(1554,8302007727799416561821),(1555,812120101421584147896101838865),(1558,1135044009791553622),(1559,21269432945554116374103402128552935432),(1561,136905372737689),(1562,2596363850481581705682712344657945),(1564,16711999704),(1566,17181909175),(1567,9445872513900143673549),(1573,75264709041989007291842644),(1575,2576175533993502895218705243242521),(1577,9371972910221762240575),(1580,100064081485887),(1582,9076653868811560542377),(1586,316951037621258178709802115113),(1590,17114800321),(1593,316951037030890310757058535449),(1594,16711868617),(1596,8080529691580627828893),(1599,136905774383190),(1600,1400667868462891030),(1602,136904298799287),(1603,9187564039927376715936),(1604,9445818439364506919072),(1610,77078097811945552831226054),(1613,132504104542374),(1614,1107986125795147926),(1616,2941239),(1619,9445746396616224137249),(1621,12550840493),(1625,3023169),(1626,97021019899522999416127536),(1627,11437553315291949621286),(1628,102262970523709),(1632,5192923331760982463072209833967816),(1635,9335178538108174639292),(1636,1148557009912176828),(1640,138552693653588),(1642,1148557009912217778),(1643,139104932864215),(1644,232759326963668701521337565204),(1648,11437553318590417379366),(1650,1153058410315030729),(1651,1153058409308397769),(1655,23386869882630504855048780392859421664717190856736),(1658,1080990369708310633),(1659,945858734049520399990001221684),(1662,990910679707459780),(1670,11474446824332237398038),(1671,8855446054062535483441),(1672,11474298200596664598550),(1675,871548477452536443167740338208),(1676,1153060607123480733),(1684,128658230165717),(1685,136905708200149),(1686,871548477895258300936769216537),(1689,136905708183753),(1690,136903493492919),(1692,732894659137843769623208861734),(1694,12618036865563303157782),(1696,136904298922177),(1697,1148554808472903833),(1699,140754200223897),(1700,17114800369),(1701,15237587135462965567550),(1702,594271669280497854515320791065),(1705,136904701427878),(1708,9187446939738518765720),(1709,316951037030921854098539528224),(1712,136904298913985),(1715,16711868629),(1717,17114800353),(1719,7969817686545936883848),(1721,959366238379024541),(1722,619044377214654560521313239220),(1724,5679691240592760579824047595192345),(1727,792320313167227029817074647065),(1728,1135039056150536257),(1729,100067236438119),(1730,93695551328666912121233430),(1733,14093884482798926438462),(1735,792320314347832160783813763101),(1737,100059920670745),(1741,1008923978503487577),(1743,11843381705806361141310),(1744,9482747966749674209344),(1746,136904701550745),(1749,792320314938127972792055300137),(1751,11437553315291882373142),(1753,96718530190178667668627501),(1754,792320315454636805206386843680),(1755,141303955857520),(1758,141303955193920),(1760,76171514105143635567362132),(1761,139103053717532),(1763,8154280603887161753628),(1767,990910679573217414),(1768,115457138711699237825372215),(1771,15302295677),(1773,9482747967849185853504),(1774,9482747976645279006784),(1775,1157562008532287552),(1776,7896071249241727221809),(1777,1139536614839287852),(1783,1736805),(1784,990910679707459718),(1785,114910307860625),(1786,137455463751858),(1788,139104731226295),(1789,2157963264886895717932710352490859353611458948096508239892),(1790,141304224751742),(1792,9224480051020600803506),(1793,1121505171081592934),(1795,792315780876008606474164371481),(1796,792315780876008606474164346905),(1797,1153058409174196436),(1798,8855446032624005152833),(1799,619034704184649047666267979927),(1800,16711852118),(1802,9482747975546706886752),(1803,9445872493555621273726),(1804,12752183431),(1805,1108004270019068039),(1806,9408979025752724644060),(1812,121510330073116),(1816,102266661511229),(1817,9335119983065339117739),(1818,129660541032845124865015828),(1819,12147916861),(1825,106692426240240859199438880),(1829,869290396399902854),(1837,119311441272952),(1846,1153060608666992827),(1847,1867861),(1855,16912908409),(1860,124829486653684493463330878),(1873,12618536786563089236035),(1874,117656267792479),(1875,138552693170260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a403ec42f0c9d 0x89c1d4407f85ae 0x74c27585310786 0x198432f8197014e) (w 0x32dc5c7829f053a 0x28743a48a670eda 0xac45e287530eae 0x240c4d988c10a92)) (q (w 0x263c4ab88231362 0x21c63988f8810f 0x195c223408792ba 0x1d0c37887150a66) (w 0x15241c78c0f0e82 0x26f448289bf015e 0x21e043868d135e 0x25ec4be868d00b1))) (q (q (w 0x2cac03f8917010e 0x2fac1a285eb0bce 0x2b5c0e386af187a 0x14062833700a2) (w 0x1c009803b01fa 0x2202028c0310056 0x28743a98bdf0766 0x190a02cc371196e)) (q (w 0x47431080590c16 0x2e840f28143122e 0x11433d86af031a 0xcdc13380510f56) (w 0x1401880c50caa 0xac00380130076 0x21fa028c0131ace 0x26c447183fb019a)))) (q (q (q (w 0x2bc00a40598536 0x19846538db480ff 0x1cfc3a987ed19ee 0x303c0a74087943a) (w 0x1022043c6b1010e 0x124c31185e90bce 0x24e009802b0d62 0xcdc145801b0159)) (q (w 0x183c6fc401b818a 0x9846508b78814f 0x13940578393137e 0x25f2056c01b01fa) (w 0x32607e897b0726 0x2b44da83931381 0x4e405383710192 0x1b1a053c01b01fa))) (q (q (w 0x345c3cc8a670dbe 0x53c00f815309da 0x2b65f282890036 0x242a064c0c911f5) (w 0x26d4067c9c10726 0x29c5f280c9015a 0x22ca053c01b01fa 0x192416182ad1556)) (q (w 0x2202056c01b10da 0x53c0578393002a 0x2202068c01b0756 0x1a344d7890500fe) (w 0x135c06880ac80ff 0x18cc05386af187a 0x652053c0fd0842 0x23940a98723156e))))) (q (q (q (q (w 0x150a090c0fd11b6 0x197c4d985a50346 0x1d4c533881b0e6e 0x484157895d178a) (w 0x183c5f5828900de 0x6ca092c01b04ce 0x94c0a98bc50e32 0x48415780d1020a)) (q (w 0x3f40d6828900de 0x31cc468412d8036 0x19a09cc8e311ca 0x9dc0cd8b8f032e) (w 0x1fa4330808f0956 0x1bf45d882a10d8e 0x28743a48a671d12 0x54c5e287530eae))) (q (q (w 0xabc068810512ba 0x6c07e80c90272 0x49409683110b8e 0xc404980a7122e) (w 0x1c0d680050056 0x27a033c0510026 0x17a454b80c50792 0x24e24986b10c46)) (q (w 0x240c485858b1211 0x3442053c51111f6 0x11ac0578ce1071e 0x26d4475890b13a6) (w 0x634053868b1306 0xfc403a807b038a 0x45428a851b09ce 0x1674049891705e2)))) (q (q (q (w 0x17a46638a0b152e 0x30f431180790c42 0x2cc268806d15be 0xc419b86b10926) (w 0x99c00980050056 0x1c033865500a2 0x1d649388e480db 0x1e659f842d0235)) (q (w 0x10042a785ab0afd 0x26d44d98de102a6 0x1ee19b897b135e 0x2602049cd4b137d) (w 0x54c27689fd1a2e 0x1d6c53387a10126 0x2f12049c28d0ea6 0x1ec04989c11b3e))) (q (q (w 0x1d403c8339057a 0x1f1c53e8beb0cf6 0x3f4133860f187a 0x1e640ca40758036) (w 0x239446881530dbe 0x32407e88e311d6 0xf6a03cc01b0512 0xe4c05788c3002a)) (q (w 0xa2407e83710126 0x99c32a875d09ca 0x3f403c84e5019e 0x241200ac0750036) (w 0x1e842728a570dbe 0x3f46bf87530eb6 0x2b403f872b0036 0x2d5c26b82ad096a)))))) (q (q (q (q (q (w 0x1d400a86af02d6 0x5607e84210c66 0x26cc5e28a411035 0x2b7c19c4075935e) (w 0x99c3e380750126 0x1e6157828901fa 0x1d40a9837304ed 0x1d615789af1206)) (q (w 0x28743a9828d1bc5 0x1d411d8905181e 0x48415780790192 0x3f4133828900de) (w 0xeb2037c0150036 0x14c41e18b6f006a 0x197c330808f0b62 0x26437e876d171e))) (q (q (w 0x65c0cc8a1d14ce 0x2f1413b87530eae 0x26bc48189b302a6 0x1d64c789571046) (w 0x1e60b582ad016d 0x25ec4d7868d00e9 0x30f4156864900f2 0x1bc357816b01b2)) (q (w 0x3f400d8015122e 0xc4133806700da 0x4c00380050056 0x25b40098d6700a2) (w 0x8440c18be6800b 0x4e17f8312800f 0xc4062804b02a9 0x44804015800a)))) (q (q (q (w 0x443e401b8c1e 0x1dba015c70705aa 0xc1434089a703ea 0x1d4c53381eb1202) (w 0x240434083050696 0xbd464280011356 0xc419b8105028a 0x54002849d055a)) (q (w 0xae015814103c6 0x2d341698001117d 0xb5c383402b8056 0x11544d2402b8056) (w 0x240463a8717133e 0x40ec89a7190a 0xac48b82ff002a 0x5601880050dea))) (q (q (w 0x269c10b83dd1349 0x364c00088bf153e 0x5420c82eb0d62 0xac48b87070dea) (w 0x1424e82ad0062 0x229c2fe88ae802b 0xc406282930096 0x7d44e4402b800a)) (q (w 0x19542fe8c5300a3 0x243c36f89b880cf 0x31d438b80670122 0xd443a98a67190a) (w 0x1bd401581d9042e 0x1bd412a8031000a 0x17f44624067800a 0xc40a280670156))))) (q (q (q (q (w 0xb5421382d3055a 0x2a642f4862880cf 0x127419b81e305e6 0x2722036c067000a) (w 0x1d4c533881b0bfa 0x1bc3cb842480df 0x18a438b85e91532 0x1be002849d0062)) (q (w 0x1d4c533881b1281 0x2334174888b0f2e 0xac0ec849d00de 0x245c01880050dea) (w 0x1bd412a806d00ce 0xae0028ae1000a 0x12033cdd711dd 0xac033806d95c2))) (q (q (w 0x5401d802b802a 0x83c65985628077 0xb6c16e844f10da 0x157444881cf122e) (w 0x1a2c2e382ad0062 0x1f0c107844e80cf 0xc1404386df122e 0x12c64288e311a2)) (q (w 0x16ac2a3806719ae 0xc406285c70d16 0xe2c47384d1093a 0x1ac4673803b11d2) (w 0x19e00a80050056 0x17a40b18115152d 0x117428c8acf007e 0x19c475840f0086)))) (q (q (q (w 0xac35884d10076 0xc40628337002a 0x2d2400ac005093a 0xee2fe88a68057) (w 0x543008605139d 0xae002802b15c2 0x142033cb230029 0x303c39f87ed0c0a)) (q (w 0xb7447c8059060a 0x1a2c145824709fa 0x2b74043833c80a3 0x335c6428051122e) (w 0xa2c123806709a2 0x1ac454f8031002a 0x171c002849d0056 0x25241a740518d16))) (q (q (w 0x1b7c56f81450ea6 0x267c0ad830510fa 0x2f340d289a50036 0xcdc34580510716) (w 0x5400080310516 0x127401586b1153e 0x10c2144051800a 0x1400a8031018a)) (q (w 0x5744d3405980a2 0x1ac454f8cd7073a 0xfc0b14067893a 0x31419b8429081e) (w 0x10a201fc0050062 0x2a5c01f8115190e 0xe742f4806709a2 0x402c8cd70c46))))))) (q (q (q (q (q (q (w 0xac3588a9f002a 0x560288005093a 0x541c58a0f134d 0x14000802b00a2) (w 0xae53e8d92802b 0x26aa01fc5fd121d 0x17f44de40518002 0x314c29789b080b3)) (q (w 0x164033c5fd0caa 0x1d6156806f8062 0x314c4e48377120d 0xec15686550bfa) (w 0x3146ac839700b2 0x540a084970056 0x29f403a8031000a 0xc40a084970056))) (q (q (w 0x275a01dc005002a 0x26e420d830b039a 0x2f143a98a1d0c8e 0x22bc53e890f060a) (w 0xac156803b138a 0x1400a8141092e 0x191c487403b8062 0x29643cc40759372)) (q (w 0x21f42e08a39014a 0x313c48082d505ee 0x13b43238153122e 0x267c4d080d50026) (w 0xc40628d9b0002 0x1e63408015055a 0x1ee48586471369 0xee193806d0075)))) (q (q (q (w 0xec0258c7500f1 0x1b60028031018a 0xab4033801500b1 0x29f401880c50096) (w 0x1401d806d092e 0x166002806d15c2 0x164002849714ed 0x191c616405980da)) (q (w 0x14424b8a7d121e 0xec0258059138a 0xab40028031018a 0x44cf403b802a) (w 0x3e416b89170026 0xb414980598496 0xec00a82ad0062 0xc469a8d9280cf))) (q (q (w 0x19a036c067000a 0x7a03cc0051a6a 0x42c43f407f802a 0x3ec45240879182) (w 0x26cc63f806a8123 0x230448187530ace 0x1a340098bc506fa 0xbb448b8add0122)) (q (w 0xab401882d705d6 0x1ae036803b002a 0x191c45a810b10dd 0xab416d82dd010e) (w 0xe62043c68d02a6 0xab404389170026 0x191c44940878062 0x192403f80871146))))) (q (q (q (q (w 0xab4018807900d6 0x2b84036803b002a 0x162033c00500ce 0x541568a7d092e) (w 0x314033804b0076 0x62a02cc0050062 0x125c60f8ad7042e 0x26bc4d089051186)) (q (w 0x314033804b055a 0xbac02c8001000a 0xbb439582d7122e 0x1ae01880150076) (w 0x125c56b8c390789 0x1ac009899f0722 0xe7c16b82ed122e 0x19c025803b055a))) (q (q (w 0x40028031018a 0xe64323833c8027 0x3e43248ae104a6 0x19c02580590026) (w 0xab40028031018a 0x4e0028c75002a 0x339200ac001009d 0x3042e0403b8d5e)) (q (w 0x8fc39680610402 0x4c531404f8c1e 0x172c0b48cb880b3 0x2f410d83b7134a) (w 0x1a0412380050dea 0x240445080311b26 0x6bc12540678002 0xc1405780671b36)))) (q (q (q (w 0x44cf88a11202 0x14434080591b26 0x2072028c031018a 0x309444540678706) (w 0xc1460e834f028a 0x26e44ee890f0436 0x76402884970ada 0x4c5318d930dea)) (q (w 0x2b8444d80050062 0x373a035c00500a2 0x1d44e2406d86de 0x2202037c03100de) (w 0x119c37140758db6 0x186418280af00ea 0xb1416389170cee 0x59a03ac031056a))) (q (q (w 0x1e60578467060a 0x1d44e289b9121e 0xac53e8ae100de 0xc4028849700d6) (w 0x2d24383402b800a 0xac6eb40518056 0x24002805115c2 0x188a015c00518ea)) (q (w 0x2f44d283b70036 0xc40628043005a 0x12743588a9f0002 0x2dc200dc02b000a) (w 0x18bc31884350702 0x12742688cc70bda 0x4c002801b0087 0x2aac45f401b8056)))))) (q (q (q (q (q (w 0x86c1088633017a 0xc146398517122e 0x298c000899f1202 0x4c12580f90d1a) (w 0xac01682930036 0x299c22640518062 0xc1410d8a650ea6 0x544d089011896)) (q (w 0xb4149863f0002 0xa24245860d0062 0x14015805100d2 0x16407c40018036) (w 0x25a000c001002b 0x191c484402d93fa 0xb603d802d1366 0xb44d78c1d1209))) (q (q (w 0xb61a5875314ce 0x1bcc3d087f501d5 0x4f40ea87590eb6 0x119c276821b0b56) (w 0x23dc485890910de 0x314c0018903100e 0xb41828309060e 0x1cac6c9865519ea)) (q (w 0x23e432384e4805b 0xec2f3864f0912 0xac00980050d5e 0x1460188d930002) (w 0xb202cc49700cd 0x6c01580510286 0xe7402c801314c6 0xc406280050002)))) (q (q (q (w 0x241460e834e805b 0x364c4d780031a1e 0x13b405a40518caa 0x19e481890b1212) (w 0xedc5328c1d1365 0x34346c240698436 0x26d44e98467015e 0x14462c806700d2)) (q (w 0x364c00d802b0e56 0x50c018801314c6 0x2c42028c0010056 0x193c3268dc30586) (w 0x171c357803b0bce 0x4c002802d00a2 0x230a016c0010056 0xec2f38aab07fa))) (q (q (w 0xc4de89bf120a 0x1954016868d0512 0x298c6c9801b0056 0x41ce80590026) (w 0xe01880c5000a 0x229445180791125 0x1fd44fb8180805b 0x1d6c37987a100a3)) (q (w 0x1caa033c4ed0eb2 0x241460e834f0286 0x2fec14489af1a1e 0xb40018c590056) (w 0x125c531801b1b26 0xc400280130002 0x86c6cf8a6480d3 0x1ae01889031216))))) (q (q (q (q (w 0x7b40f781f90479 0x1c02485751182 0x19401988550966 0xcdc2ad8189001e) (w 0x26c44ab821b02a6 0x1d4c5338a1d0eb6 0x1d6437987570e42 0x86c28b821b14ca)) (q (w 0x3e2338392800f 0x3c4da8ae1000d 0xa2462c806900d6 0x364c016800317f6) (w 0xac009803114c6 0x1400084970036 0xa9c09781fe8007 0xbfc48b86330486))) (q (q (w 0x1e01880c505ee 0x299c6c581f51365 0xc410d8a650ea6 0x126144801f12d2) (w 0xe7402c80071136 0xc40018013018a 0xac000860f0076 0x26f2003c01b000a)) (q (w 0x2204281818715c2 0x2dfa032cd0f11ca 0x12ec43f81870116 0x21b2034c8e31362) (w 0x1c847518d3900ce 0x156c3a987570f0a 0x1e843e2805080cf 0x14627687250e42)))) (q (q (q (w 0x2a4366808319b1 0x6d40198179018e 0x235c02881890376 0xc1c18482bf11ba) (w 0x119c27683a30436 0x19c70388770ab6 0xe8c10d83070612 0x2672019c46709da)) (q (w 0x340bb87570dfa 0xafc0458503027a 0x257c4c988e71106 0x86c03484670066) (w 0x1cac2ae8213060e 0xa9c0978275031a 0x19412180130c66 0xbdc17f89170356))) (q (q (w 0x183c01d8289018a 0x6c00080030056 0x45708031000a 0xc00f400d800a) (w 0xc0a7401f8036 0x29943a98a671b16 0xa2400f80310436 0xac000860f0076)) (q (w 0x25a4006801b000a 0xac000860f0076 0x166c45d401f800a 0x167c21e808111b2) (w 0x7c1c185230c8a 0xa240018497001a 0x6c015860f0076 0x4002800719ce)))))))) (q (q (q (q (q (q (q (w 0x316402440079136 0x1574016839d00b2 0xc0038ad70036 0x424b8031018a) (w 0x125c61c80050056 0x2001c0050002 0x52000c0031ace 0xe002860f1a66)) (q (w 0x125c00989eb0c51 0x17f40044007800a 0x273c30088e6801b 0xc9c003800d801a) (w 0x277430088ea800f 0xc9c5708006802b 0x1544e24007800a 0x4c021895c8037))) (q (q (w 0x1e1938007000a 0x1392001c00311f1 0x314000804b001e 0xc1400380050062) (w 0xa8c00240018006 0x64b680010c1a 0x2df2001c46714ad 0x18a2002c149058a)) (q (w 0x25cc1bc400792e6 0x4e1208378801f 0x30f200fc3bb12e9 0xbb42f0402b8d3a) (w 0xc634e896c805b 0xf9c326856f1c01 0x19c432784af0067 0x166426e8b268087)))) (q (q (q (w 0x10e34e80428093 0x174c28485a50f71 0x248c17c890480a3 0x19e22c8b5280cb) (w 0xeec034c9730c49 0x1be3498e0c80d7 0x4a03ac6911b55 0x6a2009c9170c6e)) (q (w 0x18443d7404f809e 0x1ae035896c80f3 0x17e403580310af1 0x17442d28cee8063) (w 0x54c34d8d7e80d7 0x28345dd834a80f7 0x51448789b91b02 0x7e018801e80ff))) (q (q (w 0x25b2018c0af04f5 0xad4438408785f6 0x17dc3d14091858e 0xb0c15e886c8127) (w 0x25c44688b2812f 0x26600f8820812f 0xa52053c2cf1209 0x7c66840a985aa)) (q (w 0x139c2d285ae8157 0x2b617b86730ce2 0x6a059c6a7059d 0x29a00dc0ab07ea) (w 0x6a053c9011222 0x229200dc01f0152 0x1a9c55040b58166 0x28740ce825e816f))))) (q (q (q (q (w 0x11fc64a40bd8ea6 0x27145f482ce8183 0x2f41a440c79356 0x34cc4e08691042e) (w 0xbe432a89731a92 0x35ac4e289a11186 0x14053801f018a 0x195400f801b122e)) (q (w 0x228405b88a4800b 0x7c4b68973000a 0x2a448b40058caa 0x31d40ce401b85f2) (w 0x2284607899f04be 0x303c70840b7818a 0x1d4c50e80b7017b 0x54c34982c50696))) (q (q (w 0x2de004801f0036 0xd2c3a98a1d0179 0x233434980a91972 0x7c00d80b7117e) (w 0x21343aa401b82a6 0x12d430088eb1c12 0x308c70d86a51be2 0x19544b984830836)) (q (w 0x180447140a98d26 0x2c1d086e0816f 0x35c49a8509042a 0x1e84223863501a6) (w 0x1f8c3c28a130dba 0x1a4c0a987dd0fca 0x13fc33c400b88ce 0x23aa05ec44309ce)))) (q (q (q (w 0x139c70486730d4a 0x25cc3f2800b1426 0x2bc18183010caa 0x35c1d385088017) (w 0x1e142d786dd0f32 0x16f422188e90f1a 0x19c446d84e70b4a 0x54c3528ce50ce6)) (q (w 0x18dc17b865512e6 0x119c05782f9122e 0x1e1437980bc8193 0x85c3a987590c82) (w 0x3244758e090b0a 0x2bc23386010016 0x19544b980a9016e 0x245c31b82f70d26))) (q (q (w 0x1202005c0ab05f2 0x16141cd8641096a 0x2bac33488eb0a7a 0x106c6118b3b08a6) (w 0x63405288e30906 0x180412f8261181e 0x1d4c50e865512e6 0x54c1a58755145a)) (q (w 0x17f44d840a98d26 0x2ac0548dd6816f 0x6c5a380090016 0x23e445d800512da) (w 0x2e3168e1c800b 0x6e3ca84db1041 0x16346ba82451485 0x18b432a89730c96)))))) (q (q (q (q (q (w 0x3202054c69d1522 0x2bc607846b071e 0x2a7c46d88e311d2 0x3142498a5509ee) (w 0x69466040ab8d3a 0x2e9205ec4830836 0x2046ba80c98712 0x34c67280490b12)) (q (w 0x1d0c10b8bbd11d6 0x2bc2338c0f183e 0x23940a980bd11c6 0x192c32a89730156) (w 0x136c68c80a905f2 0x7c316869d0036 0x27242358d3c8157 0x124c52a8a9f12fe))) (q (q (w 0x1d0c38a8605137a 0x2f41cc80af181e 0x33e316869d09b6 0xe6401880810191) (w 0x1242c480fd1aea 0x346432a897319ca 0x1a7426d80bd0c96 0x33c0a984fd0c5a)) (q (w 0x85c214404985f2 0x54c024814f183e 0x1a7431680bd019e 0x2a405582f909b6) (w 0x26426d8d19122e 0x18b44b6869d0036 0x2382024c01f000a 0x2a615682bd1c2e)))) (q (q (q (w 0x1d6420086f300d5 0x381c47d81530d36 0x85c22c8497120a 0x2c4858b53059e) (w 0x7c480865512e6 0x18b434e864b0aea 0x1246e388d1067a 0x195431f81050152)) (q (w 0x18b44b6869d0036 0x30d2024c01f000a 0x230c46081530d36 0x11bc5a982cf0906) (w 0x22fc34e863f0caa 0x1ec588406b803e 0x28743a982cf1186 0x1ac05e88c1181e))) (q (q (w 0x2d6c325891705f2 0x22d445984db1a32 0x1a7400d8049117e 0x7c002862d12da) (w 0x153c2ea40058caa 0x1e3c265401b8802 0x345c5f084a90d9e 0x1a6c0a9801f08f2)) (q (w 0x1ae5748aa68093 0x7c035860111c1 0x7c4d5800500f7 0x38242a78cb48153) (w 0x23ac4748401042e 0x279c4b140ab91b6 0x2f61b483671296 0x6e4c3801b13ad))))) (q (q (q (q (w 0x38243ac86f30c02 0x2ae0558541042e 0x25b405483f512b9 0x140fb80a88193) (w 0x99c52480aa819f 0x36040678b471ace 0x352430a8d330192 0x2a6002896d0152)) (q (w 0x1ee00f807b1355 0x261c3ad87a10091 0x15ec2c3899b12de 0x25744b485851c12) (w 0x1ec6998b47020a 0x30f40358d490d4e 0x140548615003e 0x7dc448404992da))) (q (q (w 0x22bc00f88a10c02 0xac45d80050092 0x79a002c00512da 0x43437386c902da) (w 0x34c12e802f0106 0x1cbc3a98a1d185e 0xd443ab86fd0eaa 0x26ba017c1450586)) (q (w 0x25a2024c9a10906 0x22ca035c96d1a92 0x2cc440407b8c02 0x1a2054c65510fa) (w 0x2ce32a801f158a 0x9841808303005d 0x359c4d780fd015e 0x25f44ad8991104e)))) (q (q (q (w 0x19544b98d3307ea 0x28b43208753143a 0x51410b83510eaa 0x2cc2c28691058e) (w 0x22fc1fa88c2805f 0x7c053801f005e 0x7c05480c70caa 0x14ec442402f8caa)) (q (w 0x17442a785a5082e 0x34cc43c84010baa 0x85c70487590de6 0x222c43582c50b0a) (w 0x29e34d801f10fa 0x16147048a2f0d1d 0x15f429288c48153 0x34cc45e85a70aea))) (q (q (w 0x131c054801f117e 0x2bc13140b3858e 0x1146b3818d1372 0x26ac48780c51a66) (w 0x38243a98a1d003e 0x11e46fd40458586 0x2cc02288cc818f 0x25cc035802f014e)) (q (w 0xbe002865512da 0x2962022c48316a5 0x34c33986f909ce 0x2bc22c80318062) (w 0x164c295800a80d7 0xbe043802e8167 0x21e48b8915183d 0x22c03380af0061))))))) (q (q (q (q (q (q (w 0x120c54f81848063 0x19ca033c97319ca 0x1b7c22380c989ce 0x34b2067c0af0f0a) (w 0x229434981dd0192 0x1d4c3cc8c230926 0x1844454838f019e 0x19c451826708d6)) (q (w 0x22ac3528ce5113a 0x224c00f88a1018a 0x19e32a88ad12e6 0x28b432084c70169) (w 0x1a442c285630eaa 0x22b400f88a100ce 0x21a444782c30caa 0x2282033c005005e))) (q (q (w 0x1412022c01f008a 0x178c09483f90212 0x16bc22385a50f1a 0xd1c408820709de) (w 0x2bec0568199032e 0x229405988a70a96 0x20c01a8b530926 0x1e6406980d70112)) (q (w 0xe3c06786f90ea6 0x99c23586111152 0x2284455803b113a 0x51432a8973003e) (w 0x2bc456869d0c5a 0x19ba01dc8931146 0x133419684f90066 0x904663864f0086)))) (q (q (q (w 0x18b432a897305ae 0xc444840338d3a 0xec10b80870066 0x22bc34e80451146) (w 0x25cc0a282c300ce 0x22b44498869111e 0x195400f802f1142 0x25b461e802f800a)) (q (w 0xce26380a88063 0xc43528ac5134e 0xb0c4b686551356 0x1400f887d117e) (w 0xec34e81bc8077 0x7c4b6802f04b2 0x10e05388808077 0x6a019c2c30065))) (q (q (w 0x1bcc01989cf0b02 0x85c6c08e090eb2 0x334472401b8586 0x19e2be85a6808b) (w 0x231446188bd058e 0x11470a4083919a 0x34aa022c67b0036 0x17f470a40878c2a)) (q (w 0x1a7432a801b17d2 0xfcc02180830d4a 0x2f94353869d023a 0x1401d80311a66) (w 0x6e4b6802f0c2a 0x56352869d0029 0xdfa02ac05517d1 0x23c3ba89e70ec6))))) (q (q (q (q (w 0x23bc2bd89f7071e 0x27e44dc89d7130e 0xcc05580bd126a 0x1bf43b687a100aa) (w 0x85c1a887570eb6 0x15607e867b003e 0x15203dc07b1199 0x10c03d80450a3a)) (q (w 0x21c00d8097002a 0x185432a8be51a66 0x1a9434e803b005e 0x25b401886a70e56) (w 0xcc4554015800a 0x21a444788af114a 0x1a7435386a5002a 0x16002896d0062))) (q (q (w 0xfba009c2f90025 0xb64707401585f2 0x18dc121832b08ee 0x303c50f8bde8037) (w 0xc615d8004805f 0x120c062836d026d 0xce32a89730836 0xbe40a986931869)) (q (w 0xee46888e511c6 0x242c47d8067120d 0x81c1e3404390de 0x1240328c1f0696) (w 0x169a022c01f120a 0x242c47d8043140a 0x131c5f0404390de 0x303c43f89b512f6)))) (q (q (q (w 0x1d4c3ad8a1d0f42 0x11402182f90696 0x1cac07e806f000e 0xec6a482cb1a66) (w 0x245c65c803307ea 0x25cc002801f0062 0x1e4b680990caa 0x27141598d6700fd)) (q (w 0xfd400989171116 0x23bc6a48cab0596 0x25cc00f883b121e 0x26400280070caa) (w 0x30d44d7400792da 0x2f82009c90500ca 0x21fc4da897b0212 0x1d243d08c0f0542))) (q (q (w 0xd2c3a9875b143a 0x1bc009804305f2 0xba009c0fd0e56 0x222c4dc82f90d36) (w 0x4c48789dd138a 0xb2c71b83f51a66 0x19544b9801f1a92 0xfd401d40138102)) (q (w 0x359c00988ef0572 0x140038031122e 0x35e2003c09912da 0x2f840e587a50dba) (w 0x1f4c15384c703d2 0x23ac097886d0e56 0x6c47788e511b6 0x32ac121832b08ee)))))) (q (q (q (q (q (w 0x4e07e80c50c6e 0x21dc4a680670f45 0x4744b4800912ba 0x2c4c46c8d330596) (w 0x35246b38013122e 0x7c00383f51a66 0x26432a8973000a 0x2572002c10312da)) (q (w 0x1444d40078926 0x4e4b682fb000b 0xbac5a9807d04ad 0x5200dc69d0c5a) (w 0x154c29b4015815e 0x8fc6fa402f871e 0xce2fa883a8063 0x2c0201dc2f91765))) (q (q (w 0x9407740438046 0x1262418cfc808b 0x26b202ac6330c9d 0x2832032c001003e) (w 0x250c3124067811a 0x183c027872c80df 0xb0c1a8404f847e 0xb44736407b829a)) (q (w 0x1fe296836480fb 0x14e35e8c3d00a5 0xa02041c4ed088d 0x287413140878aae) (w 0x22605780670df2 0xd601a815101ad 0xde01b821d0375 0x22ea036c3d700d9)))) (q (q (q (w 0x17ec402409785d6 0x17ec2fb88e6814f 0x2ae302882c8153 0x203c40282c11075) (w 0x2ce3048ce4815b 0x1dfa05ac62d1701 0xd741b18e4b040a 0x3264228664817b)) (q (w 0x178c1b083350829 0x1992066c3e10efe 0xb4406685a50892 0x267c276838f017a) (w 0x183422c88df1342 0x2b5c1198c33135a 0x269412c8d49175a 0x28840de89a712f2))) (q (q (w 0x2f63598ad9151e 0x25e454784f31349 0x13b433f862b08b2 0x3364cf89ab135a) (w 0x16fc725894706c1 0x8cc46f8c130c12 0x268407a85a5019a 0x1052066cad91866)) (q (w 0x3341f085e3144a 0x269c56c82331866 0x18aa066c3371b42 0x29f409840cf8936) (w 0x260a068cda50936 0x1fc438a80d103b6 0x10fc27684a3073a 0xcdc24d83b51b4a))))) (q (q (q (q (w 0x3446b38dda81a3 0x1aec4a18ddf15e2 0x3346d280cf1bba 0x128a05ec337017a) (w 0x359c6ed84ed012a 0x260c6a189df13a6 0x126c61c833715e2 0x33624d862b13ba)) (q (w 0x8627680210e85 0x33624d8ad30199 0x95a068c45f1381 0x2ccc4e540d585be) (w 0x1fac51685fd0c82 0x221c33f84a3098e 0xab417182e113ba 0x28ec0688d4313be))) (q (q (w 0x277206cc9b5019a 0x1cfc3f684a315a6 0x3446a189df0936 0x34d448540d1936a) (w 0x3344e980d104f2 0x31d406c88eb1156 0x182c69940d1819a 0x3364d380cd01a2)) (q (w 0x2c8a068c6bb019d 0x17f44d540d98a3a 0x1aec1b180eb85c6 0x6dc61380c281df) (w 0x2c42da87270e26 0x3240b987b30f62 0x13b41c780dd1b5e 0x123c4d0899f0042)))) (q (q (q (w 0x254c4c584590942 0x64c0c1855f103e 0xc6c09a891f008e 0x25e4406835f1202) (w 0x35244d686bb15b2 0x8bc45f82071142 0x26340ac811f00ba 0x238407582370452)) (q (w 0x39440a402181b2 0x25425180ef1356 0x123c2f5899f09da 0x117c31586251342) (w 0x35244d68ad912f2 0x8435d8a8f134a 0x3644708a8f134a 0x128c4d540218d76))) (q (q (w 0x13b429280950b26 0x25cc30689a1133e 0x2a3c5d689a508be 0x2b644bc80211346) (w 0x2f406686bb01a2 0xd740af831a8043 0x12f4065404786c6 0x2c60888012812b)) (q (w 0xd8c1af831f0661 0x1adc2688ba2817b 0x3263068bac8187 0x32e23c8039061d) (w 0x4ac03883b903e1 0x1c438881c880e3 0x1c6119835d06c6 0x42066c21b1c0d))))))))) (q (q (q (q (q (q (q (q (w 0xc6a008c6b30d3a 0x3661b1835f045a 0x37672580e11605 0x38634d8e4317c1) (w 0x1712072c2e51429 0x353448540eb840a 0x3be43088ab136a 0x3e630785fb106d)) (q (w 0x31e43b98e3307ad 0x17c16e8a4d054a 0x3f6053883681f7 0x20dc2fd81e51009) (w 0x247430788370066 0x202402e805700be 0x41664e80a68207 0x9d418b89310002))) (q (q (w 0x9c242883f0486 0x17dc4164109804a 0x247408181088217 0x202402f805d00ae) (w 0x202460384608207 0x42430088048213 0x180c416410d9076 0x46e3038804822b)) (q (w 0x47608682fb106d 0x25d208fc4d907ad 0x9c0128105023a 0x17ec00041059012) (w 0xccc13a823f100a 0x9449881050caa 0x202402f805d004e 0x4345ed81030536)))) (q (q (q (w 0x3e407ec10901fa 0x1ad457940f99012 0x281c07e41058bce 0x20dc07c88050066) (w 0x3e640480fd0c1e 0x185407c83331c31 0x2024081829b01fa 0x20ca07cc05f00ba)) (q (w 0x20b40fa80fd941e 0x299c2fa883b0bee 0x40c5e8882e8207 0x3e4182865f0b4a) (w 0x20ca081c7cf14ce 0x2bd464d88671ba2 0xa62084c0f9004e 0x18cc07d88330b26))) (q (q (w 0x14d448e88670b56 0x64c2aa82f7061a 0x3e408487ff1766 0x17dc41685fb100a) (w 0x17e44c685f51076 0x287402b805f00ba 0xa42084ca670f52 0x3ec09182a50962)) (q (w 0x24744338633150a 0x17402b82f7061a 0x2f4207dc0f900be 0x20bc07d865f0b4a) (w 0x40c40782e30212 0x17dc41685fb100a 0x17e44c685f51076 0x299c02b805f00ba))))) (q (q (q (q (w 0xb8c51d40fb8f9e 0x96414389e90fee 0x17ec402861d01f2 0x17e44c685f51076) (w 0x40e02b805f00ba 0xf9c2c684cd07ad 0xb8c3518b890c9e 0x2062084cbc312ea)) (q (w 0x1a7c41987b7159a 0xf5c0a6858d0c9a 0x1344266887712ba 0x20b425a84db09b2) (w 0x26342fa883b0bee 0x15c02f805d0bf2 0x40443b410d8206 0x2474433807b0552))) (q (q (w 0x36cc10b83d712ba 0x20040f0859d0d42 0x1efc328864f1066 0x3e408684c5124a) (w 0x2f0c4ba87d71426 0x40c07d81091262 0x17c02e85f9131a 0x20b42fa883b00ae)) (q (w 0x1ee2fd88050bee 0x245c4008db301f9 0x24c403d82d705d6 0x1f5c50980fb0212) (w 0x20b42fd880501f2 0x26342fa883b0bee 0x15c02f805d0bf2 0x121c40c407b8206)))) (q (q (q (w 0x20b423d846d08fa 0x26342fa883b0bee 0x15c02f805d0bf2 0x158407e40fb90a2) (w 0x20ec2fb882d1032 0x96c29240fd8bea 0xef41df84911672 0xa401180fd0706)) (q (w 0x17d441d85f7105a 0x17c02e85f9131a 0x26c02240fd80ae 0x3f430f845901f6) (w 0x20144c6810300f6 0x17402b85fb0bf2 0x1a8c5d1404580be 0x3ee2cc83d680f7))) (q (q (w 0x3f626784dd07ad 0x29a005c00b0215 0x20cc34b880f1746 0x11433d862d0016) (w 0x18c407d86528017 0x203c0538ba305c6 0x20fc34186871066 0x2e022867b0016)) (q (w 0x2c5b584cd023d 0x1f40ef85728017 0x25d42c485bb01ca 0x1a54342880f1066) (w 0x11433d805f0d32 0x2daa03ec00b0c5e 0x1f603e882909a2 0x1a5c41985890c95)))))) (q (q (q (q (q (w 0x2c31780450cf6 0x19ec32540a780fa 0x1f4005862f008a 0x3942c680aa81cb) (w 0x29c4078ba3100a 0x19ec005862f00fa 0x20ba005c033008a 0x9c6a940339aa6)) (q (w 0x11600588370052 0xa401385570065 0x2082013c00b106e 0x358420f4033822a) (w 0x183402e8029004a 0x20dc07c86ab104a 0x27fc45d407d8016 0x247431b8050814f))) (q (q (w 0xbdc17c86f30f3a 0x35c00b86ff0dfa 0x15c34d840102a6 0x25cc4ba805f00ba) (w 0x2bc00588370002 0x45200bc46b01f2 0x14600588370f56 0x8c57684970131)) (q (w 0x2c41b80570052 0x9646c980128157 0x2c000897501f2 0x1aac27a882e81af) (w 0x3e412c8029035a 0x5a072c00b106e 0x35c10d8039004e 0x3e412c89310406)))) (q (q (q (w 0x3943ff4017818a 0x146028811a81cb 0xe7207dca8f0f5d 0x14ec3d741018a5a) (w 0x4261cb87ae8207 0x1eba085c1a10f5d 0x9cc3d7410d97ca 0x46e25e87ae822b)) (q (w 0x41a08ec3450f5d 0x14b41ef41078a5a 0x25604a87ae823f 0x1eba027c52d009d) (w 0x14b4038405380a6 0x3ae29680ea80e3 0x20da022c0450f5d 0x1a9c61141218016))) (q (q (w 0x24c400089750242 0x4840eb81238016 0x139405f807c824b 0x4944a680530d56) (w 0x226c07c82590052 0x48c58788510d7a 0x14e09080250046 0x48203ec6ab09c9)) (q (w 0x1a9c51540bf9a82 0x264428897512e6 0x2fc49880d70002 0x4840058053035a) (w 0x1af424e805080a7 0x124c4c6801f1262 0x14c02b805f00ba 0x163407e40518242))))) (q (q (q (q (w 0x24173864d0c9e 0x179c04485ff10ee 0xcc07d86250326 0xa0c028895d0242) (w 0x263400f89311136 0x3e402b805f00ba 0x139470581208067 0x1744c68e6f0066)) (q (w 0x482019c05700be 0x180c4c6405395b2 0x22602b805f00ba 0x22e44b485390af1) (w 0x1444ae862512e6 0x351c2728b0b0242 0x48404487a3008a 0xcc4288053129a))) (q (q (w 0x15c02f805d131a 0x24c400080688067 0xce01981210016 0x14e09086b30af1) (w 0x15e2044c8b90089 0x44ba80998d3a 0x263401980531262 0x2c02f805d00ae)) (q (w 0x5c27240338242 0x219c49988511ab2 0xb1c05682b510ee 0x9640908029055a) (w 0x18fc028895d01f2 0x126c5b64053866e 0x5340a9887710a2 0x48401180250276)))) (q (q (q (w 0x139202ec05112ba 0x345c2738a3f09d2 0x204c00c80e10986 0x1444ae81210052) (w 0x14c1a8875b0f42 0x2a2c272401980ba 0x214400c849b08c6 0x64c043820d006e)) (q (w 0x13542ea8569008a 0x1d5c3ac87210de6 0x25cc029805d06a2 0x9413e80010436) (w 0x48400580f90052 0x100444d80270066 0x99200cc05112ba 0x48401480250906))) (q (q (w 0x1aa40448974804b 0x1444ae80191262 0xcc01284e50242 0x44ba40198cf6) (w 0x25a46de86a5004f 0x214201bc1210016 0x243598011002e 0x257409080370032)) (q (w 0xcc01284e500a2 0x9407284e48023 0x33c42840178066 0x440198121002e) (w 0x1a9405589308023 0x253402889750d52 0x25d405981210022 0x444a680330242))))))) (q (q (q (q (q (q (w 0x253424b862a802f 0x6601981210022 0x8c00c86bb15d9 0x253424b80570052) (w 0x14401981210022 0x2c00b80011262 0x17dc039400b8086 0x1f32008c00b06d6)) (q (w 0x2c040808b1c52 0x33540158244802f 0x2c1b78b6512da 0x335412680b48033) (w 0x46008896c8047 0x7c41087cd0046 0xdbc00c807b1262 0x15e200cc00b0c5a))) (q (q (w 0x208405180a1005a 0x2462011c9750d5a 0x373c46c80258926 0xdbc014c4d3013a) (w 0xfd4110402b8016 0x8c015809f0186 0x38d2011c5ef12ea 0x9844b6874308da)) (q (w 0x364c17c80af07ea 0x27c0a2823f180e 0x304272808110ee 0x17ac428801f1042) (w 0x20841b7802906da 0xa60058931003e 0x27c26980251b9d 0x2084014886711b2)))) (q (q (q (w 0xdbc0118931003e 0x2d92011c00b12ea 0x9600f8821013a 0x152007c00b001d) (w 0x24350848905ae 0x25b4012809f0bea 0x25d448b8bd9001e 0x7c410802309fa)) (q (w 0x8e2418136801f 0x138c0a28ab9001d 0x10e40408ae910ee 0xf2c1b583d11b9e) (w 0x2bc30088d90c7e 0x44b9802309ca 0x7c41085f512da 0x23e41b6836f018a))) (q (q (w 0x1aac701400f8016 0x6b40078497129a 0x139431f8975000a 0x25b400089730046) (w 0x31400f88210bea 0x2c47c836d06de 0x25cc1b780230676 0x17f43d18059129a)) (q (w 0x44ba8005035a 0x3142fa896d0c7e 0x2c1b6801f1042 0x3ec3338102801f) (w 0xfd42718049009e 0x6b4007803103ee 0xdac1e8836d000a 0x236431f80c50796))))) (q (q (q (q (w 0x25cc00f88210c02 0x17d4000897512da 0x44ba81110016 0x1606285f512da) (w 0x25b40008cd512e9 0x9fc14b8341180e 0x14004833706de 0x15c44b4400f8016)) (q (w 0x104c108821b1176 0x640118dc309ca 0x297c0188867180e 0x7c41080c506da) (w 0x2466a862d12e6 0x25d4009836f000a 0x2c007861d0002 0x1394395806a804b))) (q (q (w 0x8c68c83f516a6 0xf4c1b682591aea 0x3141b783cb07a2 0x25d434e862d12e6) (w 0x5c007861d0002 0x2084004802511b2 0x8e0058005003e 0x1bcc29484d51621)) (q (w 0x301437f817f0f46 0xe458380cb0b4a 0x125c241894d0cba 0x54c04f843908b2) (w 0x12242688dc309b6 0x23e425b8e310032 0x9446c80170046 0x25cc31680130d3a)))) (q (q (q (w 0xf4430e800112ea 0x24062836f06d6 0x3c00f8821000a 0x2d42002c0110016) (w 0x1f22007c2e709b6 0x2c18d40118016 0x660058a34802f 0x2d5200fc00b07a1)) (q (w 0x2c18e40238016 0xa600583ca804b 0xdaa015c00b07a5 0x2c5c9402d8016) (w 0xce00583788063 0xc9201bc00b024d 0x2c0be40398016 0x11600580628087))) (q (q (w 0xc8a024c00b1b9d 0x2c19840518016 0x156005815680a7 0x392a02bc00b0229) (w 0x2c3e6405d8016 0x18e0058af680bf 0x1c2023c00b008d 0x2c06c406b8016)) (q (w 0x1ce00580dc80e3 0x42005c00b0179 0x2e4135407b8172 0x2261ab8053010f) (w 0x92045c02506c1 0x15e02b8095007a 0x174581819f01bd 0x2765128024812b)))))) (q (q (q (q (q (w 0x3c204fc6b5187d 0x56400c40a1807a 0x28e0d680b08033 0x28f2055c15f01e5) (w 0x42470140ad85c2 0x214400289308163 0x106c24180488167 0x2fe0138930817b)) (q (w 0x245a060c0011845 0x12744ae405580aa 0x35e35b895c8187 0x257206cc6bd12b9) (w 0x12544ae40dd8942 0x39624f895c81bf 0x2572079c16112b9 0x13f427040f98a1e))) (q (q (w 0x40e27e841481fb 0x137a084c4fd094d 0x13f4271411189fa 0x48627e8164822b) (w 0x1b02091c4fd0949 0x1aec56c412589fa 0x28e06280a2824f 0x33201ac4790069)) (q (w 0xa3c06540cd8526 0x4a606e862a8197 0x4ae1188319144d 0xd7c1b1831f0061) (w 0x18bc3188d288063 0x4be0008930825b 0x2a4a098c7710629 0x2ffc03a413585d6)))) (q (q (q (w 0x1d615a82f904fa 0x112085c10b169d 0x11630d802518ba 0x3ea09bc0411311) (w 0x3cc1b041398d76 0x26c42840f38d7e 0x4fe112805c827b 0x70404a803d0115)) (q (w 0x236429383ae8283 0x3a9a0a1c23f005a 0x18745bd812501be 0x52655380a8828b) (w 0x5260a4809b0151 0x48c07980d70289 0x2f3c1ac861d0292 0x3ce031814306aa))) (q (q (w 0xd6407980e30395 0x3ce1ac8b950bf2 0x1874092892f16c1 0x50c5ca8231065e) (w 0xd6a0a4cb8d0932 0x3cc039814b813a 0x2a629380a8829b 0x3a40918ab50862)) (q (w 0x2e40228023037e 0x14c118808906ae 0x1cc0a18149029a 0x512011c0f30c3a) (w 0x50c02980b90bf2 0x52c01180d70d7e 0x25b2011c07301e6 0x50c011826f0c1e))))) (q (q (q (q (w 0x1ce02981ca8047 0x8e01180b901c6 0x8c01283571449 0x35c2fd883c8047) (w 0x2240e140d78d6a 0x2ac03d80ec8113 0x114272407b80ba 0x50c4ac80f1007a)) (q (w 0x8c044819f00ba 0x24bc04d885a8157 0x2240cf802300f6 0x38c06b8e7e81c7) (w 0x104055843f00ae 0x67c02e802301e2 0xbf401740ab8112 0x2e406d8072805f))) (q (q (w 0x67c03d80ab00e7 0xba055c0230112 0x25d2017c469071e 0x50c01780a516f6) (w 0x2ac02b8089031a 0x2dec09b80f0805f 0x1740a1802f00e6 0x8c044819f00f6)) (q (w 0x1404272402f8156 0x2ec050804480e7 0xbc03989ba808b 0x17402281010156) (w 0x50c0118089033e 0x29f4092402f80ae 0x25b2011c0230b8e 0x8e01780231b6e)))) (q (q (q (w 0xbc01186b312d9 0x8c06c896c8047 0x1aa44b64023805e 0x2ea2011c02f0046) (w 0x8c0a1832f0642 0x22e4062812a805f 0xbe02b802f13c6 0x2a2022c13f0129)) (q (w 0x15e5b584310136 0x6fc6b780e912da 0x14c1a980b904d6 0x1ce01180450016) (w 0xbc246805701e1 0xd840128269007a 0x11401180730282 0xbe5af8974804b))) (q (q (w 0x960118c3d0049 0x4202bc09d06c1 0x4605c82691752 0x5040298353010d) (w 0x2e01180450016 0x1140118ae500ad 0x67c011801080a7 0x9402940118016)) (q (w 0x10407280f0804b 0xf40df808a8083 0x2e00580450046 0x10406e80df1251) (w 0x4400580f1004a 0x43c5b54025808a 0x396c020c02509ca 0x44022800b01e2)))))))) (q (q (q (q (q (w 0x2c61e89b68017 0x2e01180250082 0x7c014811500d9 0x1acc31340118056) (w 0x17942b780ea8047 0x1c31140258bc6 0x1160c982628083 0x273c44186b5001d)) (q (w 0x3e49f89cb1346 0xe6354803900a1 0x27a022c7450089 0x4a4428405189b2) (w 0x15e16f83fe80a7 0x14e02b80fd00a5 0xdb463281fd04e1 0x25d4004867d0056))) (q (q (w 0x23e444d828312d2 0x1c448b80371912 0xd8c1158223034e 0xc616f803100a6) (w 0xde014801f0221 0x95c008c42f0021 0x15e003862a80a7 0xb7c018823500a6)) (q (w 0x354217862a8063 0xb7c08b825680a7 0x3f407c840680db 0xb7c018805300da) (w 0x95c14a80108063 0xc406c80370842 0x28ec059401185be 0xa400f81148063)))) (q (q (q (w 0x5405b89b8803f 0x382014c15304fe 0xa448740378436 0x18dc019405390ca) (w 0x4e00988428067 0x7e00f84210595 0x1b615a81191b1d 0x11e41498153006d)) (q (w 0x37cc02d8d82806f 0x178c1f080718206 0x1cb203dc5a500e7 0x2c307801d0236) (w 0x181c4d5401d887e 0x279445c89871a66 0x3643548943010f 0x743078337187a))) (q (q (w 0x112a044c2e111b2 0x22e44c38d331692 0xe406c894313ca 0xcdc00e80890086) (w 0xd542e0401d8c1e 0x23466c80a5049e 0x261c0258d331356 0x27940a384ed1172)) (q (w 0x31b406c894308b2 0x236411f8c3d14fa 0x2c432860f066e 0x2e00e810d1116) (w 0x189406c86a9010d 0x1bc005810d0c1e 0x222a005c60f066e 0x1d140338b8f00aa))))) (q (q (q (q (w 0x13b4221878d0dba 0x125c05789ab00d2 0x18ac432804b08b2 0x2e005890f15b2) (w 0x10fc06281090c55 0xdea00ec4210016 0x1eac5854039946e 0x1bc401c89cf0087)) (q (w 0x261c27681f30f12 0x22ea01cc2330016 0x1874060401f803e 0x16c03081208097) (w 0x16e02e836080ab 0x22ea030c2df1175 0x78c2d1406785a6 0x21e2c888ba80df))) (q (q (w 0x22ea044cb2b1175 0x35cc45d408b8266 0x2563c588ba811b 0x22ea04ecaab1175) (w 0x41445d401b8036 0x28609a88ba813f 0x4ba008c0111175 0x2964ba80d90c3a)) (q (w 0x24c4013c61d004d 0x2ae31088488153 0x44b9804100c9 0x2aa405340418c3a) (w 0x2940208931014a 0x1960618b3c8083 0x261a020c04d0081 0x261a026c9b90d56)))) (q (q (q (w 0x106c0588081018e 0x26e46e086fd0f42 0x33400a87570eb6 0x243c43289dd02a6) (w 0x19ec34e86a5003e 0x25cc21080410096 0x12e0d6861d0002 0x21944dc81530029)) (q (w 0x19ec34e8015921e 0x253401b88508103 0x25c5e1864f096a 0x2044b4869b002a) (w 0x120c24b826700f2 0x187400080410096 0x25c00f8a7a802b 0x10404d8a3b0936))) (q (w 0x219414180148097 0x28c025890f115e 0x1874025801b10ca 0x19c19b8030802b) (w 0x7c21b401b922e 0x25456880b48097 0xab400484210d3a 0x5600d80150566)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523808833),(1,871548477969045276132028710937),(2,532505),(3,136903762026592),(4,2064508),(5,5192920855577676191604987990384727),(6,16913301684),(7,68913347015022282411606044),(8,9298280530965817630764),(9,77075219791054494717378600),(10,5172631007452755402024991792308268),(11,106115691405456),(12,1085473624947957913),(14,42540407648889904624342439993514041369),(15,9298154425777398751276),(16,9187347827555595616318),(17,1139547611432943809),(18,77380624486807583858229351),(19,17047691329),(20,41875306786491508596658125427280633881),(21,235),(22,197),(23,9371846771499246297175),(24,117110874800309),(25,140204242854066),(26,84628386370167902683971601),(27,279803768724151304958199013401),(28,2854838431414885975503666583273449434980737109),(29,93695551342179360338010153),(31,138550679740470),(32,136901345148972),(33,1153058409174073429),(34,15975344269384107761686),(35,9445602263834016743577),(36,120960776315090),(37,623987069653349679362344755244),(38,623986464710437173676160131097),(39,75263528301732462700200039),(40,9335178533709322756289),(41,343042513195072152573120782275678157897787),(42,788218455946100833),(43,140754200207456),(44,75264081839173659937538200),(45,9445602264932790157465),(46,106114550341785),(47,14765695124),(48,106115557138476),(49,229),(50,1121528811856863328),(52,17181909118),(53,5192893611225405356332356065370215),(54,38051747837286813942650141808645300253),(55,8855504637150434525229),(56,63173901247266440249925729),(57,5192893617572228966274817969676385),(58,37783101291024319775170601),(59,1031443625975128242),(61,5192893606086769570123737318875233),(62,7895670374445172989977),(63,9445877012551163289703),(65,103367843486943064869093398),(67,139104127639596),(68,139100369076268),(69,1139543211641413676),(70,959366238378893356),(71,693273021061321341265286209541),(72,837755300987019325),(73,1867897),(75,139100905971756),(76,141304358969429),(78,9335178538109248176172),(79,9335165022909098328108),(80,9445881522748329992236),(81,9408960966815872720921),(83,106115020242988),(84,17047691456),(85,864791194214277174),(86,959372835650158749),(90,1148557009912299708),(94,136903963369685),(95,17047224440),(100,136905372655809),(101,1967574488935790530401647559155737),(103,140754200207513),(104,1121528812662169753),(110,136903761535072),(117,1144045712696664167),(119,594275903767849291597606682727),(122,17181909207),(123,77380587633874376429707477),(125,17181909094),(127,9372067521007771959420),(128,14362927207),(129,941364485729419361),(131,633902076238798212869196726375),(132,8006850814871858249825),(133,1085463728806232166),(137,125356540403766),(142,139104932995174),(143,529893348694783285178199670809),(147,1121528811856863385),(148,140754199715936),(150,139105067114709),(152,14462819345579271913478),(156,136905372475494),(158,117110136283160),(183,1153060059783069782),(227,1121528809709043769),(232,12655042965143426965591),(249,12618036868861838139465),(330,103366241001556),(375,564555667839405557962009550873),(490,16980516964),(496,1153054011731583152),(499,1153060609606656188),(526,16175112236),(555,1544791853705510950),(598,136903627808951),(607,1867956),(626,1753174),(633,316951037510577733511146037321),(694,1867901),(727,272378244514546306219145355289),(729,1474685),(737,1474661),(777,973052003153381909922811265028),(876,2892119),(878,3547417),(885,2064612),(930,3547447),(933,17181909046),(977,1867876),(981,1153058409174073525),(1029,136905372475575),(1034,1139516820744978580),(1040,1736788),(1064,1245208),(1069,2064596),(1083,1277980),(1101,1376296),(1132,1474612),(1148,1490998),(1151,1736829),(1163,1523770),(1165,756688304644497463),(1176,1572928),(1190,1638472),(1204,1966192),(1206,2031736),(1209,16712130686),(1210,2080894),(1284,9445872513899807908021),(1287,16980517093),(1294,3383607),(1300,117110136520857),(1301,1153058410315030681),(1309,117110606307481),(1324,1860038329056813078),(1369,140754200223957),(1375,140754200232119),(1384,1139532212229275676),(1424,139104126632036),(1438,136905372664001),(1454,9445872513898264404125),(1480,131403384955016),(1489,9445872513898734166197),(1494,136905708413121),(1525,139104933036273),(1528,139105067278529),(1539,12148170806),(1545,138005421367489),(1566,17181909175),(1590,17114800321),(1636,1148557009912176828),(1699,140754200223897),(1700,17114800369),(1709,316951037030921854098539528224),(1729,100067236438119),(1735,792320314347832160783813763101),(1783,1736805),(1790,141304224751742),(1792,9224480051020600803506),(1874,117656267792479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x6e002813d00bd 0x6a002c00510a1 0x10400a863f003e 0x8fc5148004802b) (w 0xa40894015802a 0x1d4430401b80a6 0x245c04881130036 0x222c15980528037)) (q (w 0x210200dc9170036 0x2aa014c879023e 0x219202fc3371236 0x241a026c90f009a) (w 0x1d4c50e803b007e 0x14c6c781128077 0x1a4c026403f8052 0x17c009803b007e))) (q (q (w 0x13340438e008077 0x1a7405080b51992 0x1201fc0970c5a 0x187400089731456) (w 0x187401d891680a7 0x4c048804c8077 0xee30e805f0076 0x2144077803711f5)) (q (w 0xec263841d00da 0x13401486930122 0x17c00989170082 0x40400d80590c3a) (w 0x25cc01f80150082 0x14c352867b0002 0x2f430e805f0026 0xcc020803f003e)))) (q (q (q (w 0x4e30e800112e6 0x12b4009804f0029 0x28c42840138026 0x28a430e808d0026) (w 0x126c04b804a8027 0x14020809b1476 0x44ba80130be2 0x4e49880058c3a)) (q (w 0x131c1868ea51ab5 0x301c22c84830cfe 0x51c02489750012 0x28ec43b85f110a2) (w 0x18400880a7052a 0x108402089170026 0x90405389308023 0x942002c0050022))) (q (q (w 0x22c01185ef085e 0x4604b809f013a 0x1acc5d185ef0111 0x2bc52c4015800a) (w 0x3ea00dcabf11f2 0x1e6400d8497005e 0x51c27684670006 0x136c568885109ca)) (q (w 0x25a43448015096a 0x1043598ab30022 0x25c4ba8a3b0842 0x25c0184011800a) (w 0x4a002c011000a 0x25d2002c00518da 0x1acc42d40119a92 0x2640134013800a))))) (q (q (q (q (w 0x1441080131262 0x44b980058c4a 0x29a009c9310c3a 0x1600980050bd6) (w 0x722009c02506c1 0xbbc42e40159b06 0x7e4bf801b9362 0x35243a586bb0151)) (q (w 0xd7c00c80468047 0x18746a480be8033 0x9e6a48026804b 0x13b41c7845703e5) (w 0x229c4d885570326 0x20846f789d112fe 0x4746a381291a92 0xa601280d10046))) (q (q (w 0x5a006c2cd0019 0x3400c8047046e 0x82006c029004a 0x17f44f28603061a) (w 0x940118d490b8e 0x5e00689170052 0x273c18685ff0041 0x35242e3801713a2)) (q (w 0x245c01480250046 0x1aec05f400d801a 0x366a4861d001a 0x18740068127017d) (w 0x1cc07d400d9a92 0x49c0118259040a 0x1aec31580dd0466 0x2e440394017801a)))) (q (q (q (w 0x5c1b080e70216 0x8cc093802304b2 0x3435d862b01ba 0xf3c07583e0802f) (w 0x54009803d0206 0x37402d805d0466 0x18ac119801701f6 0x449886bb024e)) (q (w 0x8c12c800d12ea 0x23fa006cd490c3a 0x283c00486bb019e 0x366a480a9001a) (w 0x566a4897301fd 0x5e0a382c90195 0x24c409c807d11f1 0x6b40274019804e))) (q (q (w 0x4e446c800d0032 0x3d401389310c0a 0x6601389310d76 0x261c40a842f1745) (w 0x18ac2f585e7092e 0x24c435d8def0c4a 0x662e18019004e 0x2142010c00d10a1)) (q (w 0x226c00cc00d0032 0x1ac30681088047 0x8c3158beb187a 0x47430388d905c6) (w 0x9c49886bb001a 0x740b740238842 0x24c435d8023115e 0x760108019004e)))))) (q (q (q (q (q (w 0x261c2a4807b0b5d 0x30f400584ed121e 0x5445789b90466 0x1aec55980210032) (w 0x24c400e88210272 0x154083400b804e 0x2d7402880710026 0x8cc6098c3d092e)) (q (w 0x1aec0068d490c56 0x8e01389310272 0x7400588211136 0x4b407b400b8032) (w 0x9c49886bb114e 0x183c291801e8033 0x5e0bf8016803b 0x10b4590801d1759))) (q (q (w 0x1aec5598139001a 0x642e380271262 0x7624b800b0046 0x2364007801712fd) (w 0x194c171806310a2 0x740458b211262 0x1aec210800d092e 0x642e380271262)) (q (w 0x1aec315800b0046 0x184a007c0271262 0x98c098808f010a 0x98409d803501a6) (w 0x236400986dd0e8a 0x1eac11980710f1a 0xe3c4578083038e 0x1fc0578987009a)))) (q (q (q (w 0x119c315890f092e 0x20e44b789b91016 0x2acc0078865139e 0x5435d800d1a92) (w 0x9c498800b0272 0x1e341418044801f 0x13b401c8443115e 0x32448789b9015e)) (q (w 0x3443284731016 0x208400a81390d76 0xf540138931001e 0x194498400b8016) (w 0x10c410400f804e 0x1aec3d1862b000e 0x2c00780271262 0x2c00388210c06))) (q (q (w 0x9c49886bb0c56 0x9c4058930800f 0x2cf424b88fe8017 0x1c0138931129a) (w 0x4e2ff8006801f 0x1aec00980571041 0x2362009c0271262 0x17ac003860100ee)) (q (w 0x1aec31581090c4a 0xe7c00680271262 0x3400d8013001e 0x9c49880c9001e) (w 0x9c0648930802b 0x20c2d281d0802f 0xe3c057823300e6 0xe7c43f886f10d2))))) (q (q (q (w 0x16cc003401988f2 0xc36c80828037 0x224c451838f015e 0x13b4279400388f2) (w 0x8cc03989b10b4a 0x51c26380030f56 0x17ac00d80ad0032 0x18ac00b81090c4a)) (q (w 0x24c435d800d002a 0x3c23c839f004e 0x4400380130cfe 0x9c49881390016) (w 0x25b401080070bfa 0x16002896c8007 0x25b2003c02b00dd 0x1a44b6400b9bfa))) (q (q (w 0x1e8c2fb86eb0016 0x1e8c00285c28017 0x28240018006800b 0x1acc5f882e307ce) (w 0x2400580011262 0x24c2b684bf12da 0xb42938093000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h66 h73 h81 h82 h92 h113 h116 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3902,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1172 71),Z2028,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,Z1401,Z2251,Z3268⟩,⟨⟨Z635,Z4041,Z635,Z635⟩,Z1558,Z2444,Z3437⟩,⟨⟨Z876,Z4109,Z876,Z876⟩,Z1749,Z2766,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1205,Z2117,Z3084⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3990,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1470 u25 25) u61 61),Z2268,Z3293⟩,⟨⟨(R u7 Z707 7),Z4057,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1586,(R Z2564 u49 49),Z3510⟩,⟨⟨Z950,Z4133,Z950,Z950⟩,Z1825,Z2799,Z3762⟩⟩,⟨⟨⟨Z187,Z3939,Z187,Z187⟩,(R u121 Z1268 121),(R (R Z2191 u41 41) u59 59),(R Z3182 u61 61)⟩,⟨⟨(R Z541 u73 73),Z4009,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1513,Z2342,Z3311⟩,⟨⟨Z768,Z4074,Z768,Z768⟩,Z1617,(R (R Z2644 u113 113) u116 116),Z3577⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z4149,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R Z1869 u116 116),Z2855,Z3825⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3956,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1364 u25 25) u59 59),Z2227,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z579,Z4025,Z579,Z579⟩,Z1538,Z2378,Z3351⟩,⟨⟨Z803,Z4092,Z803,Z803⟩,(R Z1657 u92 92),Z2664,Z3632⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4165,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 Z1934 101),(R Z2907 u116 116),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3906,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1184,Z2034,(R u121 Z3026 121)⟩,⟨⟨Z451,Z3977,Z451,Z451⟩,Z1405,Z2255,Z3272⟩,⟨⟨Z659,Z4045,Z659,Z659⟩,Z1563,Z2460,Z3446⟩,⟨⟨Z880,Z4113,Z880,Z880⟩,(R Z1761 u66 66),Z2781,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1217,Z2145,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z497,Z3994,Z497,Z497⟩,Z1498,(R u37 Z2278 37),Z3297⟩,⟨⟨Z728,Z4062,Z728,Z728⟩,Z1591,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3519⟩,⟨⟨(R Z966 u81 81),Z4137,(R Z966 u81 81),(R Z966 u81 81)⟩,Z1839,Z2808,Z3784⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,Z1305,Z2198,Z3200⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,Z1517,Z2348,Z3319⟩,⟨⟨Z772,Z4078,Z772,Z772⟩,Z1628,Z2650,Z3589⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z4153,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u37 (R Z1888 u5 5) 37),Z2869,Z3830⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3960,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1384,Z2231,Z3245⟩,⟨⟨(R Z593 u92 92),Z4029,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1543,Z2383,Z3385⟩,⟨⟨Z809,Z4096,Z809,Z809⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3652⟩,⟨Z1104,(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3912,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1193,Z2055,(R u121 Z3036 121)⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,Z1410,Z2260,Z3279⟩,⟨⟨Z675,Z4049,Z675,Z675⟩,Z1569,Z2479,Z3458⟩,⟨⟨Z922,Z4118,Z922,Z922⟩,Z1787,Z2788,Z3752⟩⟩,⟨⟨⟨Z157,Z3931,Z157,Z157⟩,Z1225,Z2158,(R u121 Z3137 121)⟩,⟨⟨Z509,Z3998,Z509,Z509⟩,Z1502,(R u101 Z2311 101),Z3302⟩,⟨⟨(R u71 Z745 71),Z4066,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1598,Z2613,Z3534⟩,⟨⟨Z977,Z4141,Z977,Z977⟩,Z1846,Z2817,Z3791⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3947,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1337 u92 92) u122 122),Z2219,(R Z3209 u122 122)⟩,⟨⟨Z568,Z4017,Z568,Z568⟩,Z1530,Z2367,Z3325⟩,⟨⟨Z776,Z4084,Z776,Z776⟩,Z1632,Z2654,Z3613⟩,⟨⟨Z1028,Z4157,Z1028,Z1028⟩,(R u101 Z1898 101),Z2883,Z3860⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1391 u92 92),Z2235,Z3259⟩,⟨⟨(R Z597 u92 92),Z4033,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1547,Z2392,Z3395⟩,⟨⟨(R u1 Z823 1),Z4100,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1712,(R u101 Z2736 101),Z3658⟩,⟨(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121),Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z1199,Z2061,(R u121 Z3040 121)⟩,⟨⟨Z479,Z3985,Z479,Z479⟩,Z1416,Z2264,Z3283⟩,⟨⟨Z694,Z4053,Z694,Z694⟩,Z1581,Z2486,Z3503⟩,⟨⟨Z935,Z4126,Z935,Z935⟩,Z1813,Z2793,Z3758⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,Z1229,(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨⟨Z525,Z4002,Z525,Z525⟩,Z1507,Z2332,Z3307⟩,⟨⟨(R u71 Z751 71),Z4070,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1610,(R Z2619 u59 59),Z3564⟩,⟨⟨Z994,Z4145,Z994,Z994⟩,Z1862,Z2833,Z3820⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3952,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1341,Z2223,Z3221⟩,⟨⟨Z572,Z4021,Z572,Z572⟩,Z1534,Z2372,Z3333⟩,⟨⟨Z790,Z4088,Z790,Z790⟩,Z1647,Z2659,Z3617⟩,⟨⟨Z1041,Z4161,Z1041,Z1041⟩,(R u37 Z1906 37),Z2888,Z3866⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1396,Z2241,Z3263⟩,⟨⟨Z605,Z4037,Z605,Z605⟩,Z1554,Z2430,Z3432⟩,⟨⟨Z868,Z4105,Z868,Z868⟩,Z1727,Z2755,Z3670⟩,⟨(R u71 Z1158 71),Z2011,(R u58 (R u57 Z2949 57) 58),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3903,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1174 71),Z2029,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z441,Z3974,Z441,Z441⟩,Z1402,Z2252,Z3269⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4042,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1559,Z2456,Z3439⟩,⟨⟨Z877,Z4110,Z877,Z877⟩,Z1752,Z2767,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1210,Z2135,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3991,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R Z1473 u25 25) u61 61),Z2269,Z3294⟩,⟨⟨(R u7 Z710 7),Z4058,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1588,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3512⟩,⟨⟨Z952,Z4134,Z952,Z952⟩,Z1830,Z2802,Z3763⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3940,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u121 Z1274 121),(R (R Z2193 u41 41) u59 59),Z3188⟩,⟨⟨(R Z545 u73 73),Z4010,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1514,Z2343,Z3314⟩,⟨⟨Z769,Z4075,Z769,Z769⟩,Z1623,(R Z2645 u116 116),Z3578⟩,⟨⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z4150,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R Z1870 u116 116),Z2856,Z3826⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3957,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1365 u25 25) u59 59),Z2228,(R Z3236 u59 59)⟩,⟨⟨Z581,Z4026,Z581,Z581⟩,Z1539,Z2379,Z3353⟩,⟨⟨Z805,Z4093,Z805,Z805⟩,(R Z1658 u92 92),Z2665,Z3635⟩,⟨⟨Z1076,Z4166,Z1076,Z1076⟩,(R u101 Z1936 101),(R Z2910 u116 116),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1187,Z2035,(R u121 Z3027 121)⟩,⟨⟨Z452,Z3978,Z452,Z452⟩,Z1406,Z2257,Z3273⟩,⟨⟨Z664,Z4046,Z664,Z664⟩,Z1564,Z2461,Z3449⟩,⟨⟨Z882,Z4114,Z882,Z882⟩,(R Z1763 u66 66),Z2783,Z3722⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,Z1219,Z2152,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z499,Z3995,Z499,Z499⟩,Z1499,(R u37 Z2291 37),Z3299⟩,⟨⟨(R u71 Z739 71),Z4063,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1592,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3522⟩,⟨⟨(R Z969 u81 81),Z4138,(R Z969 u81 81),(R Z969 u81 81)⟩,Z1842,Z2811,Z3786⟩⟩,⟨⟨⟨Z261,Z3944,Z261,Z261⟩,(R Z1309 u25 25),Z2205,(R Z3205 u122 122)⟩,⟨⟨Z558,Z4014,Z558,Z558⟩,Z1519,Z2354,Z3321⟩,⟨⟨Z773,Z4079,Z773,Z773⟩,Z1629,Z2651,Z3591⟩,⟨⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z4154,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u101 Z1890 101),Z2875,Z3831⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3961,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1388 u92 92),Z2232,Z3246⟩,⟨⟨Z594,Z4030,Z594,Z594⟩,Z1544,Z2385,Z3386⟩,⟨⟨Z810,Z4097,Z810,Z810⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z3653⟩,⟨Z1117,(R u37 (R u7 Z1971 7) 37),(R u121 Z2938 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3913,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1195,Z2056,(R u121 Z3037 121)⟩,⟨⟨Z458,Z3982,Z458,Z458⟩,Z1411,Z2261,Z3280⟩,⟨⟨Z678,Z4050,Z678,Z678⟩,Z1571,Z2482,Z3467⟩,⟨⟨Z926,Z4120,Z926,Z926⟩,Z1788,Z2790,Z3753⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,Z1226,Z2161,(R u121 Z3138 121)⟩,⟨⟨Z512,Z3999,Z512,Z512⟩,Z1503,(R u101 Z2317 101),Z3303⟩,⟨⟨(R u71 Z746 71),Z4067,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1603,(R (R Z2615 u49 49) u59 59),Z3545⟩,⟨⟨Z991,Z4142,Z991,Z991⟩,Z1848,Z2821,Z3792⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3948,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),Z2220,(R Z3210 u122 122)⟩,⟨⟨Z569,Z4018,Z569,Z569⟩,Z1531,Z2368,Z3327⟩,⟨⟨Z777,Z4085,Z777,Z777⟩,Z1634,Z2655,Z3614⟩,⟨⟨Z1032,Z4158,Z1032,Z1032⟩,(R u101 Z1899 101),Z2884,Z3861⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1392 u92 92),Z2236,Z3260⟩,⟨⟨(R Z598 u92 92),Z4034,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1550,Z2404,Z3397⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4101,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1723,(R Z2748 u113 113),Z3663⟩,⟨(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨Z482,Z3986,Z482,Z482⟩,Z1447,Z2265,Z3284⟩,⟨⟨Z701,Z4054,Z701,Z701⟩,Z1582,Z2487,Z3506⟩,⟨⟨Z940,Z4128,Z940,Z940⟩,Z1814,Z2794,Z3759⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,Z1232,(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,Z1508,Z2333,Z3308⟩,⟨⟨Z758,Z4071,Z758,Z758⟩,Z1611,(R (R Z2641 u113 113) u116 116),Z3572⟩,⟨⟨Z995,Z4146,Z995,Z995⟩,(R Z1865 u116 116),Z2834,Z3822⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3953,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1346,Z2224,Z3231⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1535,Z2374,Z3335⟩,⟨⟨Z795,Z4089,Z795,Z795⟩,(R Z1653 u92 92),Z2660,Z3618⟩,⟨⟨(R Z1046 u5 5),Z4162,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1907 37),Z2900,Z3868⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1397,Z2242,Z3264⟩,⟨⟨Z609,Z4038,Z609,Z609⟩,Z1555,Z2432,Z3433⟩,⟨⟨Z869,Z4106,Z869,Z869⟩,Z1728,Z2757,Z3689⟩,⟨(R u71 Z1161 71),Z2022,(R u58 (R u57 Z2950 57) 58),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3904,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1175 71),Z2030,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z443,Z3975,Z443,Z443⟩,Z1403,Z2253,Z3270⟩,⟨⟨Z652,Z4043,Z652,Z652⟩,Z1560,Z2457,Z3443⟩,⟨⟨Z878,Z4111,Z878,Z878⟩,Z1755,Z2768,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1213,(R u58 Z2136 58),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z493,Z3992,Z493,Z493⟩,Z1495,Z2270,Z3295⟩,⟨⟨(R u7 Z716 7),Z4060,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1589,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3514⟩,⟨⟨Z961,Z4135,Z961,Z961⟩,Z1831,Z2806,Z3764⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3941,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2194 u41 41) u59 59),Z3198⟩,⟨⟨Z546,Z4011,Z546,Z546⟩,Z1515,Z2344,Z3315⟩,⟨⟨Z770,Z4076,Z770,Z770⟩,Z1624,(R Z2646 u113 113),Z3579⟩,⟨⟨(R (R Z1019 u82 82) u116 116),Z4151,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u37 Z1875 37),Z2858,Z3828⟩⟩,⟨⟨⟨Z334,Z3958,Z334,Z334⟩,(R Z1366 u59 59),Z2229,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z585,Z4027,Z585,Z585⟩,Z1541,Z2381,Z3382⟩,⟨⟨Z806,Z4094,Z806,Z806⟩,Z1659,Z2666,Z3645⟩,⟨⟨Z1098,Z4167,Z1098,Z1098⟩,(R u101 Z1937 101),(R Z2911 u116 116),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,Z2051,(R u121 Z3028 121)⟩,⟨⟨Z453,Z3979,Z453,Z453⟩,Z1407,Z2258,Z3274⟩,⟨⟨Z670,Z4047,Z670,Z670⟩,Z1566,Z2464,Z3452⟩,⟨⟨Z917,Z4115,Z917,Z917⟩,Z1765,Z2784,Z3724⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,Z1222,Z2154,(R u121 Z3132 121)⟩,⟨⟨Z500,Z3996,Z500,Z500⟩,Z1500,(R u101 Z2304 101),Z3300⟩,⟨⟨(R u71 Z740 71),Z4064,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2594,Z3524⟩,⟨⟨Z970,Z4139,Z970,Z970⟩,Z1843,Z2813,Z3787⟩⟩,⟨⟨⟨Z264,Z3945,Z264,Z264⟩,Z1320,Z2217,(R Z3206 u122 122)⟩,⟨⟨Z564,Z4015,Z564,Z564⟩,Z1527,Z2361,Z3322⟩,⟨⟨Z774,Z4080,Z774,Z774⟩,Z1630,Z2652,Z3593⟩,⟨⟨Z1023,Z4155,Z1023,Z1023⟩,(R u101 Z1891 101),Z2880,Z3854⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3962,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1389 u92 92),Z2233,Z3247⟩,⟨⟨(R Z595 u92 92),Z4031,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1545,Z2388,Z3388⟩,⟨⟨(R u1 Z814 1),Z4098,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2722 u49 49) u61 61),Z3654⟩,⟨(R Z1127 u82 82),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,Z2059,(R u121 Z3038 121)⟩,⟨⟨Z462,Z3983,Z462,Z462⟩,Z1412,Z2262,Z3281⟩,⟨⟨Z690,Z4051,Z690,Z690⟩,Z1572,Z2484,Z3479⟩,⟨⟨Z928,Z4122,Z928,Z928⟩,Z1791,Z2791,Z3754⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,Z1227,(R Z2164 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z515,Z4000,Z515,Z515⟩,Z1504,Z2329,Z3305⟩,⟨⟨(R u71 Z748 71),Z4068,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1605,(R (R Z2616 u49 49) u59 59),Z3550⟩,⟨⟨Z992,Z4143,Z992,Z992⟩,Z1853,Z2824,Z3803⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3949,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1339 u82 82) u122 122),Z2221,Z3211⟩,⟨⟨Z570,Z4019,Z570,Z570⟩,Z1532,Z2369,Z3328⟩,⟨⟨Z778,Z4086,Z778,Z778⟩,Z1636,Z2656,Z3615⟩,⟨⟨Z1034,Z4159,Z1034,Z1034⟩,(R u101 Z1901 101),Z2885,Z3863⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,Z2238,Z3261⟩,⟨⟨Z599,Z4035,Z599,Z599⟩,Z1552,Z2408,Z3412⟩,⟨⟨Z865,Z4102,Z865,Z865⟩,Z1724,Z2753,Z3665⟩,⟨(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2947 57) 58),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1201,(R u121 Z2096 121),Z3052⟩,⟨⟨Z485,Z3987,Z485,Z485⟩,Z1461,Z2266,Z3291⟩,⟨⟨Z702,Z4055,Z702,Z702⟩,Z1584,Z2541,Z3508⟩,⟨⟨Z943,Z4130,Z943,Z943⟩,Z1817,Z2796,Z3760⟩⟩,⟨⟨⟨Z184,Z3937,Z184,Z184⟩,Z1233,(R Z2169 u122 122),Z3155⟩,⟨⟨Z538,Z4005,Z538,Z538⟩,Z1511,Z2340,Z3309⟩,⟨⟨Z759,Z4072,Z759,Z759⟩,Z1615,(R (R Z2642 u113 113) u116 116),Z3574⟩,⟨⟨Z996,Z4147,Z996,Z996⟩,(R Z1867 u116 116),Z2837,Z3823⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3954,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1349,Z2225,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z576,Z4023,Z576,Z576⟩,Z1536,Z2375,Z3339⟩,⟨⟨Z798,Z4090,Z798,Z798⟩,(R Z1654 u92 92),Z2661,Z3619⟩,⟨⟨Z1058,Z4163,Z1058,Z1058⟩,(R u37 Z1909 37),Z2905,Z3873⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1399,Z2243,Z3266⟩,⟨⟨(R Z621 u5 5),Z4039,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1556,Z2435,Z3434⟩,⟨⟨Z871,Z4107,Z871,Z871⟩,Z1735,Z2764,Z3690⟩,⟨(R u71 Z1165 71),Z2023,(R u58 (R u57 Z2951 57) 58),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,Z2031,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z444,Z3976,Z444,Z444⟩,Z1404,Z2254,Z3271⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,Z1562,Z2458,Z3445⟩,⟨⟨Z879,Z4112,Z879,Z879⟩,(R Z1760 u66 66),Z2769,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1215,(R Z2139 u41 41),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z496,Z3993,Z496,Z496⟩,Z1496,Z2271,Z3296⟩,⟨⟨(R u7 Z723 7),Z4061,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1590,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3515⟩,⟨⟨(R Z964 u81 81),Z4136,(R Z964 u81 81),(R Z964 u81 81)⟩,Z1837,Z2807,Z3776⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3942,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1288,(R Z2195 u59 59),Z3199⟩,⟨⟨Z547,Z4012,Z547,Z547⟩,Z1516,Z2345,Z3317⟩,⟨⟨Z771,Z4077,Z771,Z771⟩,Z1627,Z2648,Z3585⟩,⟨⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z4152,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u37 Z1885 37),Z2859,Z3829⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3959,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1367 u25 25) u59 59),Z2230,Z3239⟩,⟨⟨Z590,Z4028,Z590,Z590⟩,Z1542,Z2382,Z3384⟩,⟨⟨Z807,Z4095,Z807,Z807⟩,(R u37 (R u1 Z1666 1) 37),Z2667,Z3651⟩,⟨Z1102,(R u101 Z1939 101),(R u121 Z2935 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1191,Z2054,(R u121 Z3029 121)⟩,⟨⟨Z454,Z3980,Z454,Z454⟩,Z1408,Z2259,Z3278⟩,⟨⟨Z671,Z4048,Z671,Z671⟩,Z1568,Z2474,Z3454⟩,⟨⟨Z919,Z4116,Z919,Z919⟩,Z1773,Z2786,Z3746⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,Z1223,Z2156,(R u121 Z3136 121)⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,Z1501,(R u101 Z2310 101),Z3301⟩,⟨⟨(R u71 Z742 71),Z4065,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,Z2601,Z3528⟩,⟨⟨Z976,Z4140,Z976,Z976⟩,Z1844,Z2815,Z3789⟩⟩,⟨⟨⟨Z267,Z3946,Z267,Z267⟩,(R (R (R Z1336 u82 82) u92 92) u122 122),Z2218,(R Z3207 u122 122)⟩,⟨⟨Z567,Z4016,Z567,Z567⟩,Z1529,Z2365,Z3324⟩,⟨⟨Z775,Z4083,Z775,Z775⟩,Z1631,Z2653,Z3596⟩,⟨⟨Z1025,Z4156,Z1025,Z1025⟩,(R u101 Z1892 101),Z2881,Z3858⟩⟩,⟨⟨⟨Z360,Z3963,Z360,Z360⟩,(R Z1390 u92 92),Z2234,Z3258⟩,⟨⟨(R Z596 u92 92),Z4032,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1546,Z2389,Z3390⟩,⟨⟨(R u1 Z817 1),Z4099,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1703 65) 101),(R u101 Z2729 101),Z3656⟩,⟨(R Z1128 u82 82),(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z3884⟩⟩⟩,⟨⟨⟨⟨Z61,Z3915,Z61,Z61⟩,Z1197,Z2060,(R u121 Z3039 121)⟩,⟨⟨Z478,Z3984,Z478,Z478⟩,Z1413,Z2263,Z3282⟩,⟨⟨Z691,Z4052,Z691,Z691⟩,Z1580,Z2485,Z3501⟩,⟨⟨Z932,Z4124,Z932,Z932⟩,Z1799,Z2792,Z3756⟩⟩,⟨⟨⟨Z160,Z3934,Z160,Z160⟩,Z1228,(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z519,Z4001,Z519,Z519⟩,Z1506,Z2330,Z3306⟩,⟨⟨(R u71 Z749 71),Z4069,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1606,(R (R Z2618 u49 49) u59 59),Z3563⟩,⟨⟨Z993,Z4144,Z993,Z993⟩,Z1859,Z2829,Z3806⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3951,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1340 u82 82) u92 92) u122 122),Z2222,Z3219⟩,⟨⟨Z571,Z4020,Z571,Z571⟩,Z1533,Z2371,Z3330⟩,⟨⟨Z787,Z4087,Z787,Z787⟩,Z1641,Z2657,Z3616⟩,⟨⟨Z1038,Z4160,Z1038,Z1038⟩,(R u101 (R Z1904 u69 69) 101),Z2887,Z3864⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1395,Z2240,Z3262⟩,⟨⟨Z602,Z4036,Z602,Z602⟩,Z1553,Z2414,Z3424⟩,⟨⟨Z866,Z4103,Z866,Z866⟩,Z1726,Z2754,Z3666⟩,⟨(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),(R u58 (R u57 Z2948 57) 58),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,(R u121 Z2102 121),(R Z3077 u59 59)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3988,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1469 u25 25) u61 61),Z2267,Z3292⟩,⟨⟨Z705,Z4056,Z705,Z705⟩,Z1585,Z2560,Z3509⟩,⟨⟨Z948,Z4132,Z948,Z948⟩,Z1818,Z2797,Z3761⟩⟩,⟨⟨⟨Z186,Z3938,Z186,Z186⟩,(R u121 Z1265 121),Z2170,Z3158⟩,⟨⟨(R Z540 u73 73),Z4008,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1512,Z2341,Z3310⟩,⟨⟨Z764,Z4073,Z764,Z764⟩,Z1616,(R (R Z2643 u113 113) u116 116),Z3575⟩,⟨⟨Z1002,Z4148,Z1002,Z1002⟩,(R Z1868 u116 116),Z2841,Z3824⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3955,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1363 u25 25) u59 59),Z2226,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z577,Z4024,Z577,Z577⟩,Z1537,Z2376,Z3341⟩,⟨⟨Z801,Z4091,Z801,Z801⟩,(R Z1655 u92 92),Z2663,Z3620⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z4164,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u101 Z1932 101),(R Z2906 u116 116),Z3874⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3972,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1400,Z2250,Z3267⟩,⟨⟨Z628,Z4040,Z628,Z628⟩,Z1557,Z2437,Z3436⟩,⟨⟨Z875,Z4108,Z875,Z875⟩,Z1737,Z2765,Z3707⟩,⟨(R u71 Z1167 71),Z2025,(R u58 (R u57 Z2952 57) 58),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
