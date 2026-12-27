import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2366292 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 123709890978005) (lf 138548666662936)) (node (lf 7674638256168252833928) (lf 864792845495894168) (lf 16040943787) (lf 16912924796)) (node (lf 18143888236565) (lf 140200686117023) (lf 1711436585126035516) (lf 2080982)) (node (lf 99517413531813) (lf 1925327) (lf 3318163) (lf 99517413531813))) (node (node (lf 13221798021) (lf 62126769446929) (lf 9298154428528259072156) (lf 105564391079976)) (node (lf 117108257235091) (lf 35738222026781) (lf 139104396091597) (lf 123158187999296)) (node (lf 10805829783) (lf 141300197744825) (lf 141304358772929) (lf 10805829783)) (node (lf 100617059360931) (lf 663631) (lf 3375485) (lf 100617059360931))) (node (node (lf 110511187435657) (lf 8855234388183685070992) (lf 1013431976714698912) (lf 116559775957036)) (node (lf 118207768879251) (lf 106115557187765) (lf 140203773485287) (lf 2080963)) (node (lf 123705863954589) (lf 55531042086981) (lf 3482023) (lf 123705863954589)) (node (lf 1400875) (lf 132506252353681) (lf 12886007872) (lf 1400875))) (node (node (lf 1302673) (lf 104465954168998) (lf 130857454854310) (lf 131953475846196)) (node (lf 828750302635278472) (lf 139100905971869) (lf 9445818464107210014896) (lf 1884367)) (node (lf 11208532131) (lf 4899512329) (lf 3424565) (lf 11208532131)) (node (lf 103915460059301) (lf 6510256153) (lf 94568200896536) (lf 103915460059301)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 139103053766813) (lf 105563585773596)) (node (lf 10403111059) (lf 1414164371881811994) (lf 68727060930661) (lf 116560715481146)) (node (lf 121506572230797) (lf 140200551866543) (lf 141304358756543) (lf 138553498501216)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 3539301) (lf 125905424130181))) (node (node (lf 1122439) (lf 106114751783081) (lf 140202833862871) (lf 116559507521576)) (node (lf 99516339658901) (lf 68723570860085) (lf 139104127393965) (lf 138551351017536)) (node (lf 14966579355) (lf 9445602264933595545776) (lf 141303419248833) (lf 14966579355)) (node (lf 1384489) (lf 1827023) (lf 3473789) (lf 1384489))) (node (node (lf 95117487743109) (lf 169328817643556) (lf 1153045214430625952) (lf 17047060524)) (node (lf 118209782145171) (lf 103916399665309) (lf 9372026984762097385646) (lf 123158724870216)) (node (lf 88521223381137) (lf 125907840344261) (lf 3211535) (lf 88521223381137)) (node (lf 102815948431523) (lf 6241820741) (lf 14227767303) (lf 102815948431523))) (node (node (lf 1433759) (lf 104465886920854) (lf 132506789404901) (lf 12886392896)) (node (lf 32437539397651) (lf 1564735) (lf 2072805) (lf 14363033684)) (node (lf 1351717) (lf 936859236700815496) (lf 3440955) (lf 1351717)) (node (lf 130304007577765) (lf 794649) (lf 105563317338136) (lf 130304007577765)))) (node (node (node (lf 1597587) (lf 35737416622121) (lf 139103322218701) (lf 123155772080156)) (node (lf 29139004465171) (lf 104466222637226) (lf 68726792429613) (lf 15436562490)) (node (lf 121508719730837) (lf 9371810785588483047582) (lf 140754602934462) (lf 138553766936676)) (node (lf 8412526037914533249156) (lf 15906513101) (lf 3441009) (lf 8412526037914533249156))) (node (node (lf 1122313) (lf 97318390276241) (lf 140202699579551) (lf 15436415016)) (node (lf 117110136316053) (lf 35738221977629) (lf 1957999) (lf 1753155)) (node (lf 1318945) (lf 9445602263833815416992) (lf 3162371) (lf 1318945)) (node (lf 1333091880732491784) (lf 123709085556937) (lf 10201653272) (lf 1333091880732491784))) (node (node (lf 112711552868493) (lf 1387141674136010772) (lf 195719848296484) (lf 109963242962996)) (node (lf 1253401) (lf 139100906021021) (lf 1657386792661942320) (lf 138551887888456)) (node (lf 123705863938193) (lf 8412670170696942895236) (lf 3178773) (lf 123705863938193)) (node (lf 837765199746654370) (lf 122609976533143) (lf 15033171975) (lf 837765199746654370))) (node (node (lf 10805715085) (lf 106115288719529) (lf 132506789404841) (lf 1491023)) (node (lf 102814874558611) (lf 106115691405495) (lf 1876149) (lf 131955623329876)) (node (lf 55528894308389) (lf 647245) (lf 3473729) (lf 55528894308389)) (node (lf 8707655931444491223180) (lf 14967070875) (lf 10201194520) (lf 8707655931444491223180)))) (node (node (node (lf 11074084997) (lf 62125695672361) (lf 139103053717661) (lf 94569274638376)) (node (lf 46732801187861) (lf 104466155389082) (lf 130307900350637) (lf 109964048269376)) (node (lf 8117414157133615939724) (lf 1441187619047702560) (lf 141304359002337) (lf 2080998)) (node (lf 100616656707747) (lf 15906611405) (lf 3252619) (lf 100616656707747))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 141302345490653) (lf 98967589650476)) (node (lf 7822122132367603810436) (lf 68723839311901) (lf 132507192090799) (lf 15302418532)) (node (lf 53330676293661) (lf 1613893) (lf 3293443) (lf 53330676293661)) (node (lf 8560081976655523119240) (lf 132505178579089) (lf 12080701492) (lf 8560081976655523119240))) (node (node (lf 647199) (lf 105015777091751) (lf 131407277777095) (lf 14362771508)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 132507191877809) (lf 1753167)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 3457321) (lf 123708011454617)) (node (lf 1417261) (lf 122060220711062) (lf 16912539772) (lf 1417261))) (node (node (lf 14026940553) (lf 106115288703129) (lf 132506789159081) (lf 15033876576)) (node (lf 981871590655615122) (lf 106115691372719) (lf 208915598770268) (lf 15302574180)) (node (lf 99517145063587) (lf 1695949) (lf 3195211) (lf 99517145063587)) (node (lf 4228243495) (lf 68725987057749) (lf 123155503644696) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 16040468655) (lf 139103322218715) (lf 17046896664)) (node (lf 1812111379) (lf 864792845361676440) (lf 130857723322538) (lf 2080950)) (node (lf 88521223397517) (lf 105015911309487) (lf 16980353213) (lf 125359358771296)) (node (lf 95119098552453) (lf 1794243) (lf 3391845) (lf 95119098552453))) (node (node (lf 7231862348606289805445) (lf 97318524526761) (lf 9298167940976408625308) (lf 13087604776)) (node (lf 99516339626131) (lf 68723839311931) (lf 139104396091565) (lf 125357211287616)) (node (lf 12819112095) (lf 106115288670369) (lf 141304224686305) (lf 12819112095)) (node (lf 127005875298467) (lf 909391) (lf 3391869) (lf 127005875298467))) (node (node (lf 110512261243017) (lf 8855301943827497287824) (lf 1153045214564941984) (lf 14362705964)) (node (lf 100615985504407) (lf 106115557187757) (lf 131407411994799) (lf 13422420040)) (node (lf 106113677910169) (lf 55531042021381) (lf 3547567) (lf 106113677910169)) (node (lf 58827831894059) (lf 8265082710607389065360) (lf 1597575) (lf 58827831894059))) (node (node (lf 1433745) (lf 104465954168982) (lf 127558852591782) (lf 138550545711156)) (node (lf 828750302635262088) (lf 139100905906333) (lf 9445818464107209818288) (lf 16913129596)) (node (lf 11476967587) (lf 114912455614661) (lf 3473717) (lf 11476967587)) (node (lf 95119232770189) (lf 696393) (lf 98966247473176) (lf 95119232770189)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 123709890928845) (lf 109961632350236)) (node (lf 84672462880915) (lf 1414163272302936090) (lf 62129722662957) (lf 14362820666)) (node (lf 121506840682645) (lf 140200551866527) (lf 140203773386943) (lf 17047486560)) (node (lf 99517413499013) (lf 5436448837) (lf 3285391) (lf 99517413499013))) (node (node (lf 1237127) (lf 132503030849705) (lf 123710025162911) (lf 14362673192)) (node (lf 117108525703317) (lf 68723570860077) (lf 9298240007368016167116) (lf 17047224384)) (node (lf 12819095703) (lf 9445602264933595545760) (lf 1157564759124345056) (lf 12819095703)) (node (lf 1333091880732508196) (lf 1958095) (lf 3539325) (lf 1333091880732508196))) (node (node (lf 112709673787525) (lf 169328817643540) (lf 59930162274341) (lf 12215287860)) (node (lf 118209782210711) (lf 139100906021045) (lf 1974385) (lf 125357748158536)) (node (lf 106113677893785) (lf 112713432342661) (lf 3244303) (lf 106113677893785)) (node (lf 129204227498147) (lf 6241820693) (lf 14228185172) (lf 129204227498147))) (node (node (lf 927837191354318982) (lf 106115288719541) (lf 128108608659657) (lf 1491011)) (node (lf 50031738724379) (lf 35738356244527) (lf 2072789) (lf 123159530176596)) (node (lf 55528894275619) (lf 8560226109437932765320) (lf 3277119) (lf 55528894275619)) (node (lf 130303739076749) (lf 598041) (lf 10201096216) (lf 130303739076749)))) (node (node (node (lf 1597603) (lf 62125695688745) (lf 123709890863261) (lf 15436316700)) (node (lf 29139004497941) (lf 104466222637210) (lf 132507057873125) (lf 138550948364346)) (node (lf 121508719730829) (lf 9371806279240076607646) (lf 1153061708313116862) (lf 17047519332)) (node (lf 8412526040113757855876) (lf 14027432077) (lf 3457393) (lf 8412526040113757855876))) (node (node (lf 40134926082057) (lf 106114751766673) (lf 9371954918371161129118) (lf 131952670539816)) (node (lf 99516339626117) (lf 68723839311925) (lf 1648378493627121710) (lf 1753283)) (node (lf 35736342749213) (lf 565315) (lf 3187075) (lf 35736342749213)) (node (lf 128105521160357) (lf 132505178579145) (lf 11274616839) (lf 128105521160357))) (node (node (lf 95118293049477) (lf 12416622757) (lf 1603340847750348836) (lf 12080242740)) (node (lf 2214797333) (lf 106115557138605) (lf 1657386792527724592) (lf 17047289928)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 3178785) (lf 123708011454621)) (node (lf 1053937981860438178) (lf 14899929286) (lf 15033491552) (lf 1053937981860438178))) (node (node (lf 14026940557) (lf 106115288719513) (lf 128108608430249) (lf 1695926)) (node (lf 120407060603027) (lf 106115691405487) (lf 1745077) (lf 138552693194836)) (node (lf 55528894341157) (lf 745551) (lf 3522881) (lf 55528894341157)) (node (lf 8707709976289488486540) (lf 122060556427418) (lf 13892780056) (lf 8707709976289488486540)))) (node (node (node (lf 13221568645) (lf 62126769446957) (lf 139103053652125) (lf 98967321215016)) (node (lf 83418980732527781374738436) (lf 1548349) (lf 139104127639725) (lf 13893107776)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 141304359002305) (lf 138554572243056)) (node (lf 127004935774371) (lf 14832738445) (lf 3449251) (lf 127004935774371))) (node (node (lf 110510650499205) (lf 132504104607913) (lf 123710025212065) (lf 12215222316)) (node (lf 7822230218758660702340) (lf 68723570810925) (lf 140203907735783) (lf 1884355)) (node (lf 53330676293657) (lf 55530505183301) (lf 3350935) (lf 53330676293657)) (node (lf 8560118005452542083208) (lf 132506252353737) (lf 1490951) (lf 8560118005452542083208))) (node (node (lf 647215) (lf 105015777091735) (lf 131407277777063) (lf 123157382692916)) (node (lf 720660063086346376) (lf 139101174472877) (lf 132507057856689) (lf 1753295)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 3522857) (lf 123708011454609)) (node (lf 97318390292645) (lf 122060220711062) (lf 2080903) (lf 97318390292645))) (node (node (lf 11879587985) (lf 101716973658265) (lf 1925227) (lf 15302312036)) (node (lf 981886983952629915) (lf 106115691372703) (lf 208915598770236) (lf 1884374)) (node (lf 125905424130211) (lf 1794253) (lf 3244363) (lf 125905424130211)) (node (lf 7449600047) (lf 68725987057693) (lf 125354526933016) (lf 7449600047))))) (node (node (node (node (lf 1204357) (lf 11745452199) (lf 123709890977949) (lf 12215091228)) (node (lf 10134659219) (lf 11584834534455803985946) (lf 1941613) (lf 105565599039546)) (node (lf 121506840682651) (lf 105015911309471) (lf 1153060608667254972) (lf 15436873824)) (node (lf 99517145063557) (lf 1925315) (lf 3424613) (lf 99517145063557))) (node (node (lf 73735) (lf 106114751783085) (lf 123710025195735) (lf 109962437656616)) (node (lf 117108525670547) (lf 33539064504365) (lf 132507057627309) (lf 15436611648)) (node (lf 10671579287) (lf 141300197695665) (lf 141304224686273) (lf 10671579287)) (node (lf 127005875364007) (lf 1712335) (lf 3416479) (lf 127005875364007))) (node (node (lf 7379454313395251101828) (lf 1482805) (lf 9445746397716005126304) (lf 123156845821996)) (node (lf 118208171548823) (lf 106115557187741) (lf 140203773452463) (lf 116561655005256)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 3227913) (lf 123705863954585)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 13422362631) (lf 102816082665643))) (node (node (lf 1302663) (lf 101167352037526) (lf 1071984270166769830) (lf 17047126068)) (node (lf 1269787) (lf 9298023808194401632412) (lf 9445818464106941382832) (lf 2080847)) (node (lf 11476983971) (lf 110514274869385) (lf 3522869) (lf 11476983971)) (node (lf 130303739125925) (lf 696345) (lf 12215058456) (lf 130303739125925)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 139103322218709) (lf 116558702215196)) (node (lf 1220629) (lf 105015911211163) (lf 68727060930605) (lf 123157785346106)) (node (lf 121506840682637) (lf 140200551833775) (lf 140754603065566) (lf 15436906596)) (node (lf 125905692565637) (lf 14027432133) (lf 3309935) (lf 125905692565637))) (node (node (lf 1368199) (lf 132504104607919) (lf 140202833862815) (lf 123156577386536)) (node (lf 99516071190661) (lf 68723570860061) (lf 8855504637150434525356) (lf 13423370312)) (node (lf 14966841503) (lf 9445602264933595480224) (lf 1157564759124345024) (lf 14966841503)) (node (lf 1333088032240467976) (lf 1712209) (lf 3383707) (lf 1333088032240467976))) (node (node (lf 95118293082253) (lf 169328347742228) (lf 195720318328900) (lf 105565196386356)) (node (lf 7895918115861830975622) (lf 103916399599773) (lf 1657386792662171728) (lf 15436677192)) (node (lf 123705863938201) (lf 117111478853765) (lf 3260687) (lf 123705863938201)) (node (lf 129205167038635) (lf 14832803989) (lf 1753095) (lf 129205167038635))) (node (node (lf 2214731785) (lf 101717107974313) (lf 128108608659625) (lf 1597622)) (node (lf 102815008792731) (lf 35738356244511) (lf 2072757) (lf 125358553464916)) (node (lf 29140078370853) (lf 1044945627757707400) (lf 3408193) (lf 29140078370853)) (node (lf 6936768500368374268044) (lf 14967087323) (lf 13087473688) (lf 6936768500368374268044)))) (node (node (node (lf 873787397950718084) (lf 62126769446959) (lf 139103322218653) (lf 138548935098396)) (node (lf 29138736029701) (lf 855787295844155546) (lf 139104396091627) (lf 17047175226)) (node (lf 6936696433977169445004) (lf 1581121) (lf 140203706269886) (lf 16108011632)) (node (lf 1368103) (lf 14832738501) (lf 3482023) (lf 1368103))) (node (node (lf 79791760533807327459983364) (lf 132504104607917) (lf 1843297) (lf 138549740404776)) (node (lf 117108525670533) (lf 35738221912093) (lf 132507192090855) (lf 15033172035)) (node (lf 35736342732825) (lf 1614019) (lf 3227907) (lf 35736342732825)) (node (lf 6789194545579406164104) (lf 132506252353741) (lf 11275395112) (lf 6789194545579406164104))) (node (node (lf 112711552966797) (lf 12416622741) (lf 15906709733) (lf 13893009460)) (node (lf 2214797321) (lf 106115557138589) (lf 141303419363565) (lf 14227767375)) (node (lf 106113677861009) (lf 127008023060679) (lf 3227943) (lf 106113677861009)) (node (lf 1053944579064430763) (lf 14899929238) (lf 15301927012) (lf 1053944579064430763))) (node (node (lf 10805715081) (lf 101717107875993) (lf 132506789388489) (lf 14228570196)) (node (lf 120409073885339) (lf 106115691405471) (lf 138553767657652) (lf 17047388244)) (node (lf 55528894275589) (lf 876623) (lf 3547567) (lf 55528894275589)) (node (lf 8707709974640019669132) (lf 1810525) (lf 116558433779736) (lf 8707709974640019669132)))) (node (node (node (lf 11074117765) (lf 35737416572945) (lf 9298167940976811344076) (lf 12215189544)) (node (lf 86321931657363) (lf 35738222026805) (lf 132507057823949) (lf 116561118134336)) (node (lf 2214846491) (lf 1441187618913386528) (lf 141304358904033) (lf 17047617648)) (node (lf 100617059377319) (lf 15906480269) (lf 3187075) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 123709890896033) (lf 105564659515436)) (node (lf 7822230220957683957892) (lf 68723570810909) (lf 132507192058031) (lf 16913031292)) (node (lf 87046200935750735069642768) (lf 55531042054213) (lf 3416479) (lf 87046200935750735069642768)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 1491079) (lf 8560118009301034123400))) (node (node (lf 9961593105864873607174) (lf 105015642742935) (lf 131407143297191) (lf 125356405981236)) (node (lf 828750302635278484) (lf 139101174472861) (lf 132507057660081) (lf 15033172047)) (node (lf 1335331) (lf 1646665) (lf 3375413) (lf 1335331)) (node (lf 97318390292621) (lf 6510256201) (lf 85772107743256) (lf 97318390292621))) (node (node (lf 14027071633) (lf 106115288604825) (lf 16040960235) (lf 1884342)) (node (lf 981886983952621714) (lf 140200686117047) (lf 208915598639164) (lf 16107880560)) (node (lf 99517413499043) (lf 1925325) (lf 3178833) (lf 99517413499043)) (node (lf 11879702699) (lf 68725718556749) (lf 15436283928) (lf 11879702699))))) (node (node (node (node (lf 1335429) (lf 12819226795) (lf 121510733455517) (lf 102265050841116)) (node (lf 10403094675) (lf 1414164371881812010) (lf 68726792478821) (lf 109963645616186)) (node (lf 121506572230805) (lf 140200551866551) (lf 141304358887615) (lf 131956428636256)) (node (lf 125906229469349) (lf 1925339) (lf 3457381) (lf 125906229469349))) (node (node (lf 319495) (lf 132503030849709) (lf 140202833862875) (lf 13892911144)) (node (lf 86321931657349) (lf 33539064504349) (lf 130307497500845) (lf 131954281152576)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 141304224555201) (lf 12819095707)) (node (lf 6715398561535624495238) (lf 1695943) (lf 3441021) (lf 6715398561535624495238))) (node (node (lf 86321394720901) (lf 1387141674136010772) (lf 1153045214564843680) (lf 138550008840236)) (node (lf 118209782161559) (lf 103916399665325) (lf 9372026984762365821102) (lf 14362935368)) (node (lf 123708011454623) (lf 117111747322053) (lf 3162383) (lf 123708011454623)) (node (lf 129204361732267) (lf 1744981) (lf 13422878792) (lf 129204361732267))) (node (node (lf 1433735) (lf 855785096552431766) (lf 130857387475110) (lf 12483739706)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 9445818463007429755056) (lf 2080975)) (node (lf 93469629776035) (lf 1044949476249747652) (lf 3359035) (lf 93469629776035)) (node (lf 130303739125901) (lf 794697) (lf 102264782405656) (lf 130303739125901)))) (node (node (node (lf 1335443) (lf 1450033) (lf 123709890928797) (lf 14362574876)) (node (lf 29138736029715) (lf 855787295844155546) (lf 68726792429645) (lf 125356808634426)) (node (lf 121506572181645) (lf 140200551833759) (lf 140754603065534) (lf 131956697071716)) (node (lf 8412526040113757855906) (lf 14832771277) (lf 3408241) (lf 8412526040113757855906))) (node (node (lf 1630343) (lf 106114751766697) (lf 140202699612375) (lf 125355600674856)) (node (lf 117108257235077) (lf 35738221977645) (lf 9298226494919463764140) (lf 14228676692)) (node (lf 8191210140627843104918) (lf 9445602264933327044768) (lf 1157563658807279808) (lf 8191210140627843104918)) (node (lf 1333091880732508168) (lf 101553310987325458780586000) (lf 10200743943) (lf 1333091880732508168))) (node (node (lf 112710479126669) (lf 1387141674136010772) (lf 195720318328868) (lf 13087703092)) (node (lf 7896026205551422750854) (lf 139100906021037) (lf 1657386792662171696) (lf 131954818023496)) (node (lf 106113677893777) (lf 125907571875973) (lf 3326223) (lf 106113677893777)) (node (lf 129205167055019) (lf 120960574849172) (lf 1753223) (lf 129205167055019))) (node (node (lf 5436088337) (lf 101717107974297) (lf 132506789404873) (lf 13423263816)) (node (lf 120407194837147) (lf 1432179320012783646) (lf 1876181) (lf 15436775508)) (node (lf 55528357437477) (lf 1044949476249747592) (lf 3440961) (lf 55528357437477)) (node (lf 8707709976289488486564) (lf 14832853147) (lf 109961363914776) (lf 8707709976289488486564)))) (node (node (node (lf 10000343173) (lf 35737416605737) (lf 121510330736797) (lf 17046929436)) (node (lf 46732801155093) (lf 103366643761306) (lf 132507057873069) (lf 13087801408)) (node (lf 8117414157133615939732) (lf 1441187619047702576) (lf 141304359002353) (lf 16913318012)) (node (lf 1324083581831888902) (lf 15906480325) (lf 3539313) (lf 1324083581831888902))) (node (node (lf 84122371432581) (lf 132503030833297) (lf 123710025212113) (lf 17047027752)) (node (lf 117110136348821) (lf 68723839311917) (lf 140203907735787) (lf 15033983072)) (node (lf 35736342732817) (lf 1630403) (lf 3252619) (lf 35736342732817)) (node (lf 8560118009301034123428) (lf 123709085556881) (lf 11543830572) (lf 8560118009301034123428))) (node (node (lf 647185) (lf 846777897163456660) (lf 1062977070777794724) (lf 116560312827956)) (node (lf 88520954929301) (lf 139101174472885) (lf 132507192107217) (lf 14228774996)) (node (lf 123705863905425) (lf 7896134315035445444742) (lf 3408169) (lf 123705863905425)) (node (lf 1053944579064422562) (lf 14430027926) (lf 1884295) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 106115288703145) (lf 132506789388457) (lf 1753270)) (node (lf 102815008776339) (lf 140200686117051) (lf 2072701) (lf 15034138720)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 3178821) (lf 95119098552483)) (node (lf 8707709976289488437388) (lf 68725718605853) (lf 14362542104) (lf 8707709976289488437388)))) (node (node (node (lf 11074183301) (lf 62126769446953) (lf 9298167940976811344028) (lf 102265856147496)) (node (lf 99516071190675) (lf 35738222026797) (lf 132507057823917) (lf 14362869824)) (node (lf 4228128799) (lf 106115691389105) (lf 141304358904001) (lf 17047715964)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 3219847) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 1153045214564942032) (lf 13087637548)) (node (lf 100615582834835) (lf 68723570745373) (lf 140203907735727) (lf 2080835)) (node (lf 106113677910173) (lf 55530236715013) (lf 3449251) (lf 106113677910173)) (node (lf 8560118009301034107016) (lf 132505178546321) (lf 12483354682) (lf 8560118009301034107016))) (node (node (lf 1187975) (lf 855785096552431766) (lf 130857454854342) (lf 15436513332)) (node (lf 828746454143238280) (lf 103915996946589) (lf 9445818464107210014928) (lf 15034081376)) (node (lf 2885984291) (lf 5436416069) (lf 3391797) (lf 2885984291)) (node (lf 130304007577771) (lf 794709) (lf 92369177608216) (lf 130304007577771))) (node (node (lf 14027202705) (lf 833265998702641304) (lf 15906726059) (lf 16107618416)) (node (lf 1286173) (lf 140200686117039) (lf 1711436585126035516) (lf 16913186940)) (node (lf 125905692565667) (lf 1794255) (lf 3342673) (lf 125905692565667)) (node (lf 11879702695) (lf 68725718556701) (lf 131951596797976) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1a390c3e90bed 0x52391c6f707ce 0x67c0de4385870a 0x54c196472588e2) (w 0x504035472785b2 0xa340f9414182a2 0x16942af4729859a 0x1cae29f85608abf)) (q (w 0x15ca396c3870841 0x16542c345738a86 0x113c398c5630e5f 0x429b85348e67) (w 0x6fc03c84e68a6b 0xca229bc477047a 0xf04222473584ee 0x61e0c385368e6f))) (q (q (w 0x15b429bc5a50b45 0x7cc0b181d68b47 0x1cac2d3473983ee 0x1cf624284fe8e77) (w 0x1cfe0a3815b00d5 0x9223a0c14f00d5 0x2023a1c2bb02e6 0x5b41244745809a)) (q (w 0x17429d854e8e8f 0x153e02681f68a77 0x13f23a4c15700d5 0x121427d474b87fe) (w 0x150e2a185648e9b 0x1d3e20984050711 0x163a3a8c1350639 0x168c18e47538a6e)))) (q (q (q (w 0x99409580cc8eab 0x167c2bc475784c2 0x152602e83770a92 0x13922bcc12901f1) (w 0x13cc379459f8476 0x564316475989da 0x564070475b8c42 0x1d7e2cd85848ebb)) (q (w 0x1aa3b0c3bb0891 0x523b1c5cb0dae 0x28406f46af8d5e 0x1d9e2af856c8ecb) (w 0xa4a3b4c35508c5 0x16942c1476b85ee 0x1db6114806a8b4b 0x1aa3b7c5410ac5))) (q (q (w 0x1dce10087718246 0x1aa3bac2f904cd 0xbf429542f585ea 0x11423bbc331064e) (w 0xdb23bcc24d0e62 0x1dee00a8335066e 0x9923bec2fd0a1d 0x16542d4477f8332)) (q (w 0x1e0e1aa83d68f03 0x6ea3c2c4bb0a1d 0xd542fb4787833e 0xd5431547898bfa) (w 0x81c035478b8c62 0xabc15986468f1b 0x1e3e15986008c8f 0x1aa3c8c2f104c5))))) (q (q (q (q (w 0x11223c9c2ff0602 0xc1c13147958762 0xa5c091878c8f2f 0xbcc17a478d8526) (w 0x1e660a680da85eb 0x6d23cdc1c9052d 0x3b4035479d82ee 0x1e8621485108f3f)) (q (w 0x1e8e184830b00d5 0x1e9633382a50c75 0xa423d3c42d0a21 0xd541ed43038606) (w 0x1e7e0e2879e8f53 0xa4a181c1c50605 0xc0c03580ed060a 0x10ae215806a860b))) (q (q (w 0x1a823d5c22f0f39 0x9223d6c14b029a 0xc123d7c4510e62 0x141c26347b1809a) (w 0x166c2d344d589aa 0x1ece39d84fa8a0f 0xd6e1ad847306ad 0x1e0a3dac29d0491)) (q (w 0x181430587b7818e 0x1ee61f386130c1e 0x1ee63dc83e90bb9 0x1eee03d820300d5) (w 0x182c3dec35507a5 0x31c1ea460b87d6 0x182e30585dd0f7f 0x182a3e0c2fd0a21)))) (q (q (q (w 0x184c30786050852 0xefc035460b8c2e 0x8fc116806a8f87 0x1f1e17e87848f8b) (w 0x182e30587b90c21 0x12ec3dcc35508bd 0x8ae115806a8f93 0x11223e5c1690491)) (q (w 0x1aa3e6c52902b2 0x10941e947cf8186 0x1f4e24a84de8fa3 0x1f14180842d0a25) (w 0xd5a3eac4bb09ca 0x12ec22f850d0852 0x6340bf80148faf 0x14c42ce85508fb3))) (q (q (w 0x15aa04dc0010136 0x174177854d0b16 0x4f401983ae85df 0x151c29985530afa) (w 0x6ac0d881f900ba 0x9f4197453380de 0x3e22a6c1550472 0xe222a8c08707de)) (q (w 0x9222b5c39908fe 0x1c0c9457d8576 0x160c227418f831e 0xcc418087408327) (w 0x118a2c1c2d90652 0x9922c5c35508d6 0x5143a44741818e 0xb3c0e681f48e93)))))) (q (q (q (q (q (w 0x1f6e1528746859f 0x158429f85a709fd 0x1f7614f83168a7f 0x1f7e38c87b70d05) (w 0x5cc3f0c7330491 0x1f9606382628fc7 0x155a3f3c0c707ad 0xa1a3f4c4530b4a)) (q (w 0x15ec1bb47eb8382 0x15ee064826486ef 0x7523f6c19f04c1 0x15042ac41fd83fa) (w 0x64e29e81928a83 0x122427d453d8ada 0x161e3c085868fdf 0x161c226478189f2))) (q (q (w 0x8cc112806a8b0f 0x1fce076828e8fe3 0x13ec3fac75309a5 0x15663b785588fef) (w 0x92a3b7c3f90e15 0x10c1b647f98552 0x1fee15184fa86db 0x1dc23fec2a909f9)) (q (w 0x1dc613282630412 0x92a3ffc40f079d 0x5c40d84801853a 0x201615986aa9007) (w 0x117a403c3fb09f9 0x16642a248098976 0x167429880008a8b 0x202e0a4811a8a63)))) (q (q (q (w 0x202a406c3050f62 0xaa4127480b809a 0x203e0e48166849f 0x141e2b0850709f9) (w 0xbc1ed48118496 0x67c13248138056 0x1c0c0cf858a902b 0x1d0c33c87050c5a)) (q (w 0x1b2437b82bb0e8e 0x16ac2ba856507c6 0xaec383848d0a02 0x67c133481787ea) (w 0x205e28f88169033 0x1ac40dc0c304c5 0x153440ec261033a 0x107a40fc27d05fa))) (q (q (w 0x19e220fc42306f6 0x205c36f85d3103e 0x1b7e17e86788847 0x1a343edc5070fb5) (w 0x205c15d832b058a 0x13dc1e3841f0296 0xfd4211862d0dbe 0x108c13986788847)) (q (w 0x108e1f286a10bf2 0x141e15d85070e8d 0x1b7e248848d0e1d 0x108a40bc2c50525) (w 0x2054352442387be 0x1614227481f818e 0xe9427245858b36 0xfc07148218756))))) (q (q (q (q (w 0xcbc18082ff00d6 0x8ec23b882104fa 0xa406c44778a3e 0x44423b88238056) (w 0x147c13e823b0662 0x2096187881a88ef 0x208a396c37d0e59 0xc04173806b0222)) (q (w 0xcbc19882f705fe 0x10f42f2882384fa 0x13dc12283a50782 0xe22413c23b0a3a) (w 0x202414c399096e 0x11dc257482b807e 0x208c1d5838109c6 0xb9c20981131056))) (q (q (w 0x9f4197833105ee 0x8ec41385e502b2 0x13dc122851d0cd2 0xe0621183e503b2) (w 0x44c41586731045 0xcbc19882f705ce 0x13dc122815904fa 0xac01480e088ef)) (q (w 0x111c1d4842d00d6 0x20ae3368388904f 0x209a416c7930a21 0x9f423b82390452) (w 0x108c0ec866902b2 0x20b223bc3e50bca 0x314035482d877a 0x10c3ae802b105f)))) (q (q (q (w 0xe9441183c50452 0x208e13e838f087a 0x38c17b811105cd 0x8e401f854d0662) (w 0x19dc21e827d1046 0x19a40ec84f7048a 0x108c1f284770bca 0x148433443818702)) (q (w 0x1a7a1c0c4230702 0x17a423bc275103e 0xc3c035481f8a42 0x10a43df4823861a) (w 0x209a419c69f1063 0xcbc1148511086e 0x20cc0ac82fd0a9a 0x8e43b6483584ea))) (q (q (w 0x10ec216832f0edb 0x17cc17e82710a22 0x207c41a85e90b62 0xe0621183e50702) (w 0x10ee28884290bed 0x17a440fc52105fa 0x74a41ac42307ca 0x154405e8299000e)) (q (w 0x44404282e70e5a 0x209c03b80e301c2 0x143c21b842d0406 0x564195832f0a22) (w 0x80e17e82730a42 0x7641e384f7048a 0x1444214869e8e5b 0x209e21188350e5a))))))) (q (q (q (q (q (q (w 0x209c18387db0d09 0x1cb431082bb07ea 0x1f6e1c08423106a 0x16ac2ba85650e8d) (w 0x20de24688278a02 0x18843ed851d0d4e 0xaec1fa88350e5a 0x19a4396c3810846)) (q (w 0xa4017836e8fb7 0x1484223842d0f8a 0x1e4c289483582b2 0xcd419b83669073) (w 0x20d439e84e69077 0xeac29083f50776 0xf0421b88388e7b 0x10b43e284e29073))) (q (q (w 0x1f5a41ec521086e 0x20240168337074e 0x12ec290846908c2 0x148441c87d48faf) (w 0xbc23247d58976 0x5b43174465805a 0x124429f483982e6 0x210629f8248907f)) (q (w 0x1f5c41c867b0922 0x1f5e15d83f50cfa 0x11943ea83a71011 0x17923eac4bb08de) (w 0x1792421c3bb106a 0xeec42184e50e7a 0x1c3239ec5210ce6 0x169c39e8475107e)))) (q (q (q (w 0xfd412485610b36 0x1cb43eb87d50576 0x108c3ed83e50702 0x139c1f688288ac3) (w 0x11d441a844709ca 0x189c2ef86230eb6 0x148421a816d1072 0xf943eb85610776)) (q (w 0x108c3ed872d0702 0x187441b867e8847 0x20b422345618576 0x15822cdc5210852) (w 0xfd41c0872d0846 0x5b4178861e8703 0x2343fc825104c6 0x158413980c701ba))) (q (q (w 0x14042d585750aca 0x5641fa82bb091a 0xbec17c806a84a3 0x1d7406386828847) (w 0xe04128827d0086 0xd9a128c3810e02 0xf621cac395071e 0x10dc1de84c3105e)) (q (w 0xe541b787b90712 0x1aaa261c3550fa2 0xe041f2860304a2 0x10741f683d284a3) (w 0x1c2a1cac355072a 0x9461c0825107be 0x1b4a2b0c12b00d5 0xe04128861f87c6))))) (q (q (q (q (w 0x107a128c3810e3a 0xe22313c14b02b2 0x1394273839908fa 0x1cb60ce826089cf) (w 0x10aa39ec0bf01b1 0x1d041ec8041034a 0xd5406384c304e6 0x1c04341846f072a)) (q (w 0x1b9c36085db0c06 0x187c1e384f70e32 0xf941c082510d56 0xe0606083d484a3) (w 0xcb2084c109052d 0xe563c9806b044a 0x1392215c0ff0841 0x1d6e23784c38976))) (q (q (w 0xd4a3eac2f70659 0x1342104353866a 0x139a3ebc0810736 0x129427144e79076) (w 0x20a61f286028fb7 0x10723a2c3bf0e89 0xa4a416c37906fe 0xf7c37b43ef87de)) (q (w 0x20d61cc841c905f 0x20de1ef83e50bf1 0x1a0a41cc7930d05 0xf7c33c483b8a3e) (w 0x38c04280bc907f 0xfb422383210eba 0x2043eb804d0092 0x21631383bd0082)))) (q (q (q (w 0xde61bc837f0841 0x159430580990ff1 0xdfe3fe85ab0aea 0x1d761d483a5088d) (w 0x20423ebc5210f4d 0x210e15e80998132 0x1a0c2de86730b35 0x1304287459b8cee)) (q (w 0x4400480ba908b 0x7340ee874f022a 0x1ac17a80ed052a 0x8cc11282d902a6) (w 0x210c0a9860483bb 0x19a441f83f50b36 0x151c2ce85528b37 0xf8c1ef86c88a8f))) (q (q (w 0x151e2a3805c8aa7 0xb143e280ed0525 0xb34084459d85ee 0x4263a781cd03e6) (w 0x148416187d70729 0x148434147d785ee 0x21261f1866e908f 0xaa4303459b8b36)) (q (w 0x16743ea484b857a 0xf0427142c5858a 0x20f42898793047e 0x1f561ef86a08b3b) (w 0x204241ec3df0ba5 0x213630182a9012e 0x213e1c7839909c5 0x108a25fc4bf0a1d)))))) (q (q (q (q (q (w 0x9cc19380e10082 0x20dc2a980c70f5a 0x206a3d6c3df105e 0x1eb42cd485184e6) (w 0xb6427b83c7105a 0x17ea429c83d0faa 0x20da42ac5df02e2 0x20b4035842310a2)) (q (w 0x8cc11284f7078e 0x166c3ea8853107a 0x7040b481ee8fab 0x159c2b282870492) (w 0x16842d585ad0aea 0x42434282a90ffa 0x42634d869707ea 0xaa40f681691081))) (q (q (w 0xc1c4118685009a 0x424242856b0d56 0x1a5c2e0840507ea 0x1882084c2e90d36) (w 0x1264351817108ee 0x25c0b485e903e2 0xa1c3fc82490382 0x16b42ba85670aca)) (q (w 0x1a143fe85a10b56 0x42414d82cd0226 0x1d3c2cd83f505d2 0x4263ea869b0d2e) (w 0x1a92089c1cd0521 0x1a7c21485150982 0x1a6c34b874f0d56 0x15ae166811283e3)))) (q (q (q (w 0x4263ea810903e1 0x1a6c2cd88230d55 0xc1c355482d8b82 0x17a406380da907b) (w 0x15943fc808d07ca 0x1ff42d5869f0aea 0x20b403b883d0d0a 0x8040a0859b07ea)) (q (w 0x1a6c3ea85c10212 0x1a52084c7d503e2 0x108a0f8c2f105fa 0x37401480c70db6) (w 0x108a34dc27301c6 0x13434d85f30b62 0x3940468097022a 0x159c2b282890ff2))) (q (q (w 0x16842d585ad0aea 0xfd40f882a90ffa 0x7c617482d902a6 0x17b42f9c1130e9d) (w 0x1b9c42683e50bce 0x1c9c193852104e6 0xb640a983f503e2 0x176c373842283e3)) (q (w 0x41c06e469b85fa 0x97a097c0c3025e 0x1ac12fc02b005a 0x4bc0ee86948e4f) (w 0x148421c872700ca 0x1a6c1e382450656 0x54c0f882250466 0x1e9c34a474f85b2))))) (q (q (q (q (w 0xf1c122806b03ba 0x1a6c3a78273064a 0x7760f882250466 0x7742e185f30b7d) (w 0x7c4119869b05b2 0xc9606383d883bb 0xeac37385210a1d 0x8cc34d81dd0b7f)) (q (w 0x4bc03541dd83e2 0xcac29084390bb6 0x180a097c15304e6 0x15943fc80970876) (w 0x10e63fe85ab0aea 0x4bc21c85211099 0x1a6c0ee85bf07ea 0xb640f882250466))) (q (q (w 0x4262cd87d50212 0x42430483f51085 0x216042861e825f 0xc01480bd01b1) (w 0x108a05ec00b0056 0xde420f82fd010a 0x13dc3138273017a 0x1a52042c245078e)) (q (w 0xcbc161852106fe 0x189c1398085064e 0x13dc1e3841f07ea 0x77617e8828810b) (w 0x7c6015802d04d1 0x185c04b82bd1021 0xcb429084398c06 0x7cc0e281f10e7e)))) (q (q (q (w 0xfbc21083990736 0xde420f83f50586 0x2140ee84f7078e 0xdfc04c8606810b) (w 0xfd404281dd9096 0xe641cd81f2810b 0xe6e139826286ff 0x9cc05e885100d5)) (q (w 0x189c119869b06f2 0xf1c27b8085044a 0x1f5c21c40bd848a 0x2f41fa869b03e2) (w 0x107c1bc80850466 0x98a05ec4f7078e 0xf942fb44218196 0x51c19187268873))) (q (q (w 0x8cc34d8379017a 0x13dc1e3841f044a 0x42409781dd010a 0x1912042c59b07ea) (w 0x80c32440bd87be 0x13dc1e38245017a 0x4261f285e0817b 0x166c042863d017a)) (q (w 0xa340f6408584a2 0x1d1205ec2cd0232 0x1e7c0f6412f8082 0xa420eec2cd0232) (w 0x72414841e783ce 0x8dc113806a8407 0x111426c8512844f 0x3c41494251885a)))))))) (q (q (q (q (q (q (q (w 0x7240298015051b 0xc8e16681ef03ee 0x5c1bcc3910101 0x3c423f80bb0712) (w 0x46c08c81ed01ea 0x79a0eec2cd03ba 0xffc42141e7859a 0x2661ff8098883f)) (q (w 0x1aaa21dc42907a9 0x159635086691066 0x11dc334459b87be 0x16fe213851088ef) (w 0x46400f80f10175 0x13405e85c38236 0xc8c0f381dc817b 0xe2407a828e83bb))) (q (q (w 0x7742e1805503c6 0x17a20eec2cd0ad6 0x79e2cd81e387ca 0x1dca147c51d0ec1) (w 0xbdc341432380f6 0x204415486668b37 0x16b42b345c387f2 0x187e144855d0be7)) (q (w 0x170c33c85210885 0x23404e80fd07e2 0x13440583130232 0x166c16c806300c2) (w 0x170e1f186868627 0x79c04283131071 0xcb4423883e8627 0xc4e0f382d90626)))) (q (q (q (w 0x170c154876f1021 0xcc427b852b025e 0x214405808d05fa 0x9cc193842305e2) (w 0x4be0f3831305b2 0x11822e1c03f0f55 0x7b40b2871908aa 0x4bc29484ab0fb2)) (q (w 0xe0c39c801509aa 0x29c07e837b070e 0x1344058119013a 0xbc417c82fb0846) (w 0x9cc198832705fa 0xb6404284f70626 0xbf4373412f83ce 0x4bc3398273064e))) (q (q (w 0x7ba097c1e705b2 0x211c33c41ef890a 0xb6405e82f48627 0x115601c81b4817b) (w 0x20da26ac1d703d9 0x211c1964627825e 0x2141e38245017a 0x189c09781e705b2)) (q (w 0x1340728118817b 0x159c17487930512 0x157429085ad065a 0x25c15487f90d06) (w 0x189c05e85e50cce 0x4bc0f382d9010a 0x1ec408d40bd8ce6 0x77400880090176))))) (q (q (q (q (w 0x2141e3824505e2 0x2f409781e705b2 0x79c16c87ac83bb 0xe1c26a4567817a) (w 0x2ec07e8007003e 0x13408c811b010e 0xb6417c82fb0846 0xcb4290882889ab)) (q (w 0x9140ee856709aa 0x79c16c8085078e 0x1452097c0bd025e 0xeac1d486e705fa) (w 0x2f60f380bd025e 0xdb2097c41f0c09 0x2f409741dd86aa 0x9cc1788326825f))) (q (q (w 0xdb60f382c3025e 0xf9441b85210c05 0xdb409782f1065a 0x166a097c1e70586) (w 0x26430541e785e2 0x10a422140999096 0x1b6a26ac52106db 0x147c19743db87b6)) (q (w 0xef4035456785fa 0x2f409780988b37 0x2f608385508133 0xd5a097c33706b1) (w 0xeac2644357866e 0x131e1d584c686b3 0x10ca1a8c33506a1 0x20bc37444338752)))) (q (q (q (w 0x69e01681a68993 0x332067c02b019d 0xe941e140cd8056 0xe961d283c48787) (w 0x1eea022c0290089 0xc1c28a43c58756 0xebe1d083ae8aa3 0xd1201ac0250069)) (q (w 0xe8c25943458666 0x65e01381968747 0xb3a1adc33706b5 0xbc440b42cf8936) (w 0x16b613e85c28967 0x2072273c82109cd 0xb3440645c384ea 0xe861d085328c4f))) (q (q (w 0x172000c5390001 0x16542c9405d8a96 0x14e62ba855a8a67 0x22a5c5990aa9) (w 0xcd400a40018b02 0xcde19b8014866b 0x521c1c3830029 0x18fc00a45558d5a)) (q (w 0x15d631180148ab7 0x522c0c6c10029 0x1aec00a45938d72 0x166635980148b2b) (w 0x52311c64f0029 0x19b400a463f8d2e 0x17b62f680148c9f 0x52336c6bd0029)))))) (q (q (q (q (q (w 0x441c440158d6e 0x2600483888023 0x4ba009c0130711 0xe9c1ab412f874e) (w 0xcde017833686af 0x15521adc3a706b5 0x16dc2ad43898b8e 0x156e2da85748aab)) (q (w 0x164a2bac5db0b01 0x175c2ca45818baa 0x16562e785988b27 0x188a2ccc5cb0d5d) (w 0x170431f45b78b72 0x171e2de864e8b83 0x19b22d8c5b10bd9 0x174c00a45cb8bb2))) (q (q (w 0xc161668304802b 0xfba162c51f0589 0x47c1d043ef859a 0x4c00481908743) (w 0x7cc0f68497093e 0x173e0088598893f 0x8cc17a87f300d5 0x2022e9c2c3044a)) (q (w 0xc1c14845d58072 0x1c640d185748baf 0x188e07a84b28bdb 0x18fe1f483e70bdd) (w 0x18fc2fc83eb0d91 0x193e1f586d28c7f 0xfac2f2466d8c06 0x1c8437b46978cde)))) (q (q (q (w 0x541f485b08d5b 0x1ace1f4870a8d5f 0x1ade33c83e90bc9 0x9cc193881b0fe1) (w 0x1c9a193c2f10586 0x110235cc2310446 0x120a284c4490a12 0x1340f646bb8982)) (q (w 0x22406746bd859a 0x130422f46c1824a 0x90603082408db7 0xda22e7c0130b9d) (w 0x85c3ee472186aa 0x4400485b68e4f 0xcc0d845b78026 0xb6c25185048e8b))) (q (q (w 0x1d86276827e8e9f 0x190a3b7c33d08a1 0xf4a3b9c6f902de 0x20aa219c0cb0866) (w 0x5bc227479f8ce6 0x16de32a85b68f4f 0x6c2219c43307ad 0x1d9c18b46558ab2)) (q (w 0xcac17d87f08f57 0x12c428747ad8662 0x242e747b185d2 0x1d9e3b382488b9f) (w 0x2ea028c0510e71 0x152c0cb4087810e 0x152e17d87c4832f 0x95a3d6c2db0f59))))) (q (q (q (q (w 0xbac18b47bb8316 0x112c26742eb8422 0x84c0fc81fb0356 0x180c28c88368427) (w 0xa8409c83188897 0x112e1f2844a8fab 0x1f5e27684e90cb9 0x180c41b836d0871)) (q (w 0x195a225c44b07ca 0xfa437547d98eb2 0x173a3f9c5190fbb 0x1fcc37a45cf8dae) (w 0x200c06a831c8daf 0x158c2af85410ada 0x5c410f87b5053a 0x110c21486e881ab))) (q (q (w 0x1fce37a83e90dd6 0x112c2fa86d70bea 0x2400885ca8897 0x1c4236bc6e30026) (w 0xbf413146e389e2 0x202e17e82609007 0xf94379480d84d6 0x1ee2225c44b0c02)) (q (w 0x9443e2481788de 0x152c1954251865a 0x1e822a5c26b0662 0x13c4376481b85fa) (w 0x11041d687f70912 0x14b41f286e90852 0xc5410f82a30a5e 0x19ea40ec4cb09ee)))) (q (q (q (w 0x148437a482184d6 0x1a74414c3e90dd6 0x20b61f586c49057 0x112c40e83e51055) (w 0x14a428f870a903b 0x1bac28e86f49057 0xf94419c6f107d2 0xaa4326481d903a)) (q (w 0xec42e7483d8546 0x11ac22087d10db6 0x1bb4377842906aa 0x13dc26580d50a5a) (w 0xfac36283e90dd6 0x20a4419869d0dd2 0x112c40e83e50cae 0xec621483d281ab))) (q (q (w 0x10e42f786030f12 0x112e2fa83e3106e 0x68c23040d581aa 0x179c1f286888f13) (w 0x13c438140d581aa 0x47608e8288903b 0x1d2a414c4b70a19 0x28c2cc474b855a)) (q (w 0x47418c40a38166 0xf943f9411d85da 0x153a06ac44b01aa 0xd5437b42ed8466) (w 0xba4289444b8d92 0xcd41a480108a9f 0x1f441b384b50036 0xd540d1845f06de))))))) (q (q (q (q (q (q (w 0x1b4c38083bb0b16 0x1c6434185db0dce 0xec61aa83b08fe7 0x1e0a3a8c21f0ea1) (w 0x12443d348338192 0x1cee39d82489087 0x211e244817109f6 0x212e27d87530999)) (q (w 0x213639785a909f5 0xcb2428c8430922 0x133a429c23505b2 0x1d5428047538ea6) (w 0x8dc1dc87da90af 0x1f6e1378264846f 0x98413181a50f9d 0x110a3e7c2730846))) (q (q (w 0x166a42cc401084e 0x166e2218449085a 0x8aa3bcc1710ef1 0x5940e9422b847a) (w 0xa3410185ca90b7 0x816102885a8b97 0x123418d85a309f5 0x87c3a2431b8436)) (q (w 0x1de604b877890b7 0xcc20c8c1b30321 0x122c26741b38472 0x217e3f8832890bb) (w 0x13f2430c2b7062d 0x11fc0eb486387ea 0x60c02981f703da 0x87c0b881aa83af)))) (q (q (q (w 0x5c4426845290cb 0x1de619e8778909b 0x217a3fac7f50a01 0x217e0a7813f0846) (w 0xf3a433c12104c5 0x4b428748698156 0x1432435c4bb0a1a 0x1a1a436c4290a3a)) (q (w 0xfa41f385e70f6e 0x1a1c1f585e690df 0xf4c1ea8355018e 0x1a2c437868d0852) (w 0x21be34886950cce 0xcac19488670789 0x21ac3e1487185fa 0x4fc03547c38eb6))) (q (q (w 0x21d625a87b890e7 0x21b2439c14f10e5 0x145c3c248778976 0x199c418869490f3) (w 0x9d4130487b8d16 0x9d43c3487d833e 0x14c42bb83448f0f 0x1f1417f87c2868b)) (q (w 0x2042298c86b0f0a 0x15de1fd82bd0126 0x108c03580c304cd 0x8a613e82390452) (w 0x99e28f82fd0651 0x1e1631d816d0c39 0x1f0e103820902cd 0xc5a2bec61f0af9))))) (q (q (q (q (w 0xcdc231461f843e 0x1aa20bdc18902f6 0x6ea0c4c2bd0562 0x13f20ddc1b700ee) (w 0x5c070481187f2 0x68c132487f81ba 0xddc0e1805c9103 0x33609280cc8387)) (q (w 0x12fa092c2df04ad 0xbc419444bf85fe 0x1a7410d86409107 0x1a7c10d8642910b) (w 0xe5e1cb8352910f 0x982066c0890199 0x9920cec19d061a 0x190a444c02b005a))) (q (q (w 0x21ca445c60f05b2 0x2236198832905fe 0x982447c3070a1d 0x1412095c2650256) (w 0xd5a16ec2dd0836 0x22243ab4357805e 0x224623684628eaf 0x67c3b4c4730ed1)) (q (w 0x11560c184549127 0x74a44ac19f1121 0xda20e9c29705e6 0x41407c43d187a2) (w 0x7941498081073e 0x8400c81e103b6 0x14120f0c049000a 0x213244bc2e30936)))) (q (q (q (w 0x442ba484d8912 0x114244cc6e70026 0x4a0bac33f02ea 0xa5a228c4010816) (w 0x4143c6489b839a 0x15662ac82488f1b 0x226244ec21f0355 0x4ba44cc6e70012)) (q (w 0xbc1ad412f805e 0x1d3e292874e86b7 0x21d2051c0b70145 0x17b4341487588de) (w 0xbb616c82ec8bdb 0x115225fc51f097d 0xc3c43344558462 0x5ee236817a913f))) (q (q (w 0x172a3b8c8890ee1 0x145c29845cb859a 0x75e00381d68a63 0x166a199c3330689) (w 0xb6442f43458eba 0x1d76159884c8b37 0xc6a128c52904a1 0xfc06c431b856e)) (q (w 0x3d41f9484d84fa 0x129424b86d690bf 0x228e16682929143 0x4f2407c177101d) (w 0x1340f9413d8a8e 0x229621483808a8f 0xcac10080770ac1 0x1e7a2b0c0290662)))))) (q (q (q (q (q (w 0xb7420481f3039a 0x128c11a874f00a6 0x12543cf48a78a4a 0x74c14948a98812) (w 0x128424a879f01ea 0x22ae162868283a7 0x1e32456c5bd0ce6 0x74c28288ad029e)) (q (w 0x1c2de8673114e 0x49c07e41d38a4a 0x7c439811510a6 0x14c0f981f7038e) (w 0x13b432587a5046a 0x141416e84090f3e 0x149400285bd0ce6 0x192a16ec29b03a6))) (q (q (w 0xb7425187a509da 0x46a0e9c29b03a6 0x7b2023c14f008e 0x21434042dd838a) (w 0x19d40fb84a30f1b 0x2cc05a801f0c96 0x2ce11a810f062a 0x19d4453c3e50bc9)) (q (w 0x58c2e3809d014a 0x8d408781f303ee 0xc5404240a58166 0x2a41f085e48167) (w 0x128c34080b30c96 0x101433c84070cea 0x2ce1cc84970f3e 0x292087c53f049d)))) (q (q (q (w 0xe6445440a58166 0x58e04286748167 0x93e20b84070f3d 0x12d433e44a382c6) (w 0x106c059879f0906 0x12d618a878d0812 0xaec2488173021d 0x14fe277867a821f)) (q (w 0x1a0414b8667021e 0xfd425a86750832 0x29431d8107011a 0x21b433b41078c96) (w 0x1074341810f896e 0x19e23c6c387096b 0x19d420283e187c2 0x41c05485e5016e))) (q (q (w 0x1e363c6879e9153 0x22a43c6841307c1 0x2a433a85e509da 0xcb2083c107016e) (w 0x7560ea81fd040e 0x11fc240859d0839 0xb140ea837d070e 0x104c3cf41d58a3e)) (q (w 0xf340ea41fd880a 0x1a0c33985bd09ee 0x296083810b014a 0x19e4083c3df0ce9) (w 0x29434084150832 0x1cac3e581f6814b 0xa14007856903a2 0x1cc08a80e501fa))))) (q (q (q (q (w 0x1e4c3e2866709c6 0x704174812d05ee 0x1434241850f10e6 0x16f433984b7097e) (w 0x2cc29280a50d06 0x106c3cf84ed0c96 0xf0a052c6810812 0x3f627184e108f2)) (q (w 0x160c176819109c1 0x1e940e587930f8a 0xb14241850f025a 0x1a0c25b84bf0a1a) (w 0x2940e985bd0ce6 0x1e7c276864b09d2 0x149420d80b30812 0x12fc34140a58d02))) (q (q (w 0x2940a588a68167 0x29634084190cea 0x128a085c53709f1 0xa520c8c0a5062a) (w 0x14fa0e7c2f5039e 0x5a40f6863b02e6 0x11fc07e878483a3 0xdf412481d1038e)) (q (w 0xaa42d585430972 0x10740e786670ffa 0xfd40c8837d070e 0x414086814f09ee) (w 0x21cc09f87c502a6 0x20ec05285bd0ce6 0x7342a382f481fb 0x18ec11a8853092e)))) (q (q (q (w 0x19cc15482bb0cce 0xf9c337410d8b7a 0x12dc27183bf029f 0x19e4127823f0d06) (w 0x1a0a0c8c83b081e 0x20ec07e832d0602 0x1874283863a838f 0xfd40e3823b046a)) (q (w 0x150c3a141c7814a 0x140431d867b0b56 0x64424284970926 0x16f433981c700d6) (w 0x20ec127810d07ea 0x58a086c0a501fa 0x1a0a0b1c0a5062a 0x434116832d05fe))) (q (q (w 0x3f607e883b02c6 0xcc4195823f0f25 0x43413c86b6821b 0x192c2de86730d06) (w 0x21ca07ec40f01fa 0x19cc07e80b38166 0x1f1207ec83b0b7a 0x147c446810d027e)) (q (w 0x10c425d8512821b 0x1f1418f86770cfa 0x58e28f85bd0ce6 0x213c20e83ed0a19) (w 0x12ec33e419189ee 0x4340b18191038f 0x16f433986830a3e 0x7f2052c0fd014a))))))))) (q (q (q (q (q (q (q (q (w 0x29634180a5021e 0x3f628f84b70a25 0x1a0a087c4950a09 0x3bc093879f01fa) (w 0x3be05281170252 0x3f641d88390659 0x16f433980ef0f8a 0xc8410684e281df)) (q (w 0x58c41d832c82c7 0x16f433987c500d6 0x1a0c0e3851282c7 0x58c09481271076) (w 0x3bc1c9839d022e 0x1a0a077c0a50236 0x19cc0778129821a 0x19cc09440ef8b7a))) (q (q (w 0x94434141638b7a 0x2dc05480d48323 0x9fa0e7c61d014a 0x73c33c81070156) (w 0x22b441d832d0476 0x19cc0c880ef02c6 0x19cc41c80a50b7a 0x14c442440ef8b7a)) (q (w 0x13ac33a86830cfa 0x113a0b1c5bd0ce6 0x1a0431d81918922 0x74623484c2839f) (w 0x74e24984b709c5 0x1214271850b07e5 0x74e0e9879f09f6 0x74c33d8173039d)))) (q (q (q (w 0x39408c804f00e6 0x17cc39785a70512 0x1fe42ae85630e56 0xb14196866705d2) (w 0x2942de86730a3e 0xaec04680ef047e 0x1a0c0b186810c76 0x19cc09482550c96)) (q (w 0x71c28641638b7a 0x294087879f07e2 0x19f2087c6830a3e 0x15f40b9867b03a2) (w 0x5ce31d82ab0a3e 0x9dc30e84f301a9 0x3940b9864b04f2 0x8fc19682e9021a))) (q (q (w 0x199c027810f0d02 0x45c33985bd058a 0x2940b1811b00e6 0x13e341851f01de) (w 0x13408d80b701a9 0xe5434140d58c3a 0x19cc190812701aa 0x9e402780a50b7a)) (q (w 0x20ec42940d584ee 0x20e2086c04f01df 0x43406a8119009a 0x13c05285bd0ce6) (w 0x3562de86730252 0xa2c0e0874d03e5 0x17cc11a811901ca 0x43639585a70aba))))) (q (q (q (q (w 0x1fe4086804d01f9 0x8d42de8673011a 0x1a0406a864b0552 0x199c052804f0e9e) (w 0x13ec0b481ee81fb 0x81c39585a10492 0xa2403585690be6 0x39415482e9024e)) (q (w 0x8d42de867301de 0x1d3c34080d50c96 0x13c08d804d0cce 0x22ac05280fd022e) (w 0x2ca027c5bd0ce6 0x13e02785bd0ce6 0xa42052c2f30529 0x35634180b385ee))) (q (q (w 0x39616680f50f35 0x188424487e90e89 0x17a434c86a90d46 0x122422940ef8d4e) (w 0x1974159824681fb 0x4362af85a501fa 0x216c328875d0d95 0x91a086c10d0aae)) (q (w 0x1b3c15980330caa 0x17fa019c10d0cc2 0xcc2f185fb0eba 0x3f439882468067) (w 0x186c31786330566 0x129c00940338066 0x7cc252849e81fb 0x12a424d8012821b)))) (q (q (q (w 0x1f0c093806a821f 0xb340bb86bd052e 0x120a094c1c9001a 0xc443e1820d03d6) (w 0x1e8c14b8127060a 0x154026801305ea 0x72400680e5059a 0x3f624c80fc82c7)) (q (w 0x5ce0e482cd052d 0x706316821f0e0d 0x39411381290219 0xa5c0938163001a) (w 0x4a60e482cd0522 0x36c071825b0d81 0xc8c100806b00ee 0x1d9c18b41c7824e))) (q (q (w 0x3f40fa41cf8566 0x103c22040fd82fe 0x1c64183867c82ff 0x197c0b8870c83a3) (w 0xb340e8820283a7 0x18dc2eb861c83a3 0x203a0eac2cd0392 0x58c10141eb8336)) (q (w 0xacc3344163859a 0x7f6166820283df 0x5c40d581930aad 0x83c242864b0cf6) (w 0x5840d181ed03ea 0x3940e480fd032a 0x58c0ea84f3059a 0x1a020b0c1d103d6)))))) (q (q (q (q (q (w 0x175c38f419389d6 0x72427582cd0326 0x10cc1aa863e845b 0xc4429687570892) (w 0xcc07742478506 0x4c1cf8339068e 0x2ac05e82470d76 0x59c0b4800f011a)) (q (w 0x73c3324033824e 0x1aec00940ef8d56 0xcc08d841701de 0xce0b3816905d2) (w 0x3be159853d0c3d 0x89c03f80330459 0x8040b9812700d6 0x83c2e981e90646))) (q (q (w 0xb3400680e501fa 0x7ac0b184eb09e6 0x7440b0816703fa 0xbc434140338392) (w 0x3bc35540b38166 0x3bc33441278e26 0x2cc09385d70cf6 0xcc0f9848505d2)) (q (w 0x7f40b0816702d2 0xb340e480e501fa 0x7440f5816303aa 0x19942eb864a8167) (w 0xb340e484f30166 0x1c742eb867e8167 0xcc08680b301df 0x58c0e881eb09e6)))) (q (q (q (w 0xce16680e50392 0xcc38f85d70d01 0xce16681c909d6 0x7cc059c10f0e3d) (w 0x7240b185d3021b 0x49e166800d01ca 0x7240b180b303e9 0x1c02059c2cd01ca)) (q (w 0xe7c05d83510fbe 0x1c007841b0236 0xf8c39086d2801f 0x4c24183590e02) (w 0x1dc03f800f06a6 0xa4419182010486 0x5dc09384cb0e3e 0x3f4059817d03d2))) (q (q (w 0x1c07281c902c6 0x1bd401982cd001a 0x7240b1810d0066 0x1422007c2cd01ca) (w 0x19d41ef8679082a 0x43c0f9832300fe 0x175c01980e50d02 0xb3414887a302c6)) (q (w 0x3e006800f0392 0x7d40be812901dd 0x3c0e48163059a 0x43c450871a8167) (w 0x3e072800f0166 0x13d2059c2b3108d 0xb3406a40bb81fa 0xbc410140d58392))))) (q (q (q (q (w 0x2ea06ac2cd01aa 0x58c00784f70066 0x7240d1816702fa 0x187405dc2cd01ca) (w 0x91409440ef83d6 0x35405d8668821b 0x49e2d384fa821f 0xacc094c4890b0a)) (q (w 0x434087867f0cf6 0x58c07e800f0176 0x43616681c901ca 0x3bc08681710cf5) (w 0x3940e4816301fa 0x1a0a077c0bb059a 0x2f4284410d8176 0x19bc1e887bc817b))) (q (q (w 0xa041f180db038e 0xf7c33c80bd04ae 0x7b403d807700fe 0x7ac33a864b02fa) (w 0xe5c07780bb01aa 0x3940b180fd0066 0x1e8c1858297000e 0x340e482cd0522)) (q (w 0x58c0be81f5021a 0xc72019c2cd0392 0xcc0e840bd8ece 0x74405d80ef0c96) (w 0x2ee2d188608067 0x172072c25d08cd 0x141201ac0350a8a 0x99202ec41505a2)))) (q (q (q (w 0xadc42840fd817e 0x43e24684fa821b 0x5861d383a907b5 0x58437080e50a29) (w 0xe9c1d483ab0dce 0x101c36b40e58ce6 0x5863798615082e 0xd9a0b1c5590361)) (q (w 0x1e9a0b9c46f0776 0x1ccc12641c78916 0x58a0e7c1710912 0x7460b682a50432) (w 0x75603c807f0379 0x6e400d8017079d 0xf04224401b8306 0x7d6402871e83d3))) (q (q (w 0x62430a82b30c11 0x1aa415d863c8313 0x7c08d41fd8c8e 0x15602a81ed06fe) (w 0x8060b88489089d 0x8b632482bb0e3d 0x1a920f7c1ef0d01 0x502121c7170566)) (q (w 0x394035414181ca 0x91e072830480d7 0x1d22128c0e50e7d 0x3943e2427f81ca) (w 0xa1607286268503 0x89a145c0e50ee1 0x3942e1422781ca 0xa5e0728792852b))))))) (q (q (q (q (q (q (w 0x108a152c0e51045 0x39419342c581ca 0x4e072801285e7 0x1ae217ac0e50ba5) (w 0x3943f8430581ca 0x4607280108623 0x1eb2004c0e50011 0x3942a5432181ca)) (q (w 0x8ae072822a8647 0x21ca193c0e50f9d 0x3942cd432d81ca 0x8a6072822886a3) (w 0x1142007c0e5001d 0x3943b6435381ca 0xdfe072856086b3 0xca077c0e501dd))) (q (q (w 0x12ec230403381ca 0xe56118824681cb 0xe5e38584150c2d 0xf5a1cec8710ef9) (w 0x2262017c02b005e 0xd5443a8173068e 0x211c277871282e7 0x1c7c0fa81730e3a)) (q (w 0x1c641aa87d109d6 0xf9437a439f8e02 0x1acc336839f074f 0xf3a1cfc0d10c6e) (w 0x11bc3e4434d869a 0xeae23788088753 0x12ec1f588170d91 0x1bdc15988470e0e)))) (q (q (q (w 0xfa438487030e0a 0xefe27784eb073e 0xefe1df83e90d41 0xefc1e1c3e90c59) (w 0xf360ca8864877f 0xefc1f483e50dd5 0x12ec23784de877f 0xf6e27586e887a3)) (q (w 0xf8628c851d0e35 0x1c52203c4ef0dd1 0x1f82211c6fd0762 0xf4437c848502e2) (w 0xeec28e86fb080e 0x242ca44338846 0xf4421384a10022 0xeec3c487d30a1a))) (q (q (w 0x1bec37e846f0976 0xf861f086ff0cee 0x1bec37e83bb07a1 0x1c5c1d886fe88a3) (w 0xec427586ee88a7 0xf6e1f2845307b6 0xf6c36284eb0da1 0x1be21edc3eb07ca)) (q (w 0x1ba421984ef0166 0x13bc38644338566 0x114e05983b10dde 0x1d6c305840f0ddd) (w 0xc74125820f0126 0x13f42d585730a86 0x10fc22383f50262 0x114c211851d0776))))) (q (q (q (q (w 0xacc1f284330852 0x108e1cf83bf07b6 0x10ce05984ef0d95 0x1b3421988770d9d) (w 0xf6c21186c50d8e 0xfac1f283bf073e 0x1a7c1d8869887b7 0xe7c1f583db0d4a)) (q (w 0xfac31243db877e 0x18ac21483d30f16 0xe7e1ed83bf073e 0x1f1a1dfc4c10ef9) (w 0xfa438443db8a3e 0x1304233442389d6 0x19dc1ed86fc8867 0xfd41a686ae88a7))) (q (q (w 0x13e414680d50d92 0x169c346864507d6 0xa6c15482bb011a 0x122442381cf0ebe) (w 0xbf41ed87070402 0xfa438286790e06 0x108c359839f01a2 0xaf4423434d89de)) (q (w 0xfa4308870308ff 0x19e41ed87068907 0x120c359839f07d2 0x120e21184ef069a) (w 0x120c38285770c25 0xd363ee8423069a 0x4400480130029 0x121416d85048847)))) (q (q (q (w 0xd361f2834c8907 0x165224ac4e90e3d 0x127e00480110026 0x1bfa250c2fd0ce9) (w 0x127a251c6811036 0xbf43be85bf0982 0x12de29086770df6 0x125429084e90945)) (q (w 0x1c7c27583a6892b 0x113c24186428973 0x9342b1872f038e 0x104427586e9012e) (w 0x1be425b845302e2 0x111a241c5210df6 0x944035866f077a 0x19ec33a85bd0ef2))) (q (q (w 0x1e8417e830105fe 0x1484241842909d6 0x125425c85210946 0xe9a241c34d073e) (w 0x694035449589de 0x1a52251c58b077a 0x13dc154822d0ad6 0x12de2058794845b)) (q (w 0x12e629087a1080d 0x12e417e84ef0ce9 0xe7c1a6849507ca 0xce411687ae892b) (w 0x23404983cf0c2e 0x1c7443a866c845b 0x1c64068822d039e 0x1b4a116c70102e2)))))) (q (q (q (q (q (w 0x2341e783eb068e 0xd1e294871d039e 0x73c38e81730cd9 0x1c0438c80d102e7) (w 0xe340a984488973 0x23404983cf0c2e 0xd1e44c83470972 0xd1c3e883550cd9)) (q (w 0x1c0438c80d1045a 0x1c7429481e8845b 0x9242b1872f0402 0xb1434a815b0552) (w 0x1a0c2ed822d05e2 0x24c0b941e982e2 0x7a420784010c2e 0x1c643898701074e))) (q (q (w 0x120c1a6839f01a2 0x73c2294173892a 0xfac36341cf8df6 0x24c3078153096e) (w 0x1be41df849f039e 0x14842df86770df6 0x8b629087a103d3 0x1be43748097039d)) (q (w 0x1254241822d0f42 0xe7c1a681730a42 0x10a41288442812f 0xbf417f86770b7a) (w 0xd340b98521012e 0x7a43744097873e 0x4419b83d2839f 0x7a620583530012)))) (q (q (q (w 0x21429087a1039d 0x130428641cf862a 0x10a420081e983d2 0xbf433b867d0cea) (w 0x148404b8085039e 0xd34241849502e6 0x11a04bc39f062a 0xf0a023c0b5082e)) (q (w 0x14843d040b5812e 0x18ac30e82fd016a 0x25e1cf80970c6e 0xa4a05ac0cd04d1) (w 0x1a2c18380b505a2 0x2d6158829d0c1e 0x108a066c30704d1 0x67c05a417381ea))) (q (q (w 0x2d633b86fb0dfe 0x18fa0e7c0d10d59 0x25c068822d9126 0x73e06886b7039e) (w 0x73e0e783e90e09 0x67c17e827104c1 0x2d434f42518cee 0x1a141538608816b)) (q (w 0x102420d879e854f 0x1a7415986f285a3 0xd3614e8692868f 0xd4e37f82a90d15) (w 0x1bba1cfc51b0739 0xedc44c43a787ca 0x15d40c185d5059e 0x13408c80f501e2))))) (q (q (q (q (w 0x7ac12381510462 0x185c1cb86490d2a 0x1aac15882af053a 0x7ae14d84350bb6) (w 0x46c08c81d7010d 0xedc03f8073095a 0x50428284e9088a 0xa74303407f882a)) (q (w 0xa92043c2a70562 0xc34183851900fe 0x130425d80871026 0x13ac3d0850d060e) (w 0x7ac28c80b50852 0x25c068824509ee 0x2d203fc29b039e 0x6e2043c69f0566))) (q (q (w 0x6c03c833702ee 0x1ac0a0823102fe 0x6e20784c508b2 0x5fc19b80790f39) (w 0x96c0a0823108aa 0x6c28a830d054a 0x67c1ea80c90196 0x6e017842907a6)) (q (w 0x3d404083b70dad 0xa4c02980390462 0xa7434985cb048e 0x7f40c4829b0d52) (w 0x2641ca86848073 0x50401c883d0566 0x91428a84c1098a 0x7f400d83470852)))) (q (q (q (w 0xd34354401b8312 0x20f415986848073 0x6a01cc2450072 0x21c01c830703e2) (w 0x25c068807f03ea 0x217c3cf401b839e 0x130420a805d0952 0x1434302863b0cce)) (q (w 0x10a415882af053a 0x34428c80870cd2 0x6c34181cf012e 0x1e8200dc01b03de) (w 0x1464348807f860e 0x73c3528243053a 0x19f400d87190df6 0x224c327401b8036))) (q (q (w 0x1ba2043c701012e 0x13a437c40b587ca 0x6e61f5869882ff 0x1da40ebc3e51059) (w 0x67c27581eb816a 0xd6c2304243812e 0x1ffc305425b88ce 0x113404680930672)) (q (w 0x169c2a1875f0496 0x1bf43f784890b56 0x1bfc37c825b0976 0x1b42153c1cf012e) (w 0x25c44982cf87d6 0xd6e1f586ca869b 0x90c27782a71126 0x21c00d8097033e)))))))) (q (q (q (q (q (q (q (w 0xc64069824a872b 0x1fbc2d585730a86 0x1454174834d072a 0x13bc15381cf0852) (w 0x90c0438097033e 0xfac36740d38036 0x73c43680d3069b 0x90c27782a71126)) (q (w 0x25c043801b033e 0x5ac1c5833281a7 0x9242268095011e 0x17142a1875f0496) (w 0xfac2d585a71096 0xd6c1a687ef0912 0x34c25884bb059e 0x67c00d82a71126))) (q (q (w 0xf1c0438243012e 0x224c0dc408789de 0x21e04b80870d3e 0x7aa047c4390dd1) (w 0x21e0438097033e 0x1a5a04ac8770cfd 0x34e21483d306aa 0x1a0c06881cf0cee)) (q (w 0x14642864087810e 0x7ae1f286748373 0x90e04384ef074d 0x24c19c87ff0c25) (w 0x1d7c125844d011a 0x12242d585a70a86 0x1c3400d87150fde 0x73c27587170486)))) (q (q (q (w 0x1004273401b810e 0x11e41dd822b087e 0x4bc065801b0a3a 0x25c1e9802f07aa) (w 0x73c38c86fb0852 0x21c1d380870cfa 0x1c04449866c8037 0x25c06886830e32)) (q (w 0x10a43e080d2805f 0x73c29080d104a2 0x21e04b801b005e 0x21c37d881b0cf9) (w 0x73c00d802f0a42 0xbe3c785e88037 0x2f2043c2751029 0x17ea049c2b10272))) (q (q (w 0x180401785ff108e 0x13ea04bc01b0bbe 0x10403540d38ea6 0x694061806a839f) (w 0x2224152826104c6 0x222415282948487 0x1ac152842084a3 0xa9e0d18462852b)) (q (w 0x1b408f82130069 0x150400d80bd0c3e 0x1cac2b785630a66 0x87c0b187af0492) (w 0x84e20c8868806b 0x70a128c27504a1 0x3a407580e70a6a 0x1632073c289050e))))) (q (q (q (q (w 0x1aea000c3a30002 0x1d5440340e9839a 0xfc03540eb8272 0x70e06e80e3018a) (w 0x1432167c0110b61 0x1e041004333885e 0x5540a1806a8403 0x104105806a869b)) (q (w 0x106235858b0f72 0x8a2105c731038d 0x1f7c3014229833e 0x1b4a1adc7010036) (w 0xf8c37a438b87ce 0xd6c369839589de 0xf8c3ef86d286b7 0x2cc38f84eb0dea))) (q (q (w 0x1aac1ad8713072f 0xd6e00d86030e02 0x18da1d1c2751031 0x1a0c06383a306b6) (w 0xd6e00d86030e02 0x1bd21d3c0870c6d 0x92c27e83cb09de 0x187c2b6855f0a6e)) (q (w 0x1aac27481f50e3e 0x1c0434180c7074e 0xd6c174801b0c06 0x180c1cb870086b7) (w 0xd6c1d387130036 0x180c3808683018e 0x1bd21adc6ab0036 0x1fca1cbc4ef07be)))) (q (q (q (w 0x11a41cb870b072a 0x21a21adc35b0e3a 0x1e0c369439587ea 0x13ac37a83e30e02) (w 0x180c3808683018e 0x8440cb43978036 0xfdc0b181ad06ee 0x15d430b836102ba)) (q (w 0x28405780ab0da6 0xf2437a83cf0f6e 0x123c24384fd07ea 0x1cac39985410b4e) (w 0x1ebc12483390ac6 0x5c41cb81f50e3e 0x1afc00d86030d06 0x1c4c35587010dca))) (q (q (w 0x31c043416386b6 0x65c0b18636832f 0x1c0400d86030d06 0xf5c1aa838a832f) (w 0x1c0434180c70e16 0x9920fac01b0c06 0x1a0c06380a10bda 0x149c19042118e02)) (q (w 0x9cc17d84208643 0xc8404c871e86b7 0xc542ed81d10c92 0x38401887910d2a) (w 0x21fc06e82110dea 0x1a0c1398701018e 0x1c7a0e8c01b0c06 0x1c7427487cd010a)))))) (q (q (q (q (q (w 0x11403b807903a2 0x38418a85db0082 0xd6c0d482110dea 0x9cc43f80dd03ea) (w 0x180c3808197018e 0x73a020c6830036 0x1dbc0ca86d30eea 0x158c2a0872f035a)) (q (w 0x1043898171049a 0x38401885db06b6 0x37410886f5011a 0x9cc38080c710fe) (w 0x6c3018683032e 0xe8c01f82c48083 0x176c07080410c6e 0x65c1398701018e))) (q (q (w 0x106341801b0c06 0x9cc1a681a50ee9 0x31c0208163008b 0x6c30185db0e02) (w 0x1c0406383a70d06 0x10600d86830c06 0x13bc03cc8370be9 0x17d20cbc01b02c7)) (q (w 0x65a0e8c01b09de 0x6c2fb80410876 0x1ac01d85b083eb 0x128c0d281a306de) (w 0xac1aa846b0b16 0x17ba108c0cb0192 0x7d4108824d87c6 0x65c00d85e50bee)))) (q (q (q (w 0x13ac04b419783a2 0x18fa0e8c1a90996 0x1040e885ff0752 0x74600d81970bee) (w 0x21e413083cd0bfd 0x1ed401785e7060e 0x1042a185390492 0x6a412282830bd2)) (q (w 0x1e20fac01b0bca 0x17ba0e8c01b03a2 0x7d42c4876f0f7a 0x65c2fd81a910aa) (w 0x17dc02081d10852 0x21dc04b41f58036 0x7440fa85f509d6 0x10400d85f7032e))) (q (q (w 0xf9c36240978352 0x19d437587b7032f 0x74604b840709de 0x29c01b814901b5) (w 0xc1c2e58037848e 0xe40c481fd0bb2 0x25c3db855283eb 0x74441f81d1105e)) (q (w 0xc1c0f8828483a3 0x1a2c05584190423 0xabc14e860f0c86 0x21e437e42838562) (w 0x24c18c821f05d2 0x15bc109860f0272 0x9243d7872b0672 0x5c433b80410506))))) (q (q (q (q (w 0x13f41ca860e8127 0x1cac19c85a7100e 0x1bfc15982490f5e 0x13240b886f70126) (w 0x24e0e880970df2 0x1edc1f384eb0d89 0x13ac3754213812e 0x84c0c986748507)) (q (w 0x64e27b80930506 0xc1c08981610509 0xe40fe85d90156 0xac41a381ef0312) (w 0xf3a0b0c29b0566 0x1cac19c85a710c6 0x1b440b882490f5e 0x84e05583e70d96))) (q (q (w 0x1b440b8873b100d 0x84c30583e70d96 0x39a109c7b7032e 0x574073c86f05d2) (w 0xcdc30580cd04d2 0x2ac050821d032a 0xf3c0d881ad015e 0x169c27e83f506c2)) (q (w 0xcfc19d85f30a82 0x15742b1872b0672 0x1f9c12487af0896 0x1c2438186eb02e2) (w 0x84c36e86b50ba2 0x182a050c041018e 0x169c40384fd072a 0x9243d7872b0672)))) (q (q (q (w 0x19d433c868102e2 0x64c0b080a10cf6 0x24c0e880970082 0x2ae158860a8143) (w 0x7c414680370029 0x19143468307001e 0xabc14e80ab07be 0x31c02084f70536)) (q (w 0xeac01a8706801f 0xcf41a186c90896 0x174438181710f5e 0x10400783df0dba) (w 0x24c0e88097107e 0xacc0fa400f8142 0x1b2422583aa8157 0x5c438387af067a))) (q (q (w 0xf7c3848703108e 0x25c02080c70156 0x3c050809303a2 0x5c439d88108127) (w 0x19ec33c81ef0d02 0x744050800f0126 0x13ac1ef869c801f 0x1702049c00f0d42)) (q (w 0x3bc0f8828d006e 0x62401c81fd060e 0x182201bc6690536 0xfe41fd869d10d2) (w 0xce42d384fd07ea 0xdc12487af0e56 0x31c0b880930d52 0x1a7c33486a10d46))))))) (q (q (q (q (q (w 0x25c02081d1001e 0x16fc254849e801f 0x105444b830700ba 0x19dc30786430d16) (w 0x9fc22140378a32 0x20c42de860505a2 0x10a428684c1098a 0xac4157829d006e)) (q (w 0xf8201cc0410a32 0xcf41a186c7006a 0x13a437c81710f5e 0x173436c84eb0dd2) (w 0x3c01c84f70082 0x10443cf4035812e 0x31c13f836d0806 0x1304262843b0056))) (q (q (w 0x146401a84290a1a 0xd600780970082 0xd840d6819508cd 0x121422883570d8e) (w 0x1ccc25d851d0a82 0x9243d786fd0ac6 0x13bc37c81710166 0x1bf201cc2b30082)) (q (w 0x6941a2851d113a 0x1762328461032a 0x187c05e83a109a1 0x12c425d86fd043e) (w 0x14cc2a085cd0082 0x924395856f0ac6 0x176235805c8127 0x174050c3e30d8d)))) (q (q (q (w 0x13f41fa83fd0126 0x158c39585410b4e 0x19dc21a80410492 0x1e6202ec41f0566) (w 0xd9419b80bf013a 0x12643c48457069e 0x24e23584c10db6 0x127c1d684270881)) (q (w 0x2f624284a70fee 0x68c1f980f30b29 0x109c220836308c6 0x115c1a4834f093e) (w 0xa3c37e821f017a 0x19dc049846b029a 0x1014209849e817b 0x28433b8093017a))) (q (q (w 0x1740b4816d0c86 0x183c0a682b30082 0x17601c86e9083e 0x147424284510d8d) (w 0x1ebc37e8733067a 0x1be40b880b30492 0xacc01c86e900ba 0x2aa01cc0410dfe)) (q (w 0xe202ec1ef018e 0x19d2049c0411062 0x19bc27780a187c6 0xe404983b10157) (w 0x10404b8035001e 0x19ec0598094817b 0xe405e80930d02 0x3c04b8041006a))))) (q (q (q (q (w 0x1a7c4188668806b 0x10404b800f006a 0xa7401b86fe801f 0xd615982b1055e) (w 0x158c39781c702fd 0xa6c16d86430e8e 0xbf4139825f073a 0x6c33b84530bee)) (q (w 0xde020800f0a36 0xe60048013059d 0x24e00d84eb00f1 0xbf4139825f073d) (w 0x19e42758106812b 0x2ce063839a812f 0x25c020800f05fa 0x17d201bc0370126))) (q (q (w 0xcb41888099008e 0xe407685b1048e 0x15ac146830303e2 0x178431184b301aa) (w 0xaf415d85e70bba 0xbf418a829b0552 0x211c0b185fa808f 0x180402383db0bfe)) (q (w 0x10400785e5006e 0x52c17940478036 0xaf415d860f0c86 0x2cc049c6ff06a6) (w 0x11c139825f006e 0x25e020800f05fa 0x114c42384ef0df1 0x1bfc04b800f0082)))) (w 0xbf405984c9006e 0x25e023800f0082 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,274854727690751610706160828420),(4,128657491853445),(7,127006478344233),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,434201),(23,9298023787845046935576),(25,102815948365981),(26,9408852905160136433717),(27,1139537714350563369),(28,1053962173263577112),(32,17047543861),(34,69822587350204539489927302),(35,1040454669425877033),(39,1085473625686327453),(40,4787228084364564846807963481251985),(42,507612242114560930430376452229),(46,631425590295144388777124274229),(53,95668115996806),(60,123159530635288),(63,9445881507353757966519),(66,995364242830393397),(67,1040432130579177622),(71,14363033752),(73,623986464452448496515333726261),(74,9408978994413086105753),(75,1040454671506251817),(77,1703885825068828578298268649308164),(80,14228570185),(81,815240603533221972),(82,7121289991997915218074),(85,15369568438),(90,14363033625),(93,14056981969858388688941),(103,963870386419851410),(105,4612194985665668546608),(106,869297544030871709),(114,1148550411701772454),(115,3501477002803768548342408123476323006989516804),(116,9408902456312050704557),(117,4612122903329397669917),(126,828762947891437715),(132,94568201232428),(133,229256563884124),(134,563005483120959529),(135,1711436585461317677),(137,1058450378654703789),(142,11807330373195262287903),(146,6789217065776431997076),(147,230905831325756),(148,563012082606768164),(149,101167352037535),(151,15436677319),(158,1947304454500553425822304321011718),(160,1013405584475791494),(167,13423263841),(185,70730425507637967457575008),(186,1603336997580480517),(189,8523427179288354660498),(195,633898146602641110428921700497),(199,1026919682631073957),(200,1603350193598996516),(203,116561655111764),(206,1148519072331587753),(211,819750800968704162),(217,77378373745326615426236561),(220,1148557009174143198),(221,8560118005452542083217),(224,8855446054062535483441),(225,532369833900643925107808567430),(227,1603343596529229865),(231,7416374830838089588870),(233,1035953270700711973),(234,8560230603689764896913),(235,14228717593),(238,70126220901794979903774873),(240,296760788041313190439944448717391366594693),(241,105563317510208),(243,12953575611),(244,5192928277778631289969326962696405),(245,14228570137),(247,1135012671427944501),(256,37783101313562111335899177),(257,855787295844180131),(258,128654404575399),(261,1391674414042816553),(264,631415917855529282220636446868),(275,1085464828586475654),(276,69822587350213336656715910),(277,1085464828318040198),(278,8523404686580126130328),(283,9445818464105129156753),(288,8855234388183685071007),(289,9408879910273145839760),(291,6899906537417474179206),(294,109961364021272),(295,1053963823135244445),(296,1148518521636069520),(301,1071983719269867686),(303,104465954168967),(307,77077913200374232416444592),(320,1085473624947933318),(325,828762947555868816),(326,855787295844049043),(330,77076953929147253422948486),(331,1148524020670529670),(338,1148522920622030982),(339,1044962120432017571),(366,56826413396900891879309452),(373,11806208974139200757801),(374,8707732492637753811089),(375,23576378033472625478598662),(378,58337570675921678262050950),(386,57430765657770061112615070),(392,869292046472691846),(393,141300197671008),(397,4612194960923569791008),(400,626465669077027717390282260614),(401,633898145016036471955422183558),(402,999917328065290393),(403,8523265057397478129798),(406,869290396399935622),(409,1153061708313092311),(410,887298196832829572),(411,109412279795844),(419,9298113881829370470453),(422,869290396399902854),(424,633883637574137179581516587142),(427,14362935495),(428,869292046204256390),(444,71636418769958504596865160),(447,77378373745326614822183049),(448,122060220342419),(449,986377388634980484),(450,1058434982672908420),(452,900808995714924616),(453,17047289953),(458,959374483306782813),(461,869299193969320086),(462,77380661164111953577566342),(466,1080978823225868432),(468,1148550411634532553),(471,12396644407632368042000),(482,1076457628526428294),(488,77380661380311127124738249),(493,1148550411634352311),(503,8154447273364171366557),(527,68725181423645),(529,1053965472738410592),(533,9298154428528259072029),(537,1148547113099509926),(541,140202833797270),(554,6789181034780523896965),(571,105564458917952),(575,4612194980714175078429),(591,128657491935436),(592,1148534466165596244),(602,623994626251428569979068973238),(611,1144046262788374702),(612,15034138836),(618,9408852908468738728096),(665,3481969),(667,3416445),(668,3547433),(669,15089787958356128956422),(673,3547445),(676,2150158270771006118235229424582662),(678,9445602264932320223377),(679,1153061708313116735),(680,1148548761762881719),(681,15034024021),(682,774708206148550700),(685,756693807639068712),(690,105563384709184),(691,77077913200372033326022816),(697,3547457),(700,1004422574141300882),(701,968375087236694163),(704,1026909785281298532),(706,231454446231588),(707,209464213676100),(709,1040457422434017446),(713,126454710026372),(714,117658617004164),(716,954852191243370580),(719,77380144857964063808299177),(722,3416421),(726,58337054131054968615149713),(728,729666712316706840),(731,1053962173263806516),(739,100066430959748),(743,1053962173800874068),(747,1148521271623344298),(758,139649185104004),(761,3383611),(773,1277980),(783,11806425149670295044137),(845,106115691372688),(875,1135035763589218428),(877,1148547113166889158),(879,1080989263283986477),(881,138550612820068),(913,15034138824),(914,72846303856306410151551112),(915,11806208975238712369193),(916,584365431650461100515561529484),(917,3449141),(918,855785096552505513),(922,77378373754336014509670569),(923,77380144799411771899379857),(924,584378427639960483573290868876),(926,55617339931263982684496008),(928,968375087236694169),(931,1387141674136084521),(933,1711436583582261277),(936,96718234826097956214775833),(940,12147720276),(943,3449189),(944,1139512422765494424),(945,954858789118541908),(946,7859141721854412218504),(948,1040449724912836774),(949,1148524020469555354),(953,1026938374327705637),(955,5111761499046045117776241871945888),(957,70125113858429536483459204),(959,828762948092846230),(963,70126220757662197494259848),(965,110514274631720),(968,869297544769233046),(971,1148520721666203798),(975,128657491853494),(976,1153061707440644286),(980,1040453574143320214),(981,1391648023146627120),(983,454900949786730532),(984,140754602025023),(985,169882935984188),(986,1387144423317872676),(987,1040449724912951449),(988,1071984270166909129),(989,6936804533563640938629),(991,122060220588185),(992,1153061707239137463),(1002,11806353092076257107997),(1003,16979361844),(1004,116556554731572),(1005,824258248752439446),(1007,139652406780057),(1008,486444289120182308),(1009,486444289120182317),(1010,968378385838825625),(1011,118210789040281),(1013,1414224295399751739),(1014,1040435979876753577),(1015,1711436585461653564),(1018,37783101313557162728325168),(1019,4612194984564277870640),(1021,1711436585125814331),(1024,1387144423317872660),(1025,1148524020201087126),(1027,1711436584387575837),(1029,1148524020201087142),(1030,1148524020133961894),(1034,1040432681274646678),(1038,123157449834592),(1039,9408852893623183933464),(1040,1026926830329176164),(1042,1148519072331456665),(1043,37782916774041237596774441),(1044,1153061708514549982),(1045,141303418986592),(1048,1148541614467506329),(1049,1040449724912951443),(1050,9298226489421435977940),(1051,15033630805),(1056,4612172457768705761316),(1057,1603350193598996521),(1058,1153061708111863998),(1059,4612194980714644938793),(1060,13423263829),(1061,4612194985665668710460),(1062,58336906516562834594365585),(1063,9445818464106203160752),(1064,563005482785415209),(1067,37782916774043986845630496),(1068,9445881507354026614944),(1070,13577312605488040771629),(1072,11806479192865823391789),(1075,855785096552390815),(1077,1153061708514517151),(1083,1148550411634614487),(1085,123707541626938),(1086,1040435979809530009),(1087,828750302635278469),(1088,1040432681274597526),(1089,77378373745328265700499632),(1090,7822284272946888998961),(1091,963875884917202993),(1092,12349530247),(1093,963876435813302300),(1095,1153061708312830135),(1096,1040457421292904614),(1098,1040457421293019305),(1101,1058449279075852442),(1103,1148519072331473055),(1105,855786745148711066),(1106,1148541614467260563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2366292,get4 s2366292 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2366292 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a433d84850401 0x21433a824f09de 0x29c029811b07ea 0x13c146867f0b8e) (w 0x18ec17b80d50296 0xaf415d86670c0a 0xc54020829b0552 0xea40a74099801e)) (q (w 0x13bc33d88470cfe 0x1a0404c83df0cea 0x11c04b86770cf2 0x11201bc0370082) (w 0xa6c049832b018e 0x190a022c27304be 0xc8414d82490416 0x56404a817104be))) (q (q (w 0x1bf42fb86f904e6 0x6c17e83db0f42 0xdc02084e90a42 0x100c3cf4047801e) (w 0x111c22184c1071e 0x179421481590372 0x148400d80470cee 0x11e0078041006e)) (q (w 0x222c24687b30e8d 0x1be427786e9083e 0x11437f86fd108e 0x9cc0ac83db0656) (w 0xdc0238521103e 0x3c02082fd0036 0xdc29082fd0f42 0x7a2022c00f0082)))) (q (q (q (w 0x1354042867510b2 0x1794340842902b2 0x148418a801b0cee 0x11c0078041006e) (w 0x21f4315400f808a 0x1eac3da4037801e 0x1e1c0de8169041e 0x67c13a804308e6)) (q (w 0x1a2c3918045853a 0x11e01b82e9060e 0x24e3db83e70c49 0xe343cf842f07a5) (w 0x11cc0ee86db06de 0x19e204ac3550086 0x187404a866f07ce 0x19dc00d85e5001e))) (q (q (w 0xdc2fb40978082 0x11c34f40378036 0x18ac00d85f70082 0x9d40cf880b001e) (w 0x10400d85f70c56 0x24c2ef4047801e 0xe6a049c00f0036 0x24c316409985fa)) (q (w 0x11a049c047001e 0x992059c093045a 0x11c05980c704ea 0x11e04b8093033e) (w 0x6c2ef88310c55 0x24e023800f0082 0x1b1c27583e30dd1 0x104183887b008a))))) (q (q (q (q (w 0x17dc01b82e9008e 0x25e049869f0036 0x20c0af81010135 0xc6440087b502ea) (w 0x150c3af8289050e 0x169c1f185f30ae6 0x1bfc3f785a10b56 0x1b1c44886f9012e)) (q (w 0xc1c43d804506ae 0x24c0cf803705d2 0x1ac42e6801b0bee 0x104023869f006a) (w 0x67c25d825a806b 0x14842a68250806f 0xdc37e803505fa 0x11c020801b0bee))) (q (q (w 0xf8c2fa40358126 0x1da42f784ef006f 0x6c049819f006a 0x17bc2758036808b) (w 0x24c0cf80350ed2 0x154407340838036 0x88425885dd0a2a 0xf3c3fb884b081e)) (q (w 0x5ac19c833b06be 0x9240ba844d011a 0x150c3af85f50496 0x16ac2d383e30be6) (w 0xbc24487ef0b42 0x1142fd80830c02 0x17bc2d785eb0be2 0xd402084290ed2)))) (q (q (q (w 0x17a4049819f008e 0x14843e0402f8036 0x6c01785fe808b 0xd4214804510ee) (w 0x10a43df8041008e 0xbe0238041006a 0x3c30e80950155 0x10433b801b0bca)) (q (w 0x11ec0004035805e 0x854302879f0122 0x212c205840f0802 0xce41af83cf0fee) (w 0x5d4226808d02d6 0x150c3af824b0492 0x12243f785ab0b4e 0x16ec275868103de))) (q (q (w 0x25433780470cd6 0x6c2f2800f0c3a 0x19ec33480410cee 0x19bc050802f006a) (w 0x1794007861d012a 0xbc02086770036 0x171c0cd85ac8003 0x44420680af05ce)) (q (w 0x2142818680806b 0xcc417b80350cea 0x18c11c854d0386 0x1354223838f074a) (w 0xc5413e852102b2 0x229443b867f0002 0x18742de8429012a 0x11c01786770bca)))))) (q (q (q (q (q (w 0x6c1228041001e 0x3e1ef86ee8003 0x184a017c00109de 0x169c40384fd072a) (w 0x9243d7872b0672 0x1bec275871700ba 0x1a9400d85fd0e32 0xbc386824503a6)) (q (w 0x400780010c62 0x2bc3bf8592805f 0x4bc021876501be 0x3c13a80c70fce) (w 0x6c2fe867d005e 0x1c6404c80010df6 0x19f400d85fd018e 0x19f2007c0010df6))) (q (q (w 0x6c2fe86fb1062 0x400787050e32 0xdaa007c6650003 0x165200dc0190042) (w 0x1662017c09d014e 0x85c18e403580a6 0x1160c580148083 0x4f2014c029039d)) (q (w 0x52406c404780da 0x6142ca405d807e 0x6142cc406d82f2 0x27400a408382f2) (w 0xac43074085814e 0x8c4035408d8cb2 0x2460bb81b50446 0xa2a020c2b50081)))) (q (q (q (w 0x1d606f80dd00ea 0x5ec3c34093818e 0x218204ac19f08da 0xad418b4097842e) (w 0x3141ec4099842e 0x27605687ba8137 0x28609c82b90631 0x171a022c04504ad)) (q (w 0x171a053c179030a 0x492055c18302ee 0xfa403c40af8152 0x2ce06483d480f3) (w 0x3e205ec0bf04c5 0xa4406181650706 0x2b413182610526 0x2f412f82570152))) (q (q (w 0x62c0be855a818b 0x6142aa40c98c32 0x326064818102f2 0xda2057c181015d) (w 0x86c42e40cd875a 0x11e012804681ab 0x36606280bd0191 0x1aa057c27b015d)) (q (w 0x32c03540df8446 0x87c0d740cb8056 0x9601280270b66 0x2132013c43500f1) (w 0xae4403407982aa 0x2f613780bc81cf 0x312048c00d0121 0xae407540c584de))))) (q (q (q (q (w 0x18603081e081d3 0x182075c4890b09 0x31c3d4406186f6 0x3be32c865f0ca2) (w 0x1fb2079c26d1029 0x31c300410184da 0xba404c41078dfe 0x44605683888133)) (q (w 0x195a010c0210669 0x9bc3f241258002 0x52e08086ee825f 0xe00580030b61) (w 0x1962005c47909c9 0x8120a7c65f06aa 0x17342a4415d8902 0x124440e415f8d62))) (q (q (w 0x58e1f8857882c3 0x5060a084130e6d 0x192a0afc6d902bd 0x13b432c41658002) (w 0x13b437f416b8dfe 0x5c62c880d482db 0x5d6444826d0b69 0x197a0bbc30704c1)) (q (w 0x432d417b8002 0x626000866282ff 0x1ac15284c50a1d 0x6b624488568327) (w 0x6be3eb86e30cc5 0x1aa0dcc4ed02c9 0x1bb20dec739009a 0x6da0e1c6f30922)))) (q (q (q (w 0x1bb206fc1bb01be 0x10142e741b78912 0x4ee09d8318839f 0x5440a081cf0e6d) (w 0x6d412e843a8283 0x95c05c80170f42 0x50417280b30106 0xa54414823d00fe)) (q (w 0x1ba4136819d0852 0x1fe1f2831501a2 0x2ce24281870385 0x4ec05cc2e90295) (w 0x4ee1f285ab0ae6 0x123417480bb09f5 0x1fc3788511110a 0x190415b83150852))) (q (q (w 0x1bc203fc3e50de6 0x4ec27d848d0166 0x67414a807f0dd6 0x190415b826d02ea) (w 0x4940f583e50de6 0x1fe1f286e907ca 0x16ac2b980b910c1 0xc5444282b709f6)) (q (w 0x49432086f1091a 0xf9433a851d07ca 0x13ec27881c28167 0xf9437982b70276) (w 0x2cc37580010cae 0x1904379807f0cea 0xb6408a407f87ca 0x760c7801f003a))))))) (q (q (q (q (q (q (w 0x242059c26b04c1 0xe1c25740918332 0x1d7c0e340b986f6 0x4ee000864c8177) (w 0xb3419681c50149 0x73417a81f2814b 0x52e00085e28283 0x19620a8c0010b71)) (q (w 0xbf409741758002 0x30606083d6830f 0x63e00084f30c99 0x6420cec53709fd) (w 0x5bc020856d0b4a 0x70e2d288428083 0x6c408f81f9008d 0x14e42b983170356))) (q (q (w 0x124c24e8008808f 0xb340528118823f 0x2fc02e82508233 0x13cc377405d84ea) (w 0x27c39e41c787be 0x17f441886fa839f 0x1c6427986ef07ca 0x43a0e3c1c70e0a)) (q (w 0x71c33e410f8556 0x71408181f2838f 0x5ea052c32d014a 0x12444134103838e) (w 0xf94279876282f7 0x3401587db0006 0x19c032805f005a 0x40a001c1510b7a)))) (q (q (q (w 0x10cc081400d8976 0xb6160876a8057 0x40a02fc4690205 0x117c08140658e4a) (w 0x546231810280cf 0x40a0e3c4670205 0x11ac08141d188de 0x776239810283a7)) (q (w 0x40a0f0c4710205 0x1304081419f833e 0x7ae262810283d3 0x40a0f7c45b0205) (w 0xd5408141f1897a 0x68e0d1810283eb 0x40a0cdc19b0205 0x69408141f988ba))) (q (q (w 0x7f62c58102834b 0x40a100c8330205 0x21ac0814205864e 0x84e3c381028417) (w 0x40a10ac7b90205 0x1ea4081421b8f6e 0x88612d8102843b 0x40a043c0870205)) (q (w 0xea40814223854e 0x8c61e88102845b 0x40a11cc8450205 0x8a4081423d8486) (w 0x90e44081028453 0x40a04ac0950205 0x1fb40814249912a 0x40608081028497))))) (q (q (q (q (w 0x40a079c0f30205 0x39408141938326 0x1814027867e81cb 0x184035404f8cd2) (w 0x1540fb8729038a 0x14c07681050622 0xc166838f0732 0x1860db86f080ab)) (q (w 0x1aa081c0010cc1 0xc123406b8006 0x6de0018280820b 0x89a123c0030789) (w 0xc14b42278006 0x96e00182a4849f 0xe1212fc00305e9 0xc3bd427f8006))) (q (q (w 0xa0e00183348503 0xc8a142c0030621 0xc11542878006 0x81600182048457) (w 0xd42144c0030659 0xc1ac428f8006 0xa5e001839c852b 0x8a2152c0030699)) (q (w 0xc0c942298006 0x37e00180de8327 0x820dec0030379 0xc0a040218006) (w 0x46600181188283 0x1aa001c0030149 0xcac0ff812100f6 0x29613a824a80f7)))) (q (q (q (w 0x1a6a090c0c30509 0x9cc1958331047e 0x92c01f869a854f 0xca417c82a48497) (w 0x13b432d42a9854e 0x196a158c7090002 0x1bac159c00109e6 0x31c37b42bd87ca)) (q (w 0xb3e006850c858b 0x302168c0930ded 0x9ac33c40c183ea 0xaa40a181b685b7) (w 0xaa6174812e8287 0x98a172c00d0a1d 0x1e613780790d36 0x196c13788030e15))) (q (q (w 0x25a179c2c50002 0x16ac2b986f70552 0xac432282b709f6 0xbcc35080010cb6) (w 0x432d82b102c2 0x5860cf862d0c8a 0x9bc0b082c504c9 0x58633c80010cb6)) (q (w 0x99600084f10cb5 0x49e24680bb024d 0x5860b082bd0bf1 0x3ca162c1a31019) (w 0x196c37b8679018e 0x3ce15e85f90002 0x9d415ec0bf0f2d 0x8bc169873485e7)))))) (q (q (q (q (q (w 0x196125806485eb 0x58416982670e15 0x684022424b8d42 0x14ac40180b301ae) (w 0xa9434d8329017a 0x13dc125877702aa 0x1a840b082d30562 0x154c11684c8808b)) (q (w 0x5ca06bc70b0dd6 0x5060b081150282 0x17e413780a905a1 0x4bc264417387ca) (w 0x16ac2b9861f05d2 0x19e40b986110e96 0x1bac1f282a30bf2 0x18b406b87070562))) (q (q (w 0x484022417381e6 0x20dc350826b02c2 0x1a84375826b1006 0x1c2c0bf867902e6) (w 0x1ac1bc8422808b 0x46400b80ed01ea 0x58402982c30236 0x4660ed825e802f)) (q (w 0x46c00e80550281 0x14c16180f30006 0x63400f81190316 0x175c33c400382c2) (w 0xa3400a800303ca 0x58416182f70406 0xe022868d0e16 0x4fc144828505b9)))) (q (q (q (w 0x97c0f6401d8586 0xfbc41a401f8586 0xac427b81df002e 0x7c0e281cd003a) (w 0xa3400a80530006 0x1c2c16182f70406 0x5e022868d02c2 0x5c17681050cf1)) (q (w 0x11434681610006 0xc4c0c388368007 0x144400bc70b0dd6 0x5fc01681630dee) (w 0x114346870b05ee 0xca2001c0050006 0x196c07b828505b6 0xc00a876b0002))) (q (q (w 0x58416182f70406 0xe022868d0e16 0x1322002c4890215 0x432d8003002e) (w 0x35c00287068007 0x223c33c40058562 0x142c784cf0962 0x1a3413287030912)) (q (w 0x1a840e0870b008a 0xc29780f30e0e 0xe15884f701ae 0xcc04282110cf1) (w 0xc1fa83ff0c22 0x114346870b02c2 0x1bac1f285f90562 0x3d445140038566))))) (q (q (q (q (w 0x5644286f0800b 0x134200bc1f502a1 0x54c001401d843e 0xb62908002803f) (w 0xa022c5190005 0x105400140538a46 0x2160a6800280ab 0xa06bc40f0005)) (q (w 0x104400140f38a3a 0x3de209800281eb 0xa082c3b50005 0x109c001410b8852) (w 0x48621680028233 0xa09fc4370005 0xef400141418776 0x5461e08002829b))) (q (q (w 0xa0a9c43d0005 0x1004001415982b2 0x58e201800282c3 0xa0b9c4050005) (w 0x51c001417f884a 0x5160a28002828f 0xa0adc15b0005 0x1124001415782ae)) (q (w 0x68621f8002831b 0xa0e0c4430005 0x110400141cd888a 0xe223800283b7) (w 0x10720efc4350a5d 0x48c43341e5886a 0x50e13981428247 0x362032c27d00c9)))) (q (q (q (w 0x42c28640d984de 0x8b61f285f083db 0x682125c10b02bd 0xf4a12fc1c100fa) (w 0x13cc329426583ea 0x92c37242678002 0xdc402d805900ae 0x8b2125c37506e6)) (q (w 0x99c36a824b064a 0xdcc0af81f50ce2 0x15c02d805906e2 0xf7c1f186c306ea) (w 0xf4a02bc2670daa 0x42c0d040598216 0x9ac169829680b7 0x8b6276860082bf))) (q (q (w 0xcac19882fb0509 0xa9a133c28f0497 0x1a412041438286 0x9f60ad869a8483) (w 0x14ea144c05705dd 0x15c09e428d80ae 0x11e02b8046827b 0x1ba202bc26f0ce9)) (q (w 0x2a402b86750126 0x15e06b86570bea 0x89c18b81210a9d 0x1bd2147c0f3041e) (w 0x4332829789e6 0x27c2f642a587ca 0x1d04063809310fe 0xe2a153c68304de)))))))) (q (q (q (q (q (q (q (w 0xa9430187010fbe 0x199415387008563 0x31c14542a78002 0x1994380815704de) (w 0x1a0c145c001054e 0xa9615286030562 0xd2153c2e10c19 0xcc08b811b01e2)) (q (w 0xd611584e48067 0x45e25284970b9d 0x1ba2127c24f0de9 0x223c33a42b18e82) (w 0xb0e13586748567 0x94e33a825304c5 0xfa4168c10b0dd1 0xb1c33a80c50bea))) (q (q (w 0x16640448252818b 0xa4c10180c50316 0x169c27c40c5858e 0x312129c48901d6) (w 0x31637a82b30a16 0xace0a3815b00d5 0x19d216dc22709c5 0x1bd40628511060e)) (q (w 0xb7c1358266818b 0x3419986e884cf 0x45e08b86f505bb 0xb861bd83870955) (w 0x1832176c19f0e81 0x9bc04980a90142 0xba4374810b004e 0x19d4286850f05df)))) (q (q (q (w 0x13dc17085cf08fa 0x45c27d85ab0ae6 0x45e06286890546 0x27c05681a30b31) (w 0xb8613787410126 0x1ba4170802700b5 0x45c1cc83910cea 0x99c33a41178dea)) (q (w 0x1a740af867484cf 0x183208bc6f5022e 0x34a0afc2ad04ce 0x87c30f86f50f62) (w 0xa8c27d85ab0ae6 0x1d64278811685ef 0x4bc013828e822f 0x1bd4374830f001a))) (q (q (w 0x13ec2d586750ae6 0x8d4113869d0546 0x3437a428f8de2 0xecc0cb810485f7) (w 0xa3c17d84e2832f 0x13b437986f1022e 0x1bc40cb80c50d12 0x1ba43a085f4832f)) (q (w 0x4ac06f81dd03ae 0x37e0c0826d033e 0x1d442fa82e10dd1 0x37c31441818cea) (w 0x15cc33a8181051f 0x65c15684fb0b56 0x31434484ed0de6 0xbe4028869a8303))))) (q (q (q (q (w 0x1bd2028c37d0652 0x92c14282f9913e 0xb4c161867500a2 0x45c06281810d3a) (w 0x9c07b805a80a3 0x183437a86e905c2 0xa3a028c67500a2 0x1fdc02dc675043e)) (q (w 0x1a24133869d0546 0x65c27686f3018a 0xca20c0c051075a 0xb0c39c81f3040e) (w 0x83c02d869d05a6 0x60430682ad0fee 0x65c02883ad0726 0x314344811706fa))) (q (q (w 0x7ca028c4ed0de6 0x1c4127405b8fd6 0x13ec2d085f300b6 0x1bcc16980c50d12) (w 0x57c174811709da 0x31434483290662 0x13b437982c305a6 0x19d417c824a80b7)) (q (w 0xb4c161805b050a 0x173c177823880b7 0x19d400682dd0a1a 0x16ac2b980510dea) (w 0x16c34e82a309f6 0x31434484ed0de6 0x37c17b862880a3 0x1a7402886f10cea)))) (q (q (q (w 0x1a2427686f300b6 0xa141944051818a 0x8e202dc2fd113e 0x54408285cf04b6) (w 0xf9c08c812105b6 0x121437a800d0a1a 0x182038c67500a2 0x144362807109e2)) (q (w 0x138410780e880e3 0x1bd4118800d0282 0x1c4278806103a2 0x1c602884850c1a) (w 0x72c0f280a30235 0x1f40de81f3070e 0xc34039823702a2 0xb94113819305b6))) (q (q (w 0x18437a800d0416 0x13dc0288485018a 0x1a7403882df0cea 0x16c37a405189e2) (w 0x144169826b0496 0x1ba2028c7590cea 0x16e37a8675030e 0x17433a4071804e)) (q (w 0x2a413d82570106 0x4bc174872680bb 0x2ec37486750ade 0x176306805d0c52) (w 0x1d6406987b10635 0xa7c37a805d0272 0x9c038869d002a 0x1bb402886410916)))))) (q (q (q (q (q (w 0xb44286405d8de2 0x1d6437a80d30962 0x190414f86ed0916 0x12c40f6407180a2) (w 0x15c429980d50dea 0xa7c09a831d0dd2 0x1f609786e880e7 0x20e05d81010c51)) (q (w 0x14434e801500e1 0xa52038c05d0de2 0x9dc194832b028e 0x43c07585a68147) (w 0x28c314816f0eb2 0x1bd2051c0510c82 0x1c405180c58942 0x17637686f100ba))) (q (q (w 0x190403982a700fd 0xac2038c62900a2 0x1ce13d8675033e 0x1bd403880a38bea) (w 0x314038c69d002a 0x17437886ed00a2 0x14403840c58c52 0x18a402e86f10dda)) (q (w 0x169c041867480e3 0x1c416b86f3021e 0x1bb40288641018a 0x9a038c05d0de2) (w 0xfa4051407d80fa 0x1bca038c0710c52 0x20e14d82d710a2 0x164439387b1099d)))) (q (q (q (w 0x1a7405d86f50ade 0x17403882190106 0x1bb402886410916 0x7ec144405d8de2) (w 0x4cc09b8097099e 0x70c020856d0b1e 0xc1c37a40418916 0x10431480718202)) (q (w 0x1bcc306869d002a 0x172416582c90582 0x1bc437680510c82 0x1a22020c05d0d12) (w 0x1bd2038c05d00e2 0x133c2588083911e 0x1c431480bb0b22 0x144320848b002a))) (q (q (w 0x17434486f10dda 0x48c1238082802b 0xbc413588830656 0x1743448041002a) (w 0x6543a040158cea 0x17615584fa8083 0x1c624882b710ad 0x1bcc0b180f50b9d)) (q (w 0x20a409883f500e2 0x50408580030342 0x5542b386f480e3 0x9e400a8205047e) (w 0x56c0e640838cea 0x173c12783b9109e 0x42c19988290a26 0x28e00680270dd2))))) (q (q (q (q (w 0xc0428980270241 0x5400680a3036e 0x102041c6f50106 0x19d40d586e904de) (w 0x5bc10b81c30aae 0x10403986288083 0x1a743ac80510c82 0x1fa020c6ed0106)) (q (w 0x1c437440738352 0x18a410b802703ae 0x1bd402085f500e6 0x1d6427b80830d3a) (w 0x14432086ed002a 0x464167401589e2 0x21c05f80948083 0x1c61a3884680a3))) (q (q (w 0x1e604f80bf00f1 0xcba03fc4910fc5 0x137a041c82b02b2 0x5040c640878282) (w 0x5e0cd8016812b 0x28e0ab814500d5 0x9d40cf87410df9 0x9fc2638220818b)) (q (w 0x29417e800e81bf 0x1d0417e80de801f 0x40403c8179030a 0x9d41028063001e) (w 0x3e1148065033e 0x3c0da803f0409 0x3e13a819f0452 0x942031c15901c5)))) (q (q (q (w 0xd5c1244065807e 0x1e4021805080f3 0x3f4036817480a3 0xfc13a819f0426) (w 0x165201fc70104a2 0x94409584550122 0x1c0413a80fd00ca 0xc5a036c19f00cb)) (q (w 0x12c406a85970ae6 0x67c05282e90442 0x190c34f80510df2 0x146007806d110e) (w 0xfc02881e10df9 0x1a2c14f8642807f 0x9d40cc817700ca 0xfc380800f0d3e))) (q (q (w 0x183c057864280a3 0xa74150829f0cb2 0x8441cc849e80cb 0x2340fb802f000a) (w 0x44c18280490306 0xa6c0d4864301b2 0xbcc2ca8251060e 0x1a2c3cb80c300a2)) (q (w 0x3c34f803f00ca 0x5aa002c70104ea 0xfc00282af056e 0xbb2002c00f0d3e) (w 0x55c070400f84ea 0x160078004805f 0x3e13788250515 0x1c0410d83dd0da5))))))) (q (q (q (q (q (q (w 0xa5c1378825001e 0x1d2007c26f104a 0xa4017403f84de 0xbe12e820900d6) (w 0x24a024c0c70485 0xd5c0e3405184de 0x196072800d03a2 0x1b6139826b0295)) (q (w 0x2b404f81a30aa9 0x190c13780510e82 0x5a03ac6390212 0x13cc320401783ba) (w 0x1d6000863900ea 0xca203cc147036d 0x1e4194407b80f6 0x18ea03cc82b0656))) (q (q (w 0xc24148407580ea 0x24612d8260811b 0xf4a052c23500e9 0x19441f4810b029e) (w 0x2be332865907d6 0x17ea06ac0a30005 0x4419b40d987ca 0x35206fc0130012)) (q (w 0x6c2d840d58282 0x2440ea857b0376 0x9b40cf801703ba 0x954011401b83ea) (w 0x10bc01c804b0696 0x9a406583d30076 0x8e00085e304c2 0x7ac011850b07a5)))) (q (q (q (w 0x180c2fb81f50056 0x8e2fb81f5038e 0x134a015c2010bed 0x122c05d8591019a) (w 0x840c5801900ea 0x17ec0fa85b10046 0x20342f4821f03fa 0x180c2fb801b0bbe)) (q (w 0x6601580010bc6 0x9a010c0bb02e1 0xa8c3f7402389e6 0x7242f38537045a) (w 0x8403a817d02ce 0x12c411181d30bf6 0x17a40fa81a3038e 0x177c10085b1058a))) (q (q (w 0x178c30185f70036 0x122411640218002 0x133c010858e804f 0x12c410f85fb004e) (w 0x68c0e385e903a6 0x8042d882c50446 0x17dc00d85df03ea 0x6e00085e30c06)) (q (w 0x8600080230bc5 0x8e30185f70216 0xec0a681ef06dd 0x87412e80cb0a2a) (w 0x8c01081a503ea 0x1c00c86030bee 0x13cc01b40078036 0x42f180070bde))))) (q (q (q (q (w 0x427985e2800f 0x9340e882148033 0x342fb80190bea 0x179430180070bfe) (w 0x6e10c885c800f 0x861d7828d0afd 0x178a00ac0150cad 0x71403a4023815e)) (q (w 0x17fc062867e804f 0x198427986f107ca 0xf94378402b8002 0x1d04007802e806f) (w 0x19fc017c26f025e 0xf7c1f186cf0dfa 0xde37880370bfe 0x1d201cc2d300e9))) (q (q (w 0xb3403a403b85be 0x24616c80748097 0x1d2057c23300e9 0xb1c03a40bb82fa) (w 0x32e24b8074818b 0x1d2066c1d905cd 0x8bc03a40e18952 0x3a6171807481cb)) (q (w 0x1d207ac1d9095d 0x89403a41018936 0x1360268074820b 0x1d2084c22700e9) (w 0x7643b9410f850a 0x45e10180748227 0x572055c0ab00e9 0x226c03a412383b2)))) (q (q (q (w 0x2e60ec80b88257 0x1d209cc2f500e9 0x764120409d813a 0x1ce0ec8072828b) (w 0x1d2019c03300e9 0x87c0d6407585b6 0x36606c86ec829b 0x73a0a7c0050ced)) (q (w 0xf4071415584de 0x304140403d815a 0x5e0ee8043002e 0x182a056c2ad09f9) (w 0x35c305401f803e 0x246048860a8183 0x182a06bc37f01b9 0x10415240e3810a))) (q (q (w 0x55e0db80828083 0xf8c312802f0c39 0x18ac1f285df07be 0x574279862882bb) (w 0x1e2c02c862a82bb 0x2dc305415f854a 0x14e02982ce816f 0x14c08584ed02e9)) (q (w 0x58e000861a80a7 0xa920b3c0510d3d 0x5fc0e0405380a6 0x5c6000802282d7) (w 0x5c2085c10b0549 0x5e6279817781a2 0x114152417d83ae 0x40e01b8102808b)))))) (q (q (q (q (q (w 0x20ac143827d00f1 0x46c305407984d6 0x68c06380648237 0x61c33d40658486) (w 0x432e82a50df2 0x1a24025803282ff 0x60607982a48067 0x5415283e901e5)) (q (w 0x7d402c41838002 0x60c0ef81d7016a 0xc5427b8001002a 0x13b432b4059854a) (w 0x16437980b58002 0x17d4002867480b3 0x3720c2c0590307 0x8f42cc8149017e))) (q (q (w 0xec137809d00ca 0xa9433a81250152 0x39a032c0590bea 0x1f433a40e78b56) (w 0x39c2b980a105d2 0x5428b80f30de6 0x19430580010cae 0xaa430f4065854a)) (q (w 0x1fec2d585730dd2 0x45c04e859880fb 0x1a240628307057a 0x195c33a826f00fa) (w 0x1bcc03080710572 0x1bb402c85f5054a 0x19408181850c52 0x232073c0b5062a)))) (q (q (q (w 0x1f433a4027804e 0x21402b80330546 0x195c00a80a903be 0x2d4379806100e2) (w 0x19408180e70c16 0x1642fa81850c52 0x1f6200ac6ed062a 0x543768001021a)) (q (w 0xa9403981828067 0x540198629016a 0x542788124802b 0xce025860a802b) (w 0x592025c3df0029 0x1ec1314057800a 0xa9202cc26b0166 0xf940034027804e))) (q (q (w 0x19608c82a480c3 0x1a72010c3410041 0x9ec01e4071802a 0x1ce15d807e807b) (w 0xa9203dc2bb02f5 0x147c152407d8a36 0x21618382a480ff 0xa92046c50b0549)) (q (w 0xbf4152400d801a 0x39e0f582a4816b 0xa92079c4310549 0xc34152410d861e) (w 0x49617f82a48233 0xa920bdc3010549 0x7a415241838616 0xb601682a4830b))))) (q (q (q (q (w 0xa92090c1210549 0x143c15241878a26 0x64e28882a48317 0x182a0cac50d0549) (w 0x3b430540f181e2 0x2a6054860a81db 0x182a0cbc2d50c15 0x13430541498292)) (q (w 0x5ce0b9860a809b 0x182a07bc0f70c15 0x3a4305405580aa 0xee01d860a81d3) (w 0x3ea08ac1150c15 0x3fc07c40fb81fe 0x33607f80cc81f3 0x202005c22b0015))) (q (q (w 0x42c1ab4081809a 0x3fe0c28195038e 0x61a078c0f10255 0x2140c5412b8962) (w 0x21e0e88086830b 0x5920ccc10b07a9 0x340c5819b816a 0x12d20cfc4ed0a4a)) (q (w 0x69c00984f307da 0x62c0ca812507da 0x67e006807f033e 0x5ec0c380f30ced) (w 0x1fc0cf884f036e 0x5ec0c540f3801a 0x67e006807f036e 0x64a033c0df00cd)))) (q (q (q (w 0x60402041a1816a 0x496092806a8347 0x19a0d3c1810329 0x19e24981810082) (w 0x62c09f812d0069 0x167a01ac1e1032a 0x4b623c81411056 0xcc2092c17b0249)) (q (w 0x6520d4c01f032e 0xe403c41ab9056 0x6d613c8082835b 0x54c0a88125065d) (w 0x19a0a9c82b09ba 0x13a033c399001a 0x2e4215819700f2 0x54c27280a500ce))) (q (q (w 0x341cc80530996 0x13e41584f3062a 0x20ac006831f0315 0x4fc0d5404f809e) (w 0x34415804f09ca 0x7440cf84e4809f 0x19e415800d0282 0x62c07982590351)) (q (w 0x14c1c380ff0856 0x13cc415800d0732 0x19c02781e109b6 0x10406f81c680cf) (w 0x19c07a81ad01e6 0x20ac006839900a6 0x13e02781e100be 0x18ac02fc10b0329))))))))) (q (q (q (q (q (q (q (w 0xd623e8181006a 0x3d2033c10b07a5 0xd60298399006a 0x4c00880670b29) (w 0x32c004c0df0012 0x5841cc803500f3 0x5841cc8078806b 0x13c04b869e80f3)) (q (w 0x21040ce86590ada 0x62c08582e90226 0x60424283f5032a 0x14c1cc80f508fa) (w 0x30403c82bf012f 0x17c37f4035806a 0xd436b847d00f3 0x14c0c0839902c2))) (q (q (w 0x5440928186806b 0x564085800309ae 0xf8c2fa86e900e2 0xd601a818102fa) (w 0xd4006805f0d8d 0x68c00440358302 0x261cc80350926 0x4c008828306cd)) (q (w 0x124c23a811f01be 0x4600481410732 0x18ac03d804f0cb1 0x1bfc00483f5025a) (w 0x32c00886f900a6 0x302009c399093e 0x17dc0478319026a 0x4840c380d505d2)))) (q (q (q (w 0x18aa01ac18100d2 0x15cc01a800b012e 0x1a7c15b85010b56 0x1bfc24f80cb0026) (w 0x12141fa80530022 0x240a081810732 0x60402f81810082 0x60403c4009801a)) (q (w 0xa005c00d00a6 0x23427140118216 0x1bfa009c0090006 0xd60c480b5025e) (w 0x10605a802d065d 0x13e006807f0315 0x199a029c10b0325 0x26a034c6810556))) (q (q (w 0x14340407b8242 0x23e092804e811b 0x25e0ac882b0005 0xce01980ed0525) (w 0x26e05480b701b1 0xca05bc245035d 0x2f42c040338306 0x9bc042809d022e)) (q (w 0x2e606c80c50cf6 0x364060c12f0df1 0x1430f862e8197 0xffc05685ab0ae6) (w 0xba415180d9002a 0x160404480dc81ab 0x1340a4809d022a 0x1ac06a803b0136))))) (q (q (q (q (w 0x1a3c065810d0232 0x36413780b70172 0xec04d82568113 0x32c06a80c08197) (w 0x2dc13780890176 0x19ec05c868f01b2 0x160405f803e8113 0x27404d80cb0176)) (q (w 0xfe06c867b04de 0x16ac0d385730141 0x1a3c07d80ad07e2 0xba4042800d0116) (w 0x160404f80bd017e 0x22438780bb001e 0x36433d826f013a 0x5405b803f07fe))) (q (q (w 0x160402486f8807f 0x27401f8257013e 0xfe06c867b04de 0x60405181510021) (w 0xba408c87d500d6 0x15cc00786f9025e 0xffc34780ad0b56 0x19ec01f803b018a)) (q (w 0x5406c80890e1e 0x24c37c4011816e 0x462798010807f 0x3f40aa81a50051) (w 0x48c130404984de 0x19ec137803e8113 0x13cc06c403f8136 0x42c132403f807e)))) (q (q (q (w 0x4bc04c862e8117 0x19ec06c86f9000a 0xad427e85ab0ae6 0x54276871107fe) (w 0x46008803f09e6 0x16400880b50d45 0x6ca00ac0110d46 0x5433d403f82b6)) (q (w 0xcac08282b2802b 0x2d402c40938652 0x1be204cc67b00b3 0x1b7c069409b8216) (w 0x61c258800d0e1e 0xacc020820f0136 0x1a8c05a80b3034a 0x5401c829b0022))) (q (q (w 0x19ec00886a307d2 0x13940a8808e802b 0xfa4016408f801a 0x5600886a3002a) (w 0x26e0e6800909c5 0x4435188210029 0x61c0908156802b 0x5fc2fd407f80fe)) (q (w 0x5600886a3002a 0x63204ec00d00fd 0x35c03140138026 0x1f404c409f82b2) (w 0x1a8c00a871105ae 0x1940d040118022 0x44000865c802b 0xcac0bd810e8023)))))) (q (q (q (q (q (w 0xb404740658662 0x64a03ec23b03c2 0x23e19782950242 0xb400f80b504e2) (w 0x28606381988133 0x1e42041c2730105 0x50c0ab80cd0186 0x1cb415940ad84e6)) (q (w 0xc7205bc0b504e2 0x19a2023c573008e 0x432680a902ce 0x2ee1f186508173) (w 0xcc03540bd8002 0xf8c34380c1804e 0x169c08d87fb009a 0x122412980eb07ea))) (q (q (w 0x9bc42440c58076 0xec062816904ae 0x31600880bd0152 0x192c0ba810b01dd) (w 0x3141ae80010197 0x38c05c83c70206 0x1ac013868a81ab 0xeb40ed81210216)) (q (w 0x46c3fd84d3009a 0x3ac1fa85a70b22 0xec244821f04a6 0x36c04580ce81af) (w 0x9c01980f10052 0xec12b826f01c6 0x47409e40278152 0x17cc2b9806f05d6)))) (q (q (q (w 0x1fdc2d085ab10ae 0x9c33387fb0546 0xfd40b980f70f3e 0x16ec244821f01a2) (w 0x2a401d825704de 0xce01d80c0804f 0xeb433b810b03b5 0xcc33382a30fee)) (q (w 0x9bc013811b009a 0xec06b816904ae 0x122406280d50152 0x2e40718103043e) (w 0x1b1a013c011078e 0x2a41f1866f00a2 0x2040354033817a 0x42403a81f10052))) (q (q (w 0x63400180090242 0x9c0c080330282 0xf8c312402781c6 0x1240644029804e) (w 0x1874137800f04ae 0x38c0b1803b0152 0x592007c0270052 0x13cc013c1750142)) (q (w 0x3e00780710053 0x85c02385890321 0x186a019c2b702de 0xcc008807302ba) (w 0x4406880b9001e 0xce1f186d0801f 0xc4340810701b5 0x3442c485390362))))) (q (q (q (q (w 0xbc37f4031843e 0x12c400e402f8d02 0x42c001805f075a 0x198c0178032803b) (w 0x16dc0b581748077 0x141408080e109da 0xec022805501d2 0xee000800f01c6)) (q (w 0x11e27984eb0cc5 0x1c2024c00d00f1 0x3c00080470076 0x18d427681628077) (w 0x5bc018844e808f 0x1c2018c0110916 0x2a4018404d89e6 0x1aa438d80010cc6))) (q (q (w 0xc601d800f01c6 0xc601884ed004d 0xc201dc10b0dfd 0x3c023800f0016) (w 0x3e0f1804c8017 0x1c400cc1790031 0x3a005c00b00c2 0xa62007c13b0aca)) (q (w 0xc60c280850112 0x1c400083e30195 0x11340fd8020808f 0x14e43af861f004a) (w 0x16ac2d380d30ae6 0x14043fa81370266 0xf8c10f8489029a 0x442010c2b907fe)))) (q (q (q (w 0x9bc02880c70486 0x1b1c08583810cde 0x4c404a402587c6 0x1214004820f10ae) (w 0x340e8808709ca 0x8408180250282 0x3c00582b907fe 0x26023801100e2)) (q (w 0x1a4c0c980850d01 0x9615084ed0216 0x28c2b885330039 0x64c174820d062e) (w 0x5b40858025032a 0x124081401d843e 0x2c004801d09da 0xca004c047001e))) (q (q (w 0x8401780110042 0x1140c08011006e 0x1c4007800b0012 0x1c41f28007008e) (w 0x2400c80290013 0x1874050862a8013 0x57c0be400b8012 0x26004800b0bbe)) (q (w 0x58a005c08b02f9 0x11dc0f1400f82ba 0x660c780710012 0x6fc01e807b048d) (w 0x77400b81f5042a 0x39c0c340178086 0xf940a78006803b 0x9ec00b402180e2))))))) (q (q (q (q (q (q (w 0x2ac3378165002f 0xf8c0858381000a 0x86004802100e2 0x1a012c06100e1) (w 0x8603883e50042 0x13ea014c14f0011 0xadc248833d0b0e 0x19bc0538016805f)) (q (w 0x15c0858381000a 0x6401780090052 0x1c4004808d0022 0x140dc80250042) (w 0x2403883e5000e 0x1c01384f3000b 0x1427980228013 0x16004800101a2))) (q (q (w 0x65c0548279013d 0x43c09081a08013 0xe402c40178082 0x5405f80f88033) (w 0x3340a287910062 0x2d4197832b015a 0x56016815904e6 0xb409281510025)) (q (w 0x9e4032401382b2 0x8601c802d02b2 0x4e0bd81b70025 0x66c049827302c9) (w 0x14010802d0122 0x10405782048047 0x56423f864b04e6 0x4ac06940258042)))) (q (q (q (w 0x29404140278242 0x94000864b0cc2 0x4401080230336 0x5a010c007000a) (w 0x177c00bc27302b2 0x1a02011c02d0c3a 0x8c0108007002e 0x19fa00bc005005a)) (q (w 0x2d403480130252 0x5c0b7800503ce 0x2432540138022 0xcac14d81288013) (w 0xb4000800900da 0x5c0b7800502b2 0x1f82010c0130022 0x440b784910576))) (q (q (w 0x65c04e86608047 0x8c00482730656 0x140ac802d0042 0x49a004c013002e) (w 0x42c33b4021857e 0x48426c80968047 0x9e40da815700fe 0x18a012c64b0cfe)) (q (w 0x55c03b80370162 0xe6c0ff80c300d6 0x9cc00a832f0166 0x240108001004a) (w 0x5c01680110026 0x1c007800502b2 0x1c01a86808013 0x19da004c0050012))))) (q (q (q (q (w 0x5da005c0090016 0x14016800b0032 0x2d433340098012 0x3ac2d3805d03ce) (w 0x12c40c5849102de 0xb407585910036 0x2d4011400b82de 0x340db809a8027)) (q (w 0x56c009867f02a2 0xb405a817b024a 0x2c33f40158016 0x61c00680050022) (w 0x1400a802d0046 0x13c37e40178022 0x1400a800b0216 0x19a00cc0090022))) (q (q (w 0x433080b303f2 0x540c3800b0dfa 0x640c3800d005a 0x140168015002e) (w 0x2600780110012 0x684340400b8076 0x1401680090016 0x2e01681928013)) (q (w 0xcac1948147048d 0x3e0098004801b 0x652009c27702c9 0x16a429984cd0962) (w 0xc1fa83ad0a02 0x4c01f829b04be 0xb4008802b0912 0x4940ad80b50012)))) (q (q (q (w 0x2403e800f000a 0x1f40154003800a 0x7c009832e801f 0xa54090800a802b) (w 0x592005c02d002a 0x9c14a40158272 0x14016832f041e 0x4424480030012)) (q (w 0x8c00e4011857e 0x4c00a80110566 0x24002802d0016 0x24002800f0006) (w 0x8ec008802a8007 0x9c405b804101ca 0x2400280030132 0x2dc04740038d02))) (q (q (w 0x2400180b504e2 0x592001c005005a 0xc3b0800504f2 0x2e02981748013) (w 0x9ac002802d016a 0x4a004c0050012 0x26002800904e2 0x62a007c19b0009)) (q (w 0x3a006c02d001a 0x14006800f89da 0xa004c0090006 0x2416b800b001e) (w 0xe0018005005a 0x1600183df00e1 0x1964004c21b0ca1 0x52c001800107ce)))))) (q (q (w 0x13cc002400b82ca 0xfa400140058016 0x240b24005800a 0xfa42f183e702ea) (w 0x16a004c0030002 0xc00383df09e6 0xc1f480050012 0xa002c4ef0007)) (q (w 0x1e0b2800389e2 0x2d413987e502e9 0x32a003c171000e 0x2ec002804b06ba) (w 0x400280710c9a 0x18171000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h59 h60 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u64 := (R u60 (R u59 (R u44 Z3058 44) 59) 60)
  have u52 := (R u60 (R u59 (R u44 Z3060 44) 59) 60)
  have u28 := (R u60 (R u59 (R u44 Z3062 44) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2366292 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1163 71),Z2356,Z3958⟩,⟨Z386,(R Z1445 u124 124),(R u101 Z2742 101),(R Z4048 u27 27)⟩,⟨Z653,Z1589,(R (R Z3184 u58 58) u64 64),(R (R Z4146 u43 43) u63 63)⟩,⟨Z901,(R u101 Z1896 101),Z3756,Z901⟩⟩,⟨⟨(R u65 Z71 65),Z1202,Z2380,Z3984⟩,⟨Z470,Z1503,Z2793,Z4072⟩,⟨(R u71 Z736 71),Z1639,Z3300,(R u71 Z736 71)⟩,⟨Z954,(R u37 (R u7 Z1962 7) 37),Z3873,Z954⟩⟩,⟨⟨Z185,Z1231,(R Z2483 u108 108),Z4008⟩,⟨Z523,Z1527,Z2843,(R Z4102 u63 63)⟩,⟨Z788,Z1729,Z3335,Z788⟩,⟨Z1023,Z2057,Z3910,Z1023⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1389 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z4030⟩,⟨(R Z597 u108 108),Z1545,Z2907,(R Z4123 u51 51)⟩,⟨(R u65 Z840 65),(R u44 Z1833 44),Z3566,(R u65 Z840 65)⟩,⟨Z1107,(R u44 Z2236 44),Z3941,Z1107⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1172 71),Z2365,Z3965⟩,⟨(R u65 Z424 65),(R (R Z1470 u25 25) u61 61),Z2764,Z4056⟩,⟨Z687,Z1594,Z3247,Z4151⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z3783,Z906⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1213,Z2414,Z3990⟩,⟨Z478,Z1507,Z2799,Z4077⟩,⟨(R u71 Z746 71),Z1654,Z3310,(R u71 Z746 71)⟩,⟨Z970,(R u101 (R u71 Z1999 71) 101),Z3877,Z970⟩⟩,⟨⟨Z285,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2487 u108 108),(R Z4016 u63 63)⟩,⟨Z535,Z1532,Z2857,Z4107⟩,⟨Z795,Z1750,Z3384,Z795⟩,⟨Z1054,(R u44 Z2128 44),Z3921,Z1054⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1393 u89 89) u123 123),Z2674,(R Z4035 u27 27)⟩,⟨Z605,Z1553,(R u122 (R u121 Z2977 121) 122),(R Z4132 u43 43)⟩,⟨Z864,(R Z1866 u108 108),Z3593,Z864⟩,⟨Z1115,(R u60 (R u44 Z2242 44) 60),Z3945,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1187,Z2369,Z3973⟩,⟨Z446,(R (R Z1495 u89 89) u125 125),Z2771,(R Z4060 u51 51)⟩,⟨Z697,Z1604,(R (R Z3260 u123 123) u125 125),Z4156⟩,⟨Z914,(R u101 Z1934 101),Z3828,Z914⟩⟩,⟨⟨Z141,Z1220,Z2427,(R Z3994 u51 51)⟩,⟨Z482,Z1512,Z2806,(R Z4087 u43 43)⟩,⟨Z758,Z1658,Z3317,Z758⟩,⟨(R (R Z996 u28 28) u52 52),Z2048,Z3896,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z289,(R (R Z1314 u28 28) u58 58),(R (R (R Z2565 u49 49) u52 52) u58 58),Z4022⟩,⟨Z546,Z1536,(R (R Z2884 u52 52) u64 64),Z4112⟩,⟨Z799,Z1762,Z3412,Z799⟩,⟨(R Z1070 u69 69),Z2214,Z3925,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z362 71),Z1425,Z2680,(R Z4039 u27 27)⟩,⟨Z631,Z1580,(R u122 (R u121 Z2981 121) 122),Z4136⟩,⟨Z879,(R u37 Z1873 37),Z3617,Z879⟩,⟨Z1125,(R u101 Z2317 101),Z3949,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1195,Z2374,Z3980⟩,⟨Z459,(R (R Z1499 u89 89) u125 125),Z2786,Z4067⟩,⟨Z702,(R (R Z1629 u28 28) u64 64),Z3293,(R (R Z4161 u51 51) u63 63)⟩,⟨Z945,(R u101 Z1939 101),Z3854,Z945⟩⟩,⟨⟨Z179,Z1225,Z2464,Z3999⟩,⟨Z488,Z1516,Z2836,Z4092⟩,⟨Z774,Z1712,Z3325,Z774⟩,⟨Z1019,Z2053,Z3904,Z1019⟩⟩,⟨⟨(R u7 Z315 7),Z1372,Z2626,(R Z4026 u43 43)⟩,⟨Z593,Z1540,Z2895,(R Z4116 u43 43)⟩,⟨Z803,Z1814,Z3512,Z803⟩,⟨Z1076,(R (R Z2221 u108 108) u123 123),Z3936,Z1076⟩⟩,⟨⟨(R u71 Z367 71),Z1432,Z2692,(R Z4043 u27 27)⟩,⟨(R Z647 u69 69),Z1584,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4141 u43 43)⟩,⟨Z892,(R u101 Z1889 101),Z3663,Z892⟩,⟨(R u7 Z1146 7),Z2341,Z3953,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1165 71),Z2358,(R Z3959 u63 63)⟩,⟨(R u1 Z392 1),(R Z1446 u124 124),(R (R Z2748 u113 113) u125 125),(R (R Z4049 u27 27) u63 63)⟩,⟨Z680,Z1590,(R u122 Z3203 122),Z4147⟩,⟨Z902,(R u101 Z1898 101),Z3776,Z902⟩⟩,⟨⟨Z87,Z1209,Z2381,Z3986⟩,⟨Z472,Z1504,Z2794,Z4073⟩,⟨(R u71 Z739 71),Z1649,Z3304,(R u71 Z739 71)⟩,⟨Z958,(R u37 (R u7 Z1974 7) 37),Z3874,Z958⟩⟩,⟨⟨Z187,Z1233,(R Z2484 u108 108),(R Z4009 u43 43)⟩,⟨Z525,Z1528,Z2845,Z4103⟩,⟨Z790,Z1732,Z3339,Z790⟩,⟨Z1038,Z2059,Z3914,Z1038⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1390 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z4032⟩,⟨(R Z598 u108 108),Z1546,Z2909,Z4129⟩,⟨(R u65 Z843 65),Z1845,Z3568,(R u65 Z843 65)⟩,⟨Z1108,(R u60 (R u44 Z2237 44) 60),Z3942,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1174 71),Z2366,Z3968⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1472 u25 25) u61 61),Z2766,(R Z4057 u43 43)⟩,⟨Z691,Z1595,Z3257,(R Z4152 u63 63)⟩,⟨Z907,(R u37 Z1906 37),Z3823,Z907⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1215,Z2415,(R Z3991 u43 43)⟩,⟨Z479,Z1509,Z2800,(R Z4078 u63 63)⟩,⟨(R u71 Z748 71),Z1655,(R Z3311 u124 124),(R u71 Z748 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),Z3879,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z286,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2560,(R Z4017 u27 27)⟩,⟨Z538,Z1533,Z2859,Z4108⟩,⟨Z796,Z1751,Z3385,Z796⟩,⟨Z1056,(R u44 Z2130 44),Z3922,Z1056⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1421,Z2676,(R Z4036 u27 27)⟩,⟨Z609,Z1555,(R u122 (R u121 Z2978 121) 122),Z4133⟩,⟨Z873,Z1867,Z3610,Z873⟩,⟨Z1121,(R u60 (R u44 Z2243 44) 60),Z3946,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1189,Z2370,(R Z3975 u51 51)⟩,⟨Z452,(R (R Z1496 u89 89) u125 125),Z2780,Z4063⟩,⟨Z698,Z1605,(R Z3262 u123 123),(R Z4157 u63 63)⟩,⟨Z916,(R u101 Z1935 101),Z3829,Z916⟩⟩,⟨⟨Z161,Z1222,Z2432,Z3995⟩,⟨Z483,Z1513,(R (R Z2832 u51 51) u63 63),(R Z4088 u43 43)⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),Z3318,Z761⟩,⟨Z1011,Z2049,Z3899,Z1011⟩⟩,⟨⟨Z290,(R u122 Z1329 122),(R (R Z2567 u52 52) u58 58),Z4023⟩,⟨(R u44 Z559 44),Z1537,(R (R Z2885 u52 52) u64 64),(R Z4113 u63 63)⟩,⟨Z800,Z1763,Z3469,Z800⟩,⟨(R Z1072 u69 69),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3926,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z364 71),Z1426,Z2683,(R Z4040 u27 27)⟩,⟨Z632,Z1581,(R u122 (R u121 Z2982 121) 122),Z4138⟩,⟨Z882,(R u37 Z1879 37),Z3619,Z882⟩,⟨Z1126,(R (R Z2325 u105 105) u125 125),Z3950,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1197,Z2375,Z3981⟩,⟨Z462,Z1500,Z2788,Z4069⟩,⟨Z704,(R Z1630 u64 64),Z3294,Z4163⟩,⟨Z947,(R u101 Z1940 101),Z3861,Z947⟩⟩,⟨⟨Z180,Z1226,Z2465,(R Z4000 u27 27)⟩,⟨Z490,Z1518,Z2837,(R Z4094 u51 51)⟩,⟨Z777,Z1724,Z3328,Z777⟩,⟨Z1020,Z2054,(R Z3905 u27 27),Z1020⟩⟩,⟨⟨(R u7 Z316 7),Z1373,Z2627,Z4027⟩,⟨(R Z594 u108 108),Z1541,Z2898,(R Z4117 u43 43)⟩,⟨Z804,Z1817,Z3515,Z804⟩,⟨Z1103,(R (R Z2222 u105 105) u123 123),(R Z3938 u63 63),Z1103⟩⟩,⟨⟨(R u71 Z368 71),Z1434,Z2700,(R Z4044 u27 27)⟩,⟨(R Z649 u69 69),Z1585,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4142 u43 43) u51 51)⟩,⟨Z894,(R u101 Z1891 101),Z3665,Z894⟩,⟨(R u7 Z1149 7),Z2345,Z3954,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1167 71),Z2359,(R Z3963 u27 27)⟩,⟨(R u65 Z415 65),(R Z1468 u25 25),Z2753,Z4050⟩,⟨Z682,Z1591,(R Z3208 u125 125),(R Z4148 u51 51)⟩,⟨Z904,(R u101 Z1899 101),Z3778,Z904⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1210,Z2409,Z3987⟩,⟨Z473,Z1505,Z2795,(R Z4074 u51 51)⟩,⟨(R u71 Z742 71),Z1650,Z3305,(R u71 Z742 71)⟩,⟨Z961,(R u101 (R u71 Z1988 71) 101),Z3875,Z961⟩⟩,⟨⟨Z190,Z1288,Z2485,Z4010⟩,⟨Z526,Z1529,Z2850,Z4105⟩,⟨Z791,Z1734,Z3353,Z791⟩,⟨Z1051,Z2060,Z3915,Z1051⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1391 u89 89) u123 123),(R Z2645 u123 123),(R Z4033 u63 63)⟩,⟨Z599,Z1550,Z2910,(R Z4130 u63 63)⟩,⟨(R u65 Z849 65),Z1848,Z3570,(R u65 Z849 65)⟩,⟨Z1109,(R u60 (R u44 Z2239 44) 60),(R Z3943 u27 27),Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1175 71),Z2367,Z3971⟩,⟨Z440,Z1487,Z2768,Z4058⟩,⟨Z693,Z1597,(R (R Z3258 u123 123) u125 125),(R Z4153 u51 51)⟩,⟨Z909,(R u101 Z1932 101),Z3824,Z909⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1217,Z2418,Z3992⟩,⟨Z480,Z1510,Z2802,Z4080⟩,⟨(R u71 Z751 71),Z1656,(R Z3312 u124 124),(R u71 Z751 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z2011,Z3881,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z287,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z2562 u49 49) u52 52) u58 58),Z4019⟩,⟨Z541,Z1534,(R (R Z2880 u52 52) u64 64),(R Z4109 u51 51)⟩,⟨Z797,Z1753,Z3386,Z797⟩,⟨Z1058,(R u122 Z2162 122),(R Z3923 u43 43),Z1058⟩⟩,⟨⟨(R u7 Z339 7),Z1422,Z2677,(R Z4037 u27 27)⟩,⟨Z628,Z1556,(R u122 (R u121 Z2979 121) 122),Z4134⟩,⟨Z875,(R Z1868 u108 108),Z3615,Z875⟩,⟨Z1123,(R u101 Z2304 101),Z3947,Z1123⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1191,Z2371,Z3978⟩,⟨Z454,(R Z1497 u125 125),Z2781,(R Z4064 u63 63)⟩,⟨Z699,Z1606,(R (R Z3263 u123 123) u125 125),(R Z4158 u51 51)⟩,⟨Z917,(R u101 Z1936 101),Z3830,Z917⟩⟩,⟨⟨Z163,Z1223,Z2435,Z3997⟩,⟨Z484,Z1514,Z2833,Z4089⟩,⟨Z770,(R u101 (R u65 Z1692 65) 101),Z3321,Z770⟩,⟨Z1017,Z2051,Z3900,Z1017⟩⟩,⟨⟨Z293,(R u122 Z1330 122),(R u122 Z2578 122),Z4024⟩,⟨(R u44 Z564 44),Z1538,Z2887,Z4114⟩,⟨Z801,Z1799,Z3501,Z801⟩,⟨(R Z1073 u69 69),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3928,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),Z1428,Z2685,(R Z4041 u27 27)⟩,⟨Z635,Z1582,(R (R u122 Z2998 122) u124 124),(R Z4139 u63 63)⟩,⟨Z884,(R u37 Z1880 37),Z3620,Z884⟩,⟨Z1127,Z2329,Z3951,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1199,Z2376,(R Z3982 u27 27)⟩,⟨Z467,Z1501,Z2791,Z4070⟩,⟨(R u7 Z707 7),(R (R Z1632 u28 28) u64 64),Z3298,(R Z4164 u63 63)⟩,⟨Z948,(R u101 Z1941 101),Z3866,Z948⟩⟩,⟨⟨Z181,Z1227,Z2476,Z4002⟩,⟨Z491,Z1519,Z2839,Z4100⟩,⟨Z780,Z1726,Z3331,Z780⟩,⟨Z1021,Z2055,(R Z3906 u27 27),Z1021⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1384,Z2639,Z4028⟩,⟨(R Z595 u108 108),Z1542,Z2901,Z4118⟩,⟨Z811,Z1818,Z3563,Z811⟩,⟨Z1105,(R u44 Z2234 44),Z3939,Z1105⟩⟩,⟨⟨(R u71 Z369 71),Z1437,(R u101 Z2729 101),(R (R Z4045 u27 27) u51 51)⟩,⟨(R Z651 u69 69),Z1586,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4143 u43 43)⟩,⟨Z895,(R u101 Z1892 101),Z3689,Z895⟩,⟨(R u71 Z1158 71),Z2346,(R Z3955 u51 51),(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1169 71),Z2362,Z3964⟩,⟨(R u65 Z418 65),(R (R Z1469 u25 25) u61 61),Z2758,Z4053⟩,⟨Z685,Z1592,Z3246,Z4149⟩,⟨Z905,(R u101 Z1901 101),Z3780,Z905⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1212,Z2411,Z3989⟩,⟨Z477,Z1506,Z2798,Z4075⟩,⟨(R u71 Z745 71),Z1653,Z3306,(R u71 Z745 71)⟩,⟨Z964,(R u101 (R u71 Z1997 71) 101),Z3876,Z964⟩⟩,⟨⟨Z284,(R (R Z1309 u25 25) u28 28),(R Z2486 u108 108),Z4015⟩,⟨Z529,Z1531,Z2856,(R Z4106 u43 43)⟩,⟨Z794,Z1749,Z3382,Z794⟩,⟨Z1053,Z2117,Z3916,Z1053⟩⟩,⟨⟨(R u71 Z328 71),(R Z1392 u123 123),(R (R Z2646 u113 113) u123 123),(R Z4034 u27 27)⟩,⟨Z602,Z1551,Z2911,(R Z4131 u63 63)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1865 u108 108),Z3589,(R (R Z859 u89 89) u113 113)⟩,⟨Z1112,(R u60 (R u44 Z2240 44) 60),Z3944,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2368,(R Z3972 u43 43)⟩,⟨Z443,(R Z1494 u89 89),Z2770,Z4059⟩,⟨Z696,Z1598,(R (R Z3259 u123 123) u125 125),Z4154⟩,⟨Z912,(R u101 Z1933 101),Z3827,Z912⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1219,Z2420,Z3993⟩,⟨Z481,Z1511,Z2804,Z4086⟩,⟨Z754,Z1657,(R Z3316 u124 124),Z754⟩,⟨(R (R Z995 u28 28) u52 52),Z2033,Z3895,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z288,(R (R Z1313 u25 25) u58 58),(R (R (R Z2563 u49 49) u52 52) u58 58),Z4021⟩,⟨Z545,Z1535,(R (R Z2881 u52 52) u64 64),Z4110⟩,⟨Z798,Z1754,Z3390,Z798⟩,⟨Z1064,(R (R Z2165 u105 105) u108 108),(R Z3924 u43 43),Z1064⟩⟩,⟨⟨(R u7 Z343 7),Z1423,Z2679,(R Z4038 u27 27)⟩,⟨Z629,(R (R Z1579 u27 27) u63 63),(R u122 (R u121 Z2980 121) 122),(R Z4135 u51 51)⟩,⟨Z877,(R Z1869 u108 108),Z3616,Z877⟩,⟨Z1124,(R u101 Z2311 101),Z3948,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1193,Z2373,(R Z3979 u63 63)⟩,⟨Z456,(R (R Z1498 u89 89) u125 125),Z2783,Z4066⟩,⟨Z701,(R (R Z1628 u28 28) u64 64),Z3292,(R Z4160 u51 51)⟩,⟨(R (R Z943 u27 27) u51 51),(R u101 Z1937 101),Z3832,(R (R Z943 u27 27) u51 51)⟩⟩,⟨⟨Z178,Z1224,Z2463,(R Z3998 u63 63)⟩,⟨Z485,Z1515,Z2834,Z4090⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z3322,Z772⟩,⟨Z1018,Z2052,Z3902,Z1018⟩⟩,⟨⟨(R u7 Z306 7),(R Z1335 u89 89),(R Z2590 u113 113),Z4025⟩,⟨Z573,Z1539,Z2888,Z4115⟩,⟨Z802,Z1813,Z3509,Z802⟩,⟨(R Z1075 u69 69),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3930 u51 51),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1431,Z2686,(R (R Z4042 u27 27) u43 43)⟩,⟨Z637,Z1583,Z3158,(R Z4140 u43 43)⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),Z3632,Z891⟩,⟨Z1128,Z2339,(R Z3952 u43 43),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1200,Z2378,Z3983⟩,⟨Z469,Z1502,Z2792,(R Z4071 u43 43)⟩,⟨(R u7 Z713 7),Z1637,Z3299,(R Z4167 u63 63)⟩,⟨Z952,Z1957,Z3868,Z952⟩⟩,⟨⟨Z184,Z1228,(R Z2482 u108 108),Z4004⟩,⟨Z522,Z1520,Z2841,(R Z4101 u63 63)⟩,⟨Z787,Z1728,Z3333,Z787⟩,⟨Z1022,Z2056,Z3908,Z1022⟩⟩,⟨⟨(R u71 Z319 71),(R Z1388 u89 89),(R (R Z2641 u113 113) u123 123),(R Z4029 u51 51)⟩,⟨(R Z596 u108 108),Z1543,Z2906,Z4119⟩,⟨(R u1 Z817 1),(R u44 Z1829 44),Z3564,(R u1 Z817 1)⟩,⟨Z1106,(R u60 (R u44 Z2235 44) 60),Z3940,Z1106⟩⟩,⟨⟨(R u71 Z370 71),(R Z1444 u124 124),(R u101 Z2736 101),(R Z4046 u27 27)⟩,⟨Z652,Z1588,(R (R Z3183 u58 58) u61 61),(R Z4145 u43 43)⟩,⟨Z897,(R u101 Z1895 101),Z3696,Z897⟩,⟨(R u71 Z1161 71),Z2348,Z3956,(R u71 Z1161 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
