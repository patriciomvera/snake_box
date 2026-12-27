import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2459422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (lf 1400875) (lf 876623) (lf 1925227)) (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 6241820741) (lf 811091)) (node (node (lf 102814874558611) (lf 13893025846) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 105181121531399715324264476) (lf 141304224653501)) (node (node (lf 864779649745649808) (lf 15034081376) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691421873) (lf 15772475619) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 5436448781) (lf 7315742821)) (node (node (lf 14027202705) (lf 548888) (lf 14027202705) (lf 14027202705)) (lf 12684927125) (lf 999917328870719638) (lf 1040503)) (node (node (lf 121508719763613) (lf 125356808634426) (lf 121508719763613) (lf 121508719763613)) (lf 16980091037) (lf 139103053652125) (lf 141304358985919)) (node (node (lf 6778298403) (lf 125358687682646) (lf 6778298403) (lf 6778298403)) (lf 581699) (lf 1062977070777794724) (lf 3408183))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 663631) (lf 130307833233612)) (node (node (lf 117108525670547) (lf 10469531676) (lf 117108525670547) (lf 117108525670547)) (lf 135802505339063) (lf 696345) (lf 2056315)) (node (node (lf 86441664369572614550798358) (lf 13423370312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705567) (lf 140202699612375) (lf 141304291885248)) (node (lf 56628540153895) (lf 125907571875973) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 112159850864772) (lf 10470088732) (lf 112159850864772) (lf 112159850864772)) (lf 401425) (lf 123709085556937) (lf 7449976913)) (node (node (lf 100615985488019) (lf 13087604776) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 14967070875) (lf 17114816699)) (node (node (lf 53330676293663) (lf 17046683715) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866527) (lf 141302345474209) (lf 3227913)) (node (lf 8486285992611741450374) (lf 44535120437257) (lf 860261) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 1794253) (lf 109412288176133265261609002)) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (lf 1466515) (lf 121510330671253) (lf 2056439)) (node (node (lf 981871590655615122) (lf 125356540198966) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362575901) (lf 139103053766869) (lf 1153060609606910140)) (node (node (lf 11208532131) (lf 15436734566) (lf 11208532131) (lf 11208532131)) (lf 141300197744825) (lf 1876069) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (lf 3154468903) (lf 100344827939109294114897932) (lf 8389501029)) (node (node (lf 82814444134824463330082835) (lf 1695768) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366039732372) (lf 9076798001593970114710) (lf 8523800679)) (node (node (lf 8117414157133615939724) (lf 12885450816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244527) (lf 9298154428528259072156) (lf 140203773386943)) (node (node (lf 6778298373) (lf 125359358771296) (lf 6778298373) (lf 6778298373)) (lf 1728707) (lf 108203214782563847118798886) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 1712335) (lf 7449960551)) (node (node (lf 14295474325) (lf 13892812828) (lf 14295474325) (lf 14295474325)) (lf 105015642742935) (lf 1794139) (lf 8389615675)) (node (node (lf 14966595743) (lf 14227767363) (lf 14966595743) (lf 14966595743)) (lf 106115691405487) (lf 9371950412022486253726) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 3211591))) (node (node (node (lf 647199) (lf 12214919222) (lf 647199) (lf 647199)) (lf 4362477585) (lf 1728595) (lf 7315726385)) (node (node (lf 963857191810515078) (lf 116559507521576) (lf 963857191810515078) (lf 963857191810515078)) (lf 105016045559979) (lf 68725987057755) (lf 2072701)) (node (node (lf 53330676293661) (lf 116561655005256) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751483038) (lf 9445746397716005126304) (lf 3244303)) (node (lf 57727649128487) (lf 128106595147973) (lf 7047258153) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (lf 128654538793122) (lf 1794243) (lf 15906726059)) (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (lf 12550824099) (lf 990909030104334484) (lf 2056419)) (node (node (lf 51129505521691) (lf 105565599039546) (lf 51129505521691) (lf 51129505521691)) (lf 12953559227) (lf 139103322218709) (lf 2089087)) (node (node (lf 11476983971) (lf 17047347326) (lf 11476983971) (lf 11476983971)) (lf 141300197630113) (lf 13134568226422339960868) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 14832738501) (lf 1024109)) (node (node (lf 10403111059) (lf 15301640216) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 794711) (lf 7986667575)) (node (node (lf 2214846491) (lf 13893107776) (lf 2214846491) (lf 2214846491)) (lf 35738356211743) (lf 69825498701855) (lf 9445881521099197104318)) (node (node (lf 11342749829) (lf 126459138850916) (lf 11342749829) (lf 11342749829)) (lf 55531042086981) (lf 128108608643271) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 1712209) (lf 8523735087)) (node (node (lf 17044108140563) (lf 125354795368476) (lf 17044108140563) (lf 17044108140563)) (lf 9076626847213796245654) (lf 6241869851) (lf 8255266875)) (node (node (lf 12819095703) (lf 15033172035) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 53332555735073) (lf 3285391)) (node (lf 100617059377319) (lf 127008023060679) (lf 7047274597) (lf 3195211))) (node (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (lf 97318457376912) (lf 14698586323) (lf 1657385143260282928)) (node (node (lf 10330320810210796666888) (lf 126455112319016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150620029098) (lf 68725987057749) (lf 14020088513050138345532)) (node (node (lf 87046200935750735069642768) (lf 126457259802696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356260913) (lf 6913040483) (lf 3358995)) (node (lf 10920940892388331913224) (lf 8560226109437932765320) (lf 7047028777) (lf 3293535)))) (node (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365925) (lf 1679437) (lf 15772442795)) (node (node (lf 11879456905) (lf 11274616856) (lf 11879456905) (lf 11879456905)) (lf 12013838485) (lf 103367511432038389123694614) (lf 1859763)) (node (node (lf 103914654638235) (lf 13893058618) (lf 103914654638235) (lf 103914654638235)) (lf 16980091067) (lf 139103322218653) (lf 14093884496544902398014)) (node (node (lf 8338730055520019054755) (lf 126458065109076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9445602264933595480224) (lf 1062977070778040516) (lf 3440941))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 16040468655) (lf 14832738445) (lf 8389501005)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 11437512784544503480342) (lf 712729) (lf 16577781975)) (node (node (lf 2080595991) (lf 125357211287616) (lf 2080595991) (lf 2080595991)) (lf 34638576148527) (lf 140202833862875) (lf 141304359002305)) (node (node (lf 1026913085091496068) (lf 139653412798566) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 125907840344261) (lf 128108608413863) (lf 3473729))) (node (node (node (lf 1946263557) (lf 3539327) (lf 1946263557) (lf 1946263557)) (lf 3288670225) (lf 6510223433) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 100066832859176) (lf 47832446984211) (lf 47832446984211)) (lf 12416639145) (lf 16846135515) (lf 16980599003)) (node (node (lf 18144022470681) (lf 15435874371) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309487) (lf 123710025212065) (lf 3482023)) (node (lf 127005338427555) (lf 1646665) (lf 7047274537) (lf 3342667))) (node (node (node (lf 1433735) (lf 1105999) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 14698569875) (lf 974947)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 9224227823600260169882) (lf 68725718556701) (lf 141304224768189)) (node (node (lf 106113677893777) (lf 14228774996) (lf 106113677893777) (lf 106113677893777)) (lf 1441187619047702560) (lf 6913024035) (lf 3326235)) (node (lf 8560118009301034123428) (lf 647245) (lf 128108474212521) (lf 3514795))))) (node (node (node (node (node (lf 286727) (lf 3539301) (lf 286727) (lf 286727)) (lf 3959808043) (lf 12175328519692063703106) (lf 7449976939)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 1499315) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 4094124061) (lf 123709890978005) (lf 141304224522429)) (node (node (lf 1008894837821505680) (lf 15301640271) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115691421857) (lf 15504007331) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 6241755205) (lf 8389501035)) (node (node (lf 7674638256168252833928) (lf 1597464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366442500260) (lf 1108007568553951382) (lf 974951)) (node (node (lf 6936696433977169445004) (lf 126456320278586) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1135012671898730652) (lf 9298167940976811344076) (lf 141304358887615)) (node (node (lf 2751766533) (lf 126458199326806) (lf 2751766533) (lf 2751766533)) (lf 811075) (lf 1892455) (lf 3424567))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 647239) (lf 138554371817676)) (node (node (lf 14295408787) (lf 13087506460) (lf 14295408787) (lf 14295408787)) (lf 101717107859607) (lf 794697) (lf 8523849851)) (node (node (lf 10805829787) (lf 1695811) (lf 10805829787) (lf 10805829787)) (lf 69823216672815) (lf 140202699579551) (lf 141304291655872)) (node (lf 56628540203047) (lf 125908377247941) (lf 9076870068535266394310) (lf 3195205))) (node (node (node (lf 112160656171140) (lf 11274616839) (lf 112160656171140) (lf 112160656171140)) (lf 35737416572945) (lf 114912724066449) (lf 7449976881)) (node (node (lf 118209782145171) (lf 109962437656616) (lf 118209782145171) (lf 118209782145171)) (lf 34638576050203) (lf 14698569883) (lf 16846250171)) (node (node (lf 35736342732825) (lf 17047249022) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833775) (lf 1153045214564942032) (lf 3326217)) (node (lf 8486322024707362447494) (lf 4899512329) (lf 7047258185) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 1925325) (lf 16040960235)) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (lf 12550856883) (lf 120960574963908) (lf 2023651)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389140541) (lf 121510733455517) (lf 1153060609606779068)) (node (node (lf 11476967587) (lf 16912449615) (lf 11476967587) (lf 11476967587)) (lf 106115557105825) (lf 13134568226422340206660) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (lf 7449468971) (lf 14027432133) (lf 7315693645)) (node (node (lf 10134659219) (lf 14227767320) (lf 10134659219) (lf 10134659219)) (lf 103366442385556) (lf 5839167561) (lf 8523800663)) (node (node (lf 8117414155484147122316) (lf 13087801408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244511) (lf 1826911) (lf 9445881521099734106334)) (node (node (lf 11342749859) (lf 126458870415456) (lf 11342749859) (lf 11342749859)) (lf 1859779) (lf 108203214755541699262988326) (lf 3391803))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719401) (lf 1695943) (lf 8523735147)) (node (node (lf 14295408773) (lf 116558702215196) (lf 14295408773) (lf 14295408773)) (lf 7010591510958326464662) (lf 6376104027) (lf 8523833451)) (node (node (lf 10671579287) (lf 14228676692) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 1843297) (lf 3195139)) (node (lf 96218610196643) (lf 1630279) (lf 9076870068535266164902) (lf 3227975))) (node (node (node (lf 647215) (lf 12482723847) (lf 647215) (lf 647215)) (lf 106114751783081) (lf 5704933395) (lf 1657385143260479568)) (node (node (lf 963870386419851398) (lf 117659019165736) (lf 963870386419851398) (lf 963870386419851398)) (lf 138001528627387) (lf 53332555816989) (lf 1711436586065690716)) (node (node (lf 35736342700049) (lf 117661166649416) (lf 35736342700049) (lf 35736342700049)) (lf 9371810785588483047582) (lf 1153045214564843680) (lf 3260687)) (node (lf 10920940892388331929636) (lf 110514274869385) (lf 860233) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 128655344124075) (lf 1925315) (lf 16040943843)) (node (node (lf 5436219409) (lf 17046683655) (lf 5436219409) (lf 5436219409)) (lf 12550824083) (lf 120960574849172) (lf 2056403)) (node (node (lf 85837127663781805736280084) (lf 13087752250) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187741) (lf 123709890928797) (lf 69827243663455)) (node (node (lf 15235080355) (lf 117661971955796) (lf 15235080355) (lf 15235080355)) (lf 7121298999747529801888) (lf 125909316706469) (lf 3424553))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (lf 11879702699) (lf 15906480325) (lf 893005)) (node (node (lf 12013723795) (lf 15435874328) (lf 12013723795) (lf 12013723795)) (lf 11437512784544503578662) (lf 6510272537) (lf 17114783975)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (lf 69823350956087) (lf 69825364451359) (lf 9445881518900173848766)) (node (node (lf 15369314469) (lf 138553766936676) (lf 15369314469) (lf 15369314469)) (lf 55531042021381) (lf 128108608643239) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 3441023) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719401) (lf 5436448841) (lf 110621361574202983892762670)) (node (node (lf 30238247673875) (lf 126454307012636) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651826838) (lf 6376087579) (lf 8255135803)) (node (node (lf 14966579351) (lf 15033983072) (lf 14966579351) (lf 14966579351)) (lf 140200686117047) (lf 12986944728738600452128) (lf 3318163)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 7047274597) (lf 3244363))) (node (node (node (lf 1433745) (lf 1597575) (lf 1433745) (lf 1433745)) (lf 105564995960976) (lf 14295916691) (lf 1657385142991847472)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 68725987057741) (lf 1711436585126035516)) (node (node (lf 106113677910173) (lf 138551887888456) (lf 106113677910173) (lf 106113677910173)) (lf 35738356162593) (lf 7181475939) (lf 3277079)) (node (lf 97318121824421) (lf 1044945627757707400) (lf 128108608659657) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 11068316686594471133196) (lf 5436448837) (lf 16846250155)) (node (node (lf 14026940553) (lf 12214255640) (lf 14026940553) (lf 14026940553)) (lf 12685090981) (lf 122609976631495) (lf 1728691)) (node (node (lf 86322065875085) (lf 116560715481146) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021021) (lf 139103053717709) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 9445602264933327044768) (lf 1062977070778040484) (lf 3457325))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 15906480269) (lf 139104127639781)) (node (node (lf 46730922074131) (lf 100066027552796) (lf 46730922074131) (lf 46730922074131)) (lf 93696104730988573316399126) (lf 794709) (lf 16577781943)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 140202833862871) (lf 141304358772929)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 112713432342661) (lf 131407143526599) (lf 3506497))) (node (node (node (lf 5167620109) (lf 196615) (lf 5167620109) (lf 5167620109)) (lf 401449) (lf 5436416017) (lf 1144045712696983758)) (node (node (lf 47832447049751) (lf 102265856147496) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719529) (lf 14832853147) (lf 16980598971)) (node (node (lf 35736342749213) (lf 15436636262) (lf 35736342749213) (lf 35736342749213)) (lf 105015911309471) (lf 123710025113761) (lf 3547567)) (node (lf 127005875298467) (lf 44535120453701) (lf 7047274569) (lf 3490125))) (node (node (node (lf 1433759) (lf 1695879) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 8043744303020015894674) (lf 974899)) (node (node (lf 10404368998033204142098) (lf 13087719478) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 68725718491165) (lf 139105067180253)) (node (node (lf 123705863938193) (lf 14362001487) (lf 123705863938193) (lf 123705863938193)) (lf 11806208975238779502624) (lf 15504023779) (lf 3391773)) (node (lf 8560118005452542083208) (lf 745549) (lf 128108541542568) (lf 3375461))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959775267) (lf 1695949) (lf 7315742763)) (node (node (lf 3288473613) (lf 15033171975) (lf 3288473613) (lf 3288473613)) (lf 1532083) (lf 121510330785941) (lf 679987)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 8389107771) (lf 139103322218715) (lf 139104127525053)) (node (node (lf 1335331) (lf 15302516836) (lf 1335331) (lf 1335331)) (lf 141300197744829) (lf 15772442787) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 5167947789) (lf 893035)) (node (node (lf 1204243) (lf 13422362648) (lf 1204243) (lf 1204243)) (lf 103366442500244) (lf 1108003719927611542) (lf 974935)) (node (node (lf 8117288054694580748428) (lf 138550948364346) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564735) (lf 8265136760400524181660) (lf 141304358756543)) (node (node (lf 6778331173) (lf 138552827412566) (lf 6778331173) (lf 6778331173)) (lf 1614019) (lf 61029942616103) (lf 3473719))) (node (node (node (lf 22541666164741) (lf 3441021) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 778319) (lf 138554371768524)) (node (node (lf 10537312389) (lf 109961632350236) (lf 10537312389) (lf 10537312389)) (lf 105015642841239) (lf 794649) (lf 8389615723)) (node (node (lf 10805829783) (lf 1597519) (lf 10805829783) (lf 10805829783)) (lf 69823216672799) (lf 8265145767599913156766) (lf 141304157438144)) (node (lf 88858040197222780681601030) (lf 125908377182341) (lf 9076870068535266394278) (lf 3227973))) (node (node (node (lf 385041) (lf 11275395112) (lf 385041) (lf 385041)) (lf 4362477609) (lf 123709085524113) (lf 7449944145)) (node (node (lf 118209782210711) (lf 11274936360) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 9224371956933029675162) (lf 16846119099)) (node (node (lf 53328528777241) (lf 13422420040) (lf 53328528777241) (lf 53328528777241)) (lf 140200551833759) (lf 1013431976714698912) (lf 3162383)) (node (lf 8486322024707295297670) (lf 5436416009) (lf 7047258153) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 1794255) (lf 15906726115)) (node (node (lf 5435957257) (lf 15435874311) (lf 5435957257) (lf 5435957257)) (lf 12282388643) (lf 120960574963860) (lf 2023635)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311901) (lf 139103053766813) (lf 1139548160517701820)) (node (node (lf 12013838499) (lf 16913129596) (lf 12013838499) (lf 12013838499)) (lf 141300197728433) (lf 13134568226422340206628) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 14832771277) (lf 893029)) (node (node (lf 10403094675) (lf 14362001432) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 712789) (lf 8523800631)) (node (node (lf 8117414157133615890572) (lf 109964048269376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956091) (lf 69825498701915) (lf 9445881521099734106302)) (node (node (lf 125905424130211) (lf 138553498501216) (lf 125905424130211) (lf 125905424130211)) (lf 1613893) (lf 108203214782563847118569510) (lf 3440955))) (node (node (node (lf 110510650499205) (lf 3359103) (lf 110510650499205) (lf 110510650499205)) (lf 4362477615) (lf 1827023) (lf 8523735143)) (node (node (lf 954848892909928580) (lf 117658213859356) (lf 954848892909928580) (lf 954848892909928580)) (lf 9076653869361651925158) (lf 6241869907) (lf 8523833435)) (node (node (lf 12819095707) (lf 14362001475) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 6510338081) (lf 3227907)) (node (lf 100616656707747) (lf 56630687899719) (lf 9076870067985174806694) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751733905) (lf 6107586579) (lf 1657385143260479536)) (node (node (lf 2214797335) (lf 123156577386536) (lf 2214797335) (lf 2214797335)) (lf 105015911276699) (lf 68725718605909) (lf 1711436586065690684)) (node (node (lf 53330676293657) (lf 123158724870216) (lf 53330676293657) (lf 53330676293657)) (lf 9371806279240076607646) (lf 1153045214430625952) (lf 3293455)) (node (lf 89464347790445215167578120) (lf 1044949476249747652) (lf 860201) (lf 3244383)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 7315267627) (lf 1925339) (lf 16846282987)) (node (node (lf 10805715085) (lf 17046757502) (lf 10805715085) (lf 10805715085)) (lf 12685041829) (lf 6376054807) (lf 2056371)) (node (node (lf 85837127663781805736280076) (lf 109963645616186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139101174472891) (lf 139103322218701) (lf 14093884496544902529118)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (lf 9445602264933595545776) (lf 130307766132901) (lf 3522857))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 11879702695) (lf 13758931085) (lf 8389501029)) (node (node (lf 14161240211) (lf 16912449560) (lf 14161240211) (lf 14161240211)) (lf 11437512784544503578646) (lf 712777) (lf 17114783959)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (node (lf 125905424130181) (lf 139653278580836) (lf 125905424130181) (lf 125905424130181)) (lf 97926090784102505085681668) (lf 131407277777095) (lf 3408193))) (node (node (node (lf 900799099506311300) (lf 3473791) (lf 900799099506311300) (lf 900799099506311300)) (lf 4362477615) (lf 6510223437) (lf 140203773485287)) (node (node (lf 30238650343447) (lf 138548935098396) (lf 30238650343447) (lf 30238650343447)) (lf 9076653868811560468630) (lf 14967087323) (lf 17114833147)) (node (node (lf 14966841503) (lf 15301640259) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 123710025212113) (lf 3326211)) (node (lf 127005875314855) (lf 8486430125394151096454) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 1695889) (lf 13422878792) (lf 1695889) (lf 1695889)) (lf 105564995911824) (lf 14698602707) (lf 1657384043480219696)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150619963546) (lf 68725987057693) (lf 141304224768237)) (node (node (lf 123705863954589) (lf 139651399532616) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238779502624) (lf 6778806307) (lf 3293463)) (node (lf 92919941079177) (lf 1044949476249747592) (lf 128108608659625) (lf 3342687)))) (node (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (lf 11068532865974057386020) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 11879587985) (lf 12482723864) (lf 11879587985) (lf 11879587985)) (lf 12685090965) (lf 118211661586583) (lf 1126035161941164210)) (node (node (lf 121506572230805) (lf 117660227125306) (lf 121506572230805) (lf 121506572230805)) (lf 12953559197) (lf 121510330736797) (lf 14093884494345342271550)) (node (node (lf 2751766563) (lf 139652204838996) (lf 2751766563) (lf 2751766563)) (lf 9445602263833815416992) (lf 1044961022799544484) (lf 3522861))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (lf 105015777091751) (lf 6510256153) (lf 16577650871)) (node (node (lf 6375596055) (lf 138551351017536) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 123710025162911) (lf 141304224555201)) (node (lf 30239321546787) (lf 125908377215173) (lf 131407143526567) (lf 3522881))) (node (node (node (lf 112710479126669) (lf 1105944) (lf 112710479126669) (lf 112710479126669)) (lf 4362477585) (lf 6510223377) (lf 1076488969238724782)) (node (node (lf 84023517438318590189256710) (lf 105564391079976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953526441) (lf 14967070931) (lf 17114816747)) (node (node (lf 35736342749209) (lf 16912449603) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866551) (lf 141302345490593) (lf 3383707)) (node (lf 127005875364007) (lf 4899528773) (lf 7047274537) (lf 3178833))) (node (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 1744981) (lf 1007715)) (node (node (lf 87421711769747) (lf 109963377180726) (lf 87421711769747) (lf 87421711769747)) (lf 4362575931) (lf 105180088500219139439820828) (lf 139105067180221)) (node (node (lf 123708011454621) (lf 14362992726) (lf 123708011454621) (lf 123708011454621)) (lf 1441187619047604256) (lf 15772459235) (lf 3522845)) (node (lf 8560118009301034123400) (lf 876621) (lf 128108541313192) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 7181131819) (lf 1679555) (lf 7449960491)) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (lf 1466531) (lf 117112149942421) (lf 13651140118577370775602)) (node (node (lf 837756402579759250) (lf 123157516910646) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860061) (lf 123709890977949) (lf 1153060609606910172)) (node (node (lf 2886000675) (lf 15435874383) (lf 2886000675) (lf 2886000675)) (lf 106115691389089) (lf 8634112179769926238370) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 7315628109) (lf 8389501035)) (node (node (lf 1812127763) (lf 647192) (lf 1812127763) (lf 1812127763)) (lf 101167016476820) (lf 1108007568553853078) (lf 974903)) (node (node (lf 8117414157133615939732) (lf 139650460008506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 9298167940976811278492) (lf 140204578824383)) (node (node (lf 55528088969221) (lf 139652339056726) (lf 55528088969221) (lf 55528088969221)) (lf 1630403) (lf 108203214782563847118798918) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 8781505959783715651750) (lf 909391) (lf 1957999)) (node (node (lf 117108525670533) (lf 10469629980) (lf 117108525670533) (lf 117108525670533)) (lf 100617327796375) (lf 598041) (lf 8389615707)) (node (node (lf 12819112095) (lf 1695939) (lf 12819112095) (lf 12819112095)) (lf 106115691405495) (lf 9371954918371161129118) (lf 3162371)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 3293509))) (node (node (node (lf 647185) (lf 12214255623) (lf 647185) (lf 647185)) (lf 3288670225) (lf 941365585509941392) (lf 7449944113)) (node (node (lf 819742003734659206) (lf 13892911144) (lf 819742003734659206) (lf 819742003734659206)) (lf 94905178124558541550665754) (lf 1810525) (lf 9372081034554964132026)) (node (node (lf 35736342732817) (lf 13893173320) (lf 35736342732817) (lf 35736342732817)) (lf 7084410014100092207262) (lf 1153045214564941984) (lf 3211535)) (node (lf 1384489) (lf 114912455614661) (lf 7047258185) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 102266259726498) (lf 1925327) (lf 16846266603)) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (lf 12282388627) (lf 117112082825364) (lf 2023603)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 123709890928845) (lf 1153060608667254972)) (node (node (lf 15235063971) (lf 17046683727) (lf 15235063971) (lf 15235063971)) (lf 141300197695649) (lf 13134550210374361710628) (lf 3375401))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 15906513101) (lf 8389501005)) (node (node (lf 14161191059) (lf 15033171992) (lf 14161191059) (lf 14161191059)) (lf 34638307680295) (lf 5839167513) (lf 7986798647)) (node (node (lf 1302559) (lf 12885549120) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 15369281699) (lf 139653010145376) (lf 15369281699) (lf 15369281699)) (lf 55531042054213) (lf 131407277777123) (lf 3522875))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (lf 401455) (lf 1958095) (lf 7449927727)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 9076653869361651925142) (lf 8255152219) (lf 8523833403)) (node (node (lf 14966579355) (lf 14362894422) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 6510321745) (lf 3252619)) (node (lf 127004935774371) (lf 98530627489893313900199942) (lf 1908841) (lf 3162443))) (node (node (node (lf 1187975) (lf 12885426183) (lf 1187975) (lf 1187975)) (lf 105564995961000) (lf 14430150867) (lf 13577299093589848621104)) (node (node (lf 2214797321) (lf 125355600674856) (lf 2214797321) (lf 2214797321)) (lf 7010609527555859234970) (lf 68725718605853) (lf 1711436586065559612)) (node (node (lf 53330676293649) (lf 125357748158536) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 1859683) (lf 3326223)) (node (lf 10920940892388331929608) (lf 936859236700815496) (lf 7047028777) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (lf 4094042149) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 10805715081) (lf 10469212184) (lf 10805715081) (lf 10805715081)) (lf 12685041813) (lf 5839052823) (lf 1859795)) (node (node (lf 85837127663781805736230924) (lf 12482895930) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107357) (lf 123709890863261) (lf 14093884496544902529086)) (node (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (lf 9445602264933595545760) (lf 130307497435301) (lf 3391789))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (lf 12819243183) (lf 15906611405) (lf 7315693645)) (node (node (lf 7748434236364146507923) (lf 17046683672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437512780695877238806) (lf 5839069209) (lf 17114783927)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 123710025195735) (lf 141304359002337)) (node (node (lf 15369281669) (lf 138553901154406) (lf 15369281669) (lf 15369281669)) (lf 117111747322053) (lf 131407277777063) (lf 3440961))) (node (node (node (lf 1946296333) (lf 3506559) (lf 1946296333) (lf 1946296333)) (lf 4362477609) (lf 5436448785) (lf 131407411994799)) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (lf 12953526455) (lf 14832853203) (lf 16980599019)) (node (node (lf 1318945) (lf 15302418532) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 141302345490653) (lf 3350935)) (node (lf 100617059360931) (lf 8486466157489704943750) (lf 860263) (lf 3293515))) (node (node (node (lf 1302663) (lf 1695751) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 14430134419) (lf 1007735)) (node (node (lf 32437539397651) (lf 102266795671606) (lf 32437539397651) (lf 32437539397651)) (lf 9224218816401005428890) (lf 68725718556749) (lf 141304224768221)) (node (node (lf 123708011454623) (lf 14227767375) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047702576) (lf 7181492323) (lf 3522841)) (node (lf 6789194545579406164104) (lf 1044949476249731208) (lf 128108608430249) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 11068532865974057336844) (lf 7315529805) (lf 1941613)) (node (node (lf 14027071633) (lf 12885426200) (lf 14027071633) (lf 14027071633)) (lf 12416491669) (lf 1108007568553951430) (lf 2023543)) (node (node (lf 121508719730843) (lf 123157785346106) (lf 121508719730843) (lf 121508719730843)) (lf 16980123837) (lf 139103053717661) (lf 141304358985967)) (node (node (lf 55528088969251) (lf 123159664394326) (lf 55528088969251) (lf 55528088969251)) (lf 565315) (lf 1062975421309026468) (lf 3359031))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 1695823) (lf 138554371817700)) (node (node (lf 10537312403) (lf 105563585773596) (lf 10537312403) (lf 10537312403)) (lf 105015777091735) (lf 696393) (lf 25233899624)) (node (node (lf 6375858207) (lf 139650862661696) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 140202833862815) (lf 141304291885280)) (node (lf 30239724216359) (lf 117111478853765) (lf 127008828350631) (lf 3547567))) (node (node (node (lf 85771571798148) (lf 10469212167) (lf 85771571798148) (lf 85771571798148)) (lf 532529) (lf 101553310987325458780586000) (lf 1144045712696787118)) (node (node (lf 84023517546408279781031942) (lf 11274838056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105565532897448) (lf 16846151899) (lf 17114816731)) (node (node (lf 53328528793625) (lf 16913031292) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866543) (lf 141302345474257) (lf 3211529)) (node (lf 6715398561535624495238) (lf 5436416069) (lf 57731273269289) (lf 3244369))) (node (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 5704933445) (lf 1007667)) (node (node (lf 102815008792731) (lf 12214460470) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 141304224653533)) (node (node (lf 123708011454609) (lf 15033172047) (lf 123708011454609) (lf 123708011454609)) (lf 1441187618913386528) (lf 15369789603) (lf 3440927)) (node (lf 8560118009301034107016) (lf 745551) (lf 128108407095464) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26c24dec25f06ed 0x122a4dfc5e10bae 0x175c48549c1877a 0x12c426288ac9387) (w 0x70c32785a8938b 0x16a434182b28387 0x104c00c464f8382 0x271e0c582110827)) (q (w 0x27260bd81750101 0x1d7406d879f0569 0x272e42188308ebb 0x273e35f89cd9082) (w 0x1b2437649d18dda 0x275620a852893a7 0x1c1a4ebc31f0e11 0x20b43e949d98a22))) (q (q (w 0x276e00284030e9a 0x2776038807306cd 0xad23f1c8430fc5 0x146c20b49df819e) (w 0x1d6c3de49e18a12 0x2796412880093c7 0x1d36002874f0e99 0x1b43a5883d0ecd)) (q (w 0x3dc07a874f800a 0x279e08b811300b2 0x20cc4f4c8350f6d 0x27b60c7858693d7) (w 0x27be00480130371 0x640f080ab05a1 0x27ce427879e93e3 0xdd415989f58f66)))) (q (q (q (w 0x27de35782570382 0x20ba4fcc84f1009 0x210c42049fb93e6 0xde44fec7b51083) (w 0x1bb410a837693ff 0x1d6c41c421585ca 0x5dc0bf80809403 0x1b43ab876e9407)) (q (w 0x1dbe27386ea8eaf 0x1abc2d48683056d 0x281e06482a8940b 0x282613c83270569) (w 0x20fa414c8290d0d 0x11bc24f4a0b909e 0x283e25c896a941b 0x16a2508c84f0f65))) (q (q (w 0x91432f4a138382 0xb342e485cb0b02 0x1e8a50ac28303aa 0x285e42987a3906a) (w 0x1c5250cc46f0945 0x58c1bf4a1b8a56 0x19343364a1d84ae 0x52c05880e6943f)) (q (w 0x15ec2fa85c49443 0x289641a88329447 0x214a513c6db0d39 0x2132404c809106a) (w 0x1d6c3d34a29909e 0x2136508884c8f4f 0x284614480c30549 0x207a515ca291039))))) (q (q (q (q (w 0x11bc2524a2d9082 0x1fde3fc87f6945f 0x1232518c9fd06fd 0x1b543844a338a22) (w 0x28de28f870a946b 0x3a251cc5130919 0x28ee16682d102a2 0x1d9c51ec83d0fa1)) (q (w 0x1c6251fc06d0806 0x213c40e4a41867a 0x29160a781089487 0x1e3a523c5850d39) (w 0xc9c4fb4a4993e6 0x292e35a872a93ef 0x62526c737126d 0x1ffa489c91310da))) (q (q (w 0x11cc05b47ff906a 0x21fc4bc8080949f 0x294e2eb86be94a3 0x1afa4a5c94b0031) (w 0xa141514a558ba6 0x296634a870c94af 0x293a52dc31f0549 0x210c3cb4a5d8186)) (q (w 0x297e1e885c88f2f 0x1ef63de8a010d7d 0x178435f89eb06f9 0x298635a84a29403) (w 0x12323a9c7530ee9 0xa1c151477588e2 0x29961a682f294c7 0x1ff2533c1ab0545)))) (q (q (q (w 0x29ae40f8a699086 0x1ff2536c26b0101 0x20943cd47fd9396 0x1d6c3be479b908e) (w 0x272e1a782ca8efb 0xd3c169c68f05a5 0x2024e5c1d11396 0xe9c1f94a6f8696)) (q (w 0x1cb2538c019074a 0x1b54539c3530d6e 0x174c2c74a758e72 0xef42ce4a778ae2) (w 0x29ee412884694f3 0x1e6e10f879b0dd9 0xb3c53ec68905e5 0x2a0636486ee94ff))) (q (q (w 0x123a541c7bd06fd 0x18d43764a8588e6 0x1292544c6c3150f 0xbe2545c3d10d72) (w 0xc9c1ba4a8d8dc2 0x1afc3ac8836951f 0x1b5438347599002 0x22cc1e888ac9523)) (q (w 0x1c1a549c6a30d4a 0x60254ac4330862 0x2a5e2b1856d0292 0x23aa3bdc8430ef5) (w 0x1a8c35288f107a2 0x2a6e2bd85989533 0xb3a54ec23d0101 0x290c4024a9f868e)))))) (q (q (q (q (q (w 0xd541ab8080900b 0x2a86514883e9487 0x13442a94aa38e32 0x1b6420b455389a6) (w 0x11842b64aa58dae 0x2aa6192837a954f 0x1232555c0bf0549 0x18d43794aad8d2e)) (q (w 0xd741674aaf8616 0x2ace18d870a9563 0xbcc17b81471539 0x29ba55ac143153b) (w 0x11bc2464a6f8692 0x24fa55cc51f156f 0x1ad43974abb867a 0x2afe39b8abd8a76))) (q (q (w 0x2b061af83610101 0x26b2561c1b3054d 0xbf44924ac58616 0x2b262e786be958f) (w 0x166a3e8c7d10805 0xc2c45a4acb8afe 0x2b3e1e884a8959b 0xb3a51ac7391469)) (q (w 0x1a443864ad18d7a 0x2b56326866a95a7 0xbca56bc3bd0b31 0xad256cc0ff06b6) (w 0x1c6256dc6ad067a 0xb9256ec67b0cfe 0x19dc38d4adf8d9e 0x13842a3471b8e3a)))) (q (q (q (w 0x2241be471d829e 0x17643274ae18116 0x2b8e35683330c9a 0xf4454586970b91) (w 0x91411f82f095cb 0x1bb2573c60b0cbe 0x17dc1e94ae98d86 0x15c42c64aeb87ae)) (q (w 0x2bbe262889695db 0x1d263a487cf0805 0x1f3e04e82390101 0x2832578c6a10d7d) (w 0x130446288cb07a2 0x233429d8897098e 0x1a7c35186a511a6 0x1c2a579caf111ae))) (q (q (w 0x2bde2888af5863e 0x1afa57cc3b70915 0x2bbc4674af395e6 0x278457c4af395e6) (w 0x2bee2be859893c3 0x1ea257ec5d711a5 0xccc1bb4a0b9416 0x2c0625c889695ff)) (q (w 0xef4245855507d9 0x225a2aac46f141a 0x15544658b038982 0xf442e785e111a2) (w 0x2bf458088cd0d72 0x15565798aef119e 0x2bf60da83c50b39 0x2bcc2aa85eb1189))))) (q (q (q (q (w 0xef42f9859c8aab 0xc7c51a4af38af6 0x2c1e2388490960b 0x202584c3c30915) (w 0x5260a48b0b813a 0x295a586c1b503f5 0x136c0844a578622 0xd1c1794b0f815a)) (q (w 0x14245834b118516 0x5b451886ec960f 0x17540e081ea9627 0x163433e86ec962b) (w 0x2c6625689a2962f 0x2c6e01a8037056d 0x1bb458ec9fd06ed 0x2c863648327163f))) (q (q (w 0x1bb2591c5f503f1 0x1b2419e86ad1546 0x97c3188b209547 0x1abc0e082b29643) (w 0xf442f985c8964b 0xf1a593c57b0d72 0x166c2ce8433004e 0x9e57e81b503f6)) (q (w 0x2ca6378867d0b19 0x432595c3c10b39 0x1a4c57c4b2d8296 0x6fc19c82b295f3) (w 0x100c3a887d4965f 0xdda3eac7e90ea3 0x68c0f847e985fa 0x2cce0e682cc9663)))) (q (q (q (w 0x2a9436b869313c1 0x278636a89631322 0x2a9619282490725 0x166a59ac4c1116d) (w 0x17e42cd4b378bea 0x2cee35189b89673 0x163259ec25f06fd 0x2cb259fc5710c5a)) (q (w 0x178c2c84b2d8162 0x29a43c84b41875e 0x2d1610082e49687 0x100a5a3c16306f1) (w 0x1a9c48747d38fa6 0x2d2e17f8b469693 0x16425a6c0e305a1 0x1e4a5a7c1a50c5a))) (q (q (w 0x29240f749e993d2 0x9e419381c1164a 0x2d4619387e89493 0x2d4e0d982dd0545) (w 0x20d43c94b558d2a 0x27a64f481f08f27 0x1c3a5abc6d51669 0xb3a5acc42f085a)) (q (w 0x2ac4f882d10482 0x27c634a86890026 0x1d925adc1d50599 0x2d7603687dd1076) (w 0x4325afc6a70d7d 0x3241524b61829e 0x169a5b2c32116c7 0x131445b4b678ae2))))))) (q (q (q (q (q (q (w 0x1d9e3b3806c96d3 0x267426389e112e9 0x1b5445b89e196ae 0x1d6e3ad877696d7) (w 0x20023bbc6d513c1 0x1ac415a480194f6 0x73451d49e181ae 0x2db6516867494f7)) (q (w 0x34c3a74b6f8dda 0x27d44f04b7181aa 0xdd6193827906ea 0x27d634783170545) (w 0xaaa5b9c6890599 0x1a6c2474b75863a 0x17325bcc2a716ef 0xc044e94b7b8d2e))) (q (q (w 0x123c34d82a896fb 0x1b241808a8696ff 0x2e0e28984929703 0x1c325c2c68d0915) (w 0x1e7c15b4b878c3e 0x2d0c2c6479f909e 0x2e262b885d5162a 0x100a5c5c46f091d)) (q (w 0xb7415547d98fb2 0x2e3e27a86ee971b 0x1abc4874b918d92 0xb6c4e54b939372) (w 0x1acc2c1869c9397 0x1d864168760972b 0x20ce41988351041 0x123e2c82d0f89)))) (q (q (q (w 0x1c623a3c83b0e8e 0x1440fe4b978d86 0x2e6e30b82109733 0x2c9a436c86d0101) (w 0x13c5864b9d83aa 0x2e7e2bd85c2961b 0x17125d0c5ed0d7d 0x22925d1c1d30cb2)) (q (w 0x27525cec8b3173a 0x1a2439849d58816 0x11942b547318e66 0xd8c1b280808e67) (w 0xb340ea865c974b 0x1cbc22786950c2a 0x29b25d3c6b70e62 0x17c443a4a6d84da))) (q (q (w 0x17744b84ba990ca 0x176c4784bab91c6 0x1caa5d5cbab0be2 0xd3c0404bad8d26) (w 0x191c50d4baf86a2 0x10c421683ec9437 0x2cee3508b3a9763 0x2ece0ea8b271161)) (q (w 0x135e26b84d5093d 0x2ed619286470e2d 0x2ede2eb85eb12e1 0x2412294c10f0a51) (w 0xbca5dcc6a50d4e 0x22ba5ddc4d909b6 0x2efe25d8bbd8982 0x1baa5a4c6a11691))))) (q (q (q (q (w 0x1a541774bc18c3e 0x196404042ef85ea 0x205c3b542f58e6a 0x1ae41e884a68ed7) (w 0x2f0e36186ee902f 0x1286250868d094d 0x129e22684490ad5 0xdb25e2c6550e59)) (q (w 0x1e0a5e3c07300e2 0x1e0e03687651076 0x1baa5e4c10905e5 0x2f2e3618af1139a) (w 0x2bc25e6c4bf1259 0x24644364bcf8bda 0x74434a82cc90db 0xb525e8cba70e5e))) (q (q (w 0xf401f88950d6e 0x1af407282ce97a7 0x12b426088ac97ab 0x2f66514882e97af) (w 0x1b8c1784bdb972e 0x20a6427882897bb 0x6625efc0e3059d 0x213c3d44be18afe)) (q (w 0x1ebe3df87ae8f53 0x125f1c5fb07ed 0x28f43f5474b8e96 0x167a51ec5350806) (w 0x1b8439a4be58d16 0x191c39a4be78d6e 0x1dae3b5806c97d3 0x2fae35c83d10b85)))) (q (q (q (w 0x1cec5f6c53b0acd 0x2fc62b885a897df 0x11940404bf38c9a 0x288601e8a2097eb) (w 0x2c3a38ec44d0e39 0x8fc5cd4b0f823a 0xf561d383d49737 0xf5a1e9c3a707a5)) (q (w 0x11342a243d7874e 0x152622685488a8b 0x27b22c3c3ab0b0d 0x113c32f49ed8756) (w 0x196e227865a8cbf 0x11ea1e4c3a50791 0x11342a3447b8752 0x79601f81e48a8f))) (q (q (w 0x19720efc03f03bd 0xfc0f0465d889e 0x78e01f81e283c3 0x39a075c03d01d5) (w 0xf407440e7807a 0x119e224846681d3 0x14a02ac03b00a9 0xe941e340538076)) (q (w 0x5262268148878f 0x2f9a3e7c44f0f9d 0xd406e4be786ba 0x37e01a80de81bb) (w 0xf3a22fc44108bd 0xcc02543cf8072 0xed61cf83b48097 0x194a29ac4450a69)))))) (q (q (q (q (q (w 0xdc0e34653888e 0x71601b81c4838f 0x2b6a0e4c0370391 0xe9c5754adb84f2) (w 0x2bb62e98aec95d7 0x70a5d1c6b31745 0x1a8c52a41c38d5e 0x29fe1458a7e94ab)) (q (w 0x27da572c6b915c9 0x1f455a49f785fa 0x2c861858b20956b 0x9a573c44f15cd) (w 0xd45b84027801a 0x27c600a89f096e3 0x279a50ac2d91429 0x1d5400249e78606))) (q (q (w 0x1d563b4806c800b 0x1b23b2c76500d9 0x1dc4054406d8eda 0x1da63bf81408153) (w 0x100a0a0c7810281 0x1f6c21444038fae 0x1db640786088853 0x1a1a304c80d0c11)) (q (w 0x213c05446879056 0x1dc6412880a8153 0x1db23bfc8251045 0x1fe43f2476d904a) (w 0x10a63fc84288f03 0x1a1a3d5c8430f55 0x1efc3ce4687906a 0x1e563df87948f3b)))) (q (q (q (w 0x20420a0c7bf0281 0x20ec3b247bf9076 0x1f0e41e87c28ecb 0x1f423a5c83d0e95) (w 0x20b43e547d1907a 0x1e2641687888f97 0x1f1a3ebc7f30fe1 0x1fcc03647c78fe6)) (q (w 0x100e3f9840280db 0x1de23b1c7b10ec5 0x1ec43c647798f62 0x163d880048f1b) (w 0x621d5c3ab0031 0x101c00c43a5874a 0xea61d48018880f 0x621d3c3a70031))) (q (q (w 0x251400c44118822 0x1f6e4a380188f63 0x623f2c9410031 0x258c00c47f191c2) (w 0x1fe64ab80188fe7 0x62405c8c30031 0x253c00c480d92b6 0x20464958018901f)) (q (w 0x62411c8fb0031 0x257c00c48259146 0x664a980189057 0x105a00ac015082d) (w 0x5c20b400d801a 0x105e4398416802f 0xf3e22183a1079d 0xf523edc87b0fb5))))) (q (q (q (q (w 0x112c1e943d58896 0xf5e22583d687a7 0x1ec21d3c041074d 0x21ec20b47b190f2) (w 0x20b62258aea882f 0x1fc23f2c8750fc9 0x22543f947f190ca 0x1fe644587f88fe7)) (q (w 0x2032405c8611015 0x220c407480d911e 0x20d643f894a901f 0x208a408c8711021) (w 0x2174412482390d2 0x20ae448882a904b 0x27da00cc8870031 0x1dc55a483b84f2))) (q (q (w 0x210e00789f0907b 0x1242427c6bb1429 0x5441a4861874a 0x21e6082841090e7) (w 0x171e2e3868b0b95 0x104443c829305ed 0x1a6c248487f8dca 0x228e349848e910f)) (q (w 0x21fc461c29105ed 0x1f4a43fc4db0dca 0x1bb427784fb0d8a 0xa4c52748e18de6) (w 0x24ae3478a7c91f7 0xbc24a0c6e114c9 0xa2c1ae89458dc2 0x1b9443c82f2928f)))) (q (q (q (w 0x10dc219849090f3 0x253e21a84909297 0xedc230850f0879 0xa2c1ae8a8c92a7) (w 0x256e2be869c92af 0x128425186b907a9 0x258e26188a492bf 0x131c4b649f1898a)) (q (w 0x22b24fbc9f1115e 0x229250ac4b5098e 0x25d2507ca15141e 0x226a50ac8b7098e) (w 0x25f2532c8fd098e 0x12e44574a7d8962 0x2092546c9c5133e 0x226a55ac019098a))) (q (q (w 0x2fde4838aeb898a 0x20945fcc4b9101d 0x2ff653e898097f7 0x26045ffc4c51151) (w 0x19542c0861c9803 0x23c3ab87f49807 0x1bbc09b84cb0a6a 0x21045cb837906ee)) (q (w 0x20e44188a2913c6 0x28fa602c6c3105e 0x1d3a603c2550c46 0x30264a8897f110a) (w 0x170a605c6930919 0xaca606c6b30caa 0x1c41384c0f8d5a 0x166c21983c69823)))))))) (q (q (q (q (q (q (q (w 0xbf445e4c138b3a 0x97c33a4c158612 0x2cfe0d28b3e982f 0x2dc260cc25b0ce9) (w 0x80c3a74c1b837a 0x306e0df8c1a983b 0x202a439c01710e5 0x244a60fc017002a)) (q (w 0x2092610c017002a 0x1fa2611c017002a 0x1a5c24f47e984ae 0x309e1e885c3184b) (w 0x30a629583cb0941 0x2aaa615c455147d 0x18b45a04aab8512 0x540068810985b))) (q (q (w 0x15c10f4c2f802e 0x34c054425984b2 0x11b40544c3188d6 0x81c3ec874d16e2) (w 0x16c02c82e3040a 0x1d5413c821f043a 0x2a619d83390eae 0x7c2171cb7b0951)) (q (w 0x28fa19cc0490bde 0x19d2236c52d0a62 0x346104b7188a2 0x30860c7869c96f7) (w 0x30ce354864d0e2d 0x30ca61ac64b0fa1 0xcb4426c377109a 0x8e432e4c378d9e)))) (q (q (q (w 0x1724121865e9873 0x1b3c6194c3b8b86 0x3942a3849e987b 0x29ae535866c987f) (w 0x5c00680151045 0x58c4674c419202 0x2ac0744c4382da 0x311616682d102a2)) (q (w 0x1632623c60b0cb9 0xcdc3aa4c49834a 0x30fc2524c4b866a 0x307e0068c1e987f) (w 0x30ba626c5cd1311 0x12f44d54c2f9262 0x3146190870a989f 0x21ca629c32d1695))) (q (q (w 0x18ec3864873801a 0x28ac3364c558dae 0x31662b7858c98af 0x316e1dc85f30b31) (w 0x19b262ec3410e31 0x163262fc64b0c42 0x1c52310c6210ae6 0x14ac630c64d0d52)) (q (w 0x3196192839298c7 0x1fc2633c32d1879 0x31a60068017002a 0x1712635c32d0e31) (w 0x239c6344c6d8c8e 0x2b4e569859e98d3 0x18842c883b10fa1 0xcfc328871698df))))) (q (q (q (q (w 0x115461a4c718d9e 0x7c261ac6750cda 0x14c462e4c73833a 0x111438a4c758d9e) (w 0x4dc38c4c77888e 0x4f462e4c79826a 0xca41bb413d8d9e 0x96c336432984a2)) (q (w 0x31ee0d281ea98bb 0x188263ec62d0cd9 0xeac34e4c7f834a 0x111c3394c818752) (w 0x293449f4c838882 0x1ce439e89ae949b 0xaac14182de990b 0xb5c1524c878552))) (q (q (w 0xc8445f4c898506 0xdbc3a14c8b863e 0x1fa2646c7110a96 0x3144124c8f865a) (w 0x740f74c91817e 0x1cdc5df401d83d6 0x278c6474c93916e 0x325e35f8c959072)) (q (w 0x324c64cc6a10bda 0x30d422e87669927 0x66c0f54c358cea 0xb5c16682a30376) (w 0x326e192833d1136 0x327644f873d177d 0x22a436b86d91845 0x13046498c9c9847)))) (q (q (q (w 0x327606289129927 0x327e14182d70545 0x1d9a0cfc19f0b19 0x2272650c3450686) (w 0x324e6498ca38982 0x92c38b822f03d5 0x1afa652c6cf067e 0x2fb45eb4ca78cf2)) (q (w 0x22ba654c8b7177e 0x1c64295846d0ad2 0x7c464d8b59011a 0x228412d86410cea) (w 0x187c36788a710b6 0x1b5c34486950e1e 0x308a64dcca50e16 0x1b6436b88a9001a))) (q (q (w 0x69462f8c9a9847 0x106431e88b104b6 0x1c2c647889f1846 0x28a44f187950efe) (w 0x1afc4178839106e 0x2274654870f0d42 0xc7c647889e98bf 0x1a8435f883913c6)) (q (w 0x17b444e8ca918be 0x265262fcc930982 0x326e39b8c93898a 0x1d52439c97910e5) (w 0x11442b24ca58f8a 0x1dfc38c86750a56 0x1d0c3d987b91452 0x1a841b7832d191e)))))) (q (q (q (q (q (w 0x324a654c25b0d9e 0x32a4655c9330e7a 0x32b664d899d0c3e 0x265c2638c5b12d1) (w 0x32a461b862d1332 0x32ac12d899d05fa 0x1b6443986911236 0x326c656870d0dae)) (q (w 0x17cc5f54cab9236 0x15ec4b489930c8e 0x265c26384b90e2e 0x26643d9862d1452) (w 0xcb461b8c8f1952 0x1a8418f893304b6 0xbec64d899d0d9e 0x326e2f6891b1956))) (q (q (w 0x2bc2654cb6b0e15 0xd046524cab944a 0x1c640228047076a 0x31c40f883390b22) (w 0x28a43ca8a690a56 0x20bc41c88310ad2 0x6942628af1132a 0x10645ac863d132e)) (q (w 0x1b5c36c887304b6 0x187c4bb887d0e16 0x32a436786a10e1e 0x14ec4c94ca59156) (w 0x32a64ca84b90ace 0x1c62656c99d098a 0x265451485670a56 0xcb464784c50f66)))) (q (q (q (w 0x1b3c350831f1266 0x17b44558ca5195a 0x317c48d88ab1936 0x3400a882a98bf) (w 0x117a64dc98d002e 0x19b433a822f16ba 0xa06140874c96bb 0xa0c16b83530599)) (q (w 0x1f42656c6b7194b 0x31be3108c6f0c56 0x7ba657c33b0569 0x13044cd4cb18392) (w 0x317c65ac8b51967 0x32de2bf859e98bf 0xe5a65cc16b0ea9 0xad265dc35305ae))) (q (q (w 0x7aa65ec2b31836 0x2cc20cec19d037a 0x6743a68b31808a 0x2b3e35c8ace8e9b) (w 0x23a465fc4c11131 0x330e23a869c9983 0x28fa662cc5f1981 0x331e4c189551112)) (q (w 0x2104664c6310dd9 0x166a666c8311997 0x2dba667c57b0be6 0x14ec2b284510c62) (w 0x1d0426084b91326 0xdbc13283010e8a 0x67a668c6c90dd2 0x111c335419f8aea))))) (q (q (q (q (w 0x2c6c4334cd38882 0x2c6e144882290cf 0x6266ac0910ce9 0x335e46780bf018a) (w 0x13f266cc3051991 0x131c4b444fd8faa 0x267439d89948fab 0xc146668af1098a)) (q (w 0x1b2466884c11266 0x5ac1bf4cd1998a 0x1c5a66ec26319b7 0x9e45924cdf867a) (w 0x3945d282f499c3 0x1594250869308ca 0x22cc549853b093e 0x1a8c45288b71136))) (q (q (w 0x2f5c34f86a10d4e 0x217435f84bf177e 0x1b2466c42f59152 0x336641888411527) (w 0x334417ac8ab05ea 0xa1c64e4cd1998a 0x327615182ab0512 0x1aec2c181db0b89)) (q (w 0x328e651891a99c7 0xcd41bb4cd199a2 0xc14376425184a2 0x230451f4ce58d92) (w 0x3546574ce790be 0x9e45974caf84f2 0x33a62b9858a965f 0x7aa098c13105cd)))) (q (q (q (w 0x15b2113c22f044e 0x2c4c5b7899508a2 0xc0436482650c62 0x31405f88349627) (w 0x3314589893299d7 0x1732589c4c119a2 0x1aec2c083d103ba 0x193419e89991206)) (q (w 0x28a438a8b970c8e 0x21cc3508af1105e 0x14f429b899d14a2 0x159c5f784650a56) (w 0x26544c98aa70ada 0x131c26284b912d2 0x33142608b130d92 0x4c41bc4b1399a2))) (q (q (w 0x2c4c17a41318656 0x203217acca3198a 0x267a589c8d3017e 0x28fa5f7c96d07a2) (w 0xbd2651c20700b6 0x285c61e42f58bda 0x285e13c833d164a 0x334607a81590225)) (q (w 0x33b607184771515 0x33be46280c50fc9 0x33c645d80c51045 0x2c4e46980c51625) (w 0x33ce318825b16dd 0x181407d87790fb1 0x77a07dc2e505ce 0x18d462447798486))))))) (q (q (q (q (q (q (w 0x1bb4516866a99eb 0x1aac297871499ef 0x279442386ec8d57 0x33d467dc63519f3) (w 0x33fe516866c99fb 0x28ac3354d0195d2 0x127a682c7151a07 0xc7445e4d078d26)) (q (w 0x342e51886f29a13 0x2832686c697091d 0x34342ce4d0f8a76 0x6945c44d0d877a) (w 0xed43e1875e9a23 0x7c26284bb0096 0x9f43a543e387c6 0x18b45c4427b84f6))) (q (q (w 0xe92689c1a504b6 0x66268ac28d051e 0x19fc38b4d17841a 0x228c2188c0a9a33) (w 0x15b429f8bf49a37 0xbc1e44bf58ace 0x122c68fc48d1a3b 0x348e0a280e69a43)) (q (w 0x34961e787cb0fa5 0x33254fc28b153d 0x29ac2c54d27805a 0x34ae0c882109a53) (w 0x34b6149810105e5 0xf3a695c23b1a55 0x1cb23e4c74b0f92 0x1ee2120c2410486)))) (q (q (q (w 0xde2697c6750efe 0x2112698c33102c2 0xc4c0844d338d0e 0xe9269ac2f905e2) (w 0x165c3864d37878a 0x6cc5c64d398922 0x34f634d848c9a77 0x257a4f4c9e906fd)) (q (w 0x172269fc0cf0a56 0xa1c69b4d418af6 0x34de1538b790512 0x246431d863d16f5) (w 0xa1c16c8a7a9a87 0x351e18f8b529a8b 0x34426a4c6d70c81 0x91432e4d1184ae))) (q (q (w 0x3536136839c9a97 0x20142d34d4f82f2 0x1b64284870a900b 0x354e40286729aa3) (w 0x1c52615c45d1855 0x14242464d558d9a 0x35662c0869c9aaf 0x28fa6adc0cf0941)) (q (w 0x1b2c23646cd8d9a 0x11b63268c330e36 0x1b326aec46f0915 0x19f42d346cb8d96) (w 0x2ac07346cd9866 0x129424f81531abf 0x1c34348859a9ac3 0x359618583769ac7))))) (q (q (q (q (w 0xfbc6b3c3ad0b15 0x2fce2e88bf29ad3 0x1744354864d16cd 0x35b623789c09ad7) (w 0x35be31485e316dd 0x35c6011802d03f5 0x35ce328864b147d 0x28fc6bac6c50dd9)) (q (w 0x35d2603c255180e 0xeb42484d758c46 0x2db65b686f29aef 0x28fa6bcc67d0b15) (w 0xdfc698832f02de 0x1b1c3774d3186ee 0x35f6346848e9af7 0x35fe619864d18ad))) (q (q (w 0x34a26c0c45b147d 0x315c38b4d298c52 0x360e0648a3898af 0x35c4f086850931) (w 0xa1c14489128933 0x39c0a8872e8d0b 0x127c250869308ee 0xf2c2524d858a76)) (q (w 0x27e415b85ab019e 0x54c0734d8793e6 0x6fc0de874e9b13 0x1d3e31a8920837b) (w 0x1afa6c5c16d06fd 0x1bb26c6c6a30bba 0x23433a4d8f9af2 0x6cc64e408b8116)))) (q (q (q (w 0xbec18788bd05ba 0x2c9c3bc8bea993b 0x10e40304d918af6 0x20221cc1270246) (w 0x7d41f84d9382e6 0x364e0bc8d929b2b 0x365e29d86b5093d 0x1cb26ccc7890ea9)) (q (w 0x16326cdc65906aa 0x27345744d9d8ffa 0x1d1c3e083b49b3f 0x368630f8d9c8e8f) (w 0x366a277c4ef1af5 0x1a042c54d7b8d66 0x11e405684e48d03 0x366e18182e688f3))) (q (q (w 0x12a2531c1af14c5 0x113422786b5175a 0x1ad46614bad8896 0xc1c46b4da38dbe) (w 0x1b9464d4da5924e 0xf442e54da78db6 0x2c2a2e5c6b90bee 0x14446904b0b8286)) (q (w 0xb4c1654d2188de 0xb4e4648c1e8597 0x6d40d683a70b91 0xa3c5a64c1f8af6) (w 0x7e404c81fa969b 0x36a614683a68133 0x1cba6d5c5b907a9 0x3a26d6c5390dbe)))))) (q (q (q (q (q (w 0x1440ff414b8296 0x15c42e885a89b5f 0x9e419e82ba9b63 0x113c226872a9b67) (w 0x2fce3548bf29b6b 0x32843b385310e31 0x18a45764db78d5a 0x36ee1a383949b73)) (q (w 0x36f601d803f03f9 0xe926dfc23d0421 0x3706246848b0186 0x32226e1c25f1275) (w 0x97c4994dc5863a 0x37261858a889b8f 0x1b6c142831905e5 0x37363148d009b97))) (q (q (w 0x1fca533c28714cd 0x28446e7c1ab0362 0x2fac50d849e9ba3 0x1445d74a1b87a2) (w 0x36f66de82cd03fa 0x2ba20a5c0b10295 0x7541684dd38c62 0x13c1e083f09bab)) (q (w 0x375e34b8490809f 0x29ea599c28d1665 0x33e46dc4a7b851a 0x66c1534cf98c52) (w 0x7441b182cc9bb3 0x7e404c82729bb7 0xf401f82d084e7 0x123421883c89bbb)))) (q (q (q (w 0x20043794ddf891e 0x12341d684e70b16 0xb242544801891e 0x6c41d44de18e6a) (w 0x1a6c1534de38356 0x15126f2c4731bc6 0x379e396872b02aa 0x1822402c8050cd5)) (q (w 0x1cb2304c649040e 0xb326f4c6e106ba 0x12a26f5c2d102a2 0x29ea6f6c47701c6) (w 0x73c2e24a7b8026 0x2a8461e4def8b06 0x8d42bd81e49543 0x35c401781ff0b3a))) (q (q (w 0x364a0ffc00b0046 0x37c61ca839704d6 0x37ce166869b093d 0x15604c805503f5) (w 0x37d65d78bd50101 0x28ea1e9c04107a5 0x1a646fa4a3b9bba 0x1a6c16384a89bef)) (q (w 0x37e631889b2858f 0x35026fdc63b0e11 0x146c0064d418bea 0x167c569857d0a12) (w 0x17e457d4ad3878a 0x93c3364afb877a 0x21043754dfd8c5a 0x7542fb8dbc9bff))))) (q (q (q (q (w 0x2c326dec6990d16 0x14b46924b0d8bf2 0x36f452f452d8a5e 0x37da297c1d50bee) (w 0x14bc2e4826d04d6 0x17dc35d81d507a2 0x297e35e814a8a5f 0xb32681cd030e35)) (q (w 0x36ba692c3470516 0x1aec6a04daf84da 0x23c3384dbd83aa 0x36fc17b4df78122) (w 0x4c004841510f2 0x842082c1050526 0xd2417b88798316 0x5c00a87f29b7f))) (q (q (w 0x143c00b4e019322 0x359c2454e038a06 0x381e0dc82a89c0b 0x14a704c3bd091d) (w 0x6c41534e0b8136 0x176413281ea9c1b 0x26440068e009c1f 0xf5602083d49c03)) (q (w 0x20b21ebc04107ad 0xa14342482d8082 0x369e3718da68d0b 0x2dea6d5c03f1b55) (w 0x16046064b7b9232 0x300e36e8c02981b 0x33aa526cc851499 0x1af46f64c858192)))) (q (q (q (w 0x2d3635e8b4c99d7 0x316a41ec0711079 0xa4468b4c5b8af6 0x376e35b8dda9a2f) (w 0x13a6d9c6ad1b65 0x1a3c163404f8bf2 0x4163728104858f 0x30c2421c0091085)) (q (w 0x17cc6c84c3184fa 0x32761828c9c9b23 0x29ea5c8c3071721 0x17d460f4a7b8022) (w 0x9e5868026983f 0x339a586c6bd187d 0x4c6a24c3f918e 0x1d1e1cf874699cf))) (q (q (w 0x14ba296c4450a59 0x129c5fa452f85b6 0x193e357864e894f 0x12620dec0370379) (w 0x110461544998d62 0x30ae2238d7297eb 0x2d7250dc6b91435 0x9a46034b5d9906)) (q (w 0x2a618180a8980f 0x9be137807304e9 0x9d631f840b0c89 0x18fe225844f0b8d) (w 0x1b8436e86df16f5 0x345e2c28d168c8b 0x4126a2c46f1465 0x2ec6184105801e))))))))) (q (q (q (q (q (q (q (q (w 0x30c60088ce68177 0x2d72296c3a10a59 0x6ec6364b5d806e 0x377c00480e698db) (w 0x11bc5068d6102a6 0x1e0e3c1817099cf 0x320420984110dcd 0x66411e83689ae7)) (q (w 0x1bca6f6cdeb059a 0x1dcc06f44f389e6 0x18445ee40df8ed6 0x1b9408182f28ee7) (w 0x230e37188c297bb 0x2c6a708c6910e5d 0x6bc1544b1b850e 0x18d40d2879a9c27))) (q (q (w 0x385e08181289c2b 0x2e5a461c20d1185 0x27345444e19864a 0xa8c1438cf09c37) (w 0x9c41c94cf18556 0x387e260889a9c3b 0x2512535c64d14d5 0xc42474945869a)) (q (w 0x33c4152869b1636 0x387c4818a110192 0x19e45d04b1b821e 0x17b43ff8a250b1a) (w 0x387e1c782f499e3 0x31021e3c5f9078d 0xa92710c5090a36 0xcf46074e23850a)))) (q (q (q (w 0x4ac04a8060981f 0x19dc3764e25824e 0x296652c82a89c4f 0x38a638484370e15) (w 0x38ae1df80c7091d 0x23c2716c6290b21 0x26c2717c8ef0ba2 0x38be71785e50bb2)) (q (w 0x2bc2718c6db146d 0x19e41594d9f9b3e 0x6fc3294e338d06 0xae433d82b09c6b) (w 0x69c1d98e2c8563 0x29ac57641a78bca 0x29ae57889b88573 0x20cc3364e379b1a))) (q (q (w 0x38e6326883395e2 0xc2c6b289fd1511 0x353c5378df09c77 0xb7453343138626) (w 0x37c639c8db49a9f 0xd3471ec7390e61 0x148428680169c7f 0x27ee4fd86be9c83)) (q (w 0xada171c6b905c5 0x1f6a069c27d01a6 0x5f42b44e438196 0x13044544e4585a6) (w 0x25f2724c9791c8f 0x2f9c4804e4b8942 0xdd60b183749c9b 0xfb2727c6b71b69))))) (q (q (q (q (w 0x1cd2728c979077a 0x191619283270c8a 0x394e2e9875915d9 0x112445484c11ca1) (w 0x97451f4e518896 0x395e35e8a0c9cab 0x1cc272cc97d12f2 0x2f9c4c84e5b86a6)) (q (w 0x113c36486c316f6 0x1034207844d080a 0x397e01687da9cbb 0x396a730c4b91151) (w 0x260272dc44d089e 0x101425d84f91c8a 0x10342078449089a 0x1ad46c24e4589ce))) (q (q (w 0x3922731c97d1b0b 0x1732732c5630a22 0x393c5d686910592 0x2624480897d0e62) (w 0x1a8c35386a51322 0x1134227869f0d42 0x349c6444bad8896 0x3962693c31f193e)) (q (w 0x112c22684b90982 0x399e0648dc49cb3 0xb8a734c31f0e1d 0xad44c481bb019e) (w 0x11342278b250566 0x1ae45064e6b8896 0x303a736c44b089a 0x1a242e64c0f84f2)))) (q (q (q (w 0x39be225844f0d22 0x113c0dd81c11899 0x39c634486910896 0x2e3453381b10fb5) (w 0x2a22739c2dd1422 0x299c7214e7585f6 0xb7473a8e731422 0x39ce0b787569c87)) (q (w 0xdda73ac2571b15 0x30942e64e77864a 0x7044c486b91cf3 0x128406782b10376) (w 0x39ee225844d089e 0xa9273ecceb12f9 0x62c1544e7f8632 0xbc41798211161e))) (q (q (w 0xa1403f807d081e 0x101422786449d03 0x28344bc4645889a 0x112c2268bfd0976) (w 0x289435f4e839302 0x3a1e1858cfc9d0b 0x1cc46da86e106cd 0x1fc03e844d089e)) (q (w 0x3a260c881de9b6b 0x3132745c28516c5 0x6e467c8189031e 0x66c225844f130a) (w 0x3a3623983a8989b 0x12a747c1af036e 0x12b44bc4e918ec2 0x25f418c870b0a22)))))) (q (q (q (q (q (w 0x36d439886b506ce 0x1f4226844f0e6e 0x36d636a836f00fe 0xdbc0f382df0545) (w 0x2dec18c8277055a 0x103c206840504f2 0x163c4c24e93931a 0x17340de857b003e)) (q (w 0xdf457086b302c2 0x6ec0e082af1312 0x3a4c0cd81eb03e2 0x20c44f1879514d2) (w 0x1a0c13e86bf1072 0x250c225843f089e 0xabe35382650bda 0x26041578e6b17f9))) (q (q (w 0x263415686a71b6a 0x191435a8a7c855f 0xab46da8981055e 0x1ad474142af931a) (w 0x27ec1574a7d97fa 0x2e82157c6a70bda 0x39ec4be49fb8d4e 0x15942888979095a)) (q (w 0xdf40ab8449089a 0x27cc132883913c6 0x300419989fb105e 0xabe4c682af1322) (w 0x113c36a86b70e69 0x396445449fb889a 0xabe157890115c3 0x113c0cb81910b99)))) (q (q (q (w 0x297c1654bfd8896 0x12c44c04a5f859a 0x39ae12d81ea9b6b 0x399273dc31f1319) (w 0x11345ff89810e7a 0x38f44c84bff8892 0x11342278325067a 0x113422782e29c7b)) (q (w 0x36fc17942e38896 0xabc5ff89309ccb 0xc3450e42af931a 0x1fc207887897ff) (w 0x1934737898890f3 0x18c40f5866d0376 0x20e43ca819b04b6 0x17b457888370efe))) (q (q (w 0x6f415b4e83855e 0x12e45108e4a9d27 0x22a4225844d1cb2 0x39663188d9e9c97) (w 0x1b246644e958bda 0x18c44e84cc99232 0xdda74cc5ed1d2f 0x3a764988e9b84b6)) (q (w 0x264274fc2651ac9 0x113c35086a71c9a 0x278c73b4e4d889a 0x2e84360883905f2) (w 0x844498863113a2 0x103c726831104b6 0x392c15785ed00fe 0x1a9473e4ea185f6))))) (q (q (q (q (w 0x112c22686a71202 0x24643648e969cfb 0xabc2f682891d42 0x3a8617d8e7d0026) (w 0x3a8e31784fb0de5 0xbcc4a083251d39 0x1b244c88b7b0526 0x10144e88d9f0d82)) (q (w 0x392c2f6840d081e 0x2e8441c89e31d42 0xabc31882af1cfa 0x3a760618e489cfb) (w 0xbbc09183871261 0xa9410880610616 0x103c202830516f6 0xabc206807f00ea))) (q (q (w 0x3a8400980091c96 0xb4a03ace7d0512 0x103c2028075061e 0x3a7473e82af081a) (w 0x6dc0d787da80eb 0x2c441828918870f 0x39f672582af05f6 0xe1c626869f1d2d)) (q (w 0x79c6448c9f005a 0xabc72e80750bda 0x26441c2873480eb 0x27446cf869f175a) (w 0x113422780750c62 0x39f41578e5d0bda 0xe1e72e8e9880eb 0x18c47134c4d855e)))) (q (q (q (w 0xc941bb87b51082 0x1a7c35089910e6a 0xabc226844f189a 0xc2c03a893104ca) (w 0x1d615780751262 0xabc1c3830b055d 0x1a9424f897c870f 0x1a4c225844d070e)) (q (w 0x30021c3c0750d12 0x103c3738e5b0e76 0x1d415786e9081a 0x327a626c3871262) (w 0x24c403a83111d06 0x31345f38991070e 0x332203ac44f089a 0x20c442082fb0622))) (q (q (w 0x1d448086a71742 0x1a9c74c4387855e 0x246415786c9189b 0x246418280751202) (w 0x35c4be4cc9855e 0xac406788a90952 0xc9434986891ce2 0x112c22682ef05ee)) (q (w 0x2e8441789f31c96 0xe1c03a89010d4e 0x27d272eccc9050a 0x2ff472282f30712) (w 0x3a2410889791cde 0x79c03f8e5d140e 0x262441888410dd6 0x1dfc12d866d0c9a))))))) (q (q (q (q (q (q (w 0xc3c1698ba1106e 0x2404353863113a2 0x25044c886c300ea 0xe1c6648e4b050a) (w 0x103420782af0bda 0x36fc17749f5880a 0x26444fa88791d06 0xe1c66482851282)) (q (w 0x28fa1c3ce4b081e 0xcc420e80910d8e 0xdfc6ba86ed065e 0xc2c6b286f30cea) (w 0x250c43b843f0c62 0x210441c89e30bda 0x2e8441b877f1062 0xabc03a89010d4e))) (q (q (w 0x1d61c3893104ca 0x259a157c62f0de5 0x1afc2e785eb1ca2 0x21e62fa863e870f) (w 0x34024fac6a313a1 0x34025fec25f0c62 0x17845af4cc98c9a 0x1bb44228a251c8b)) (q (w 0x392e57089010c52 0x393437689cd070d 0x273672589850c62 0xddc3db8a25070d) (w 0x108c51f4e4d84be 0x1bcc099826904aa 0xad41bb83791b1e 0x27cc4f18a691082)))) (q (q (q (w 0x391441788391062 0x250c43b843f0bc2 0x9a63148ae11202 0x26443228e4d130a) (w 0x19dc36386c30d8a 0x2b8448089cd0cfe 0x24643648e4a8c8b 0x2e7c4c449cd8c8a)) (q (w 0x112c22785cf0bae 0x1bbc2688c06973f 0x210417383770262 0x18bc725c7a913c6) (w 0x274441788391062 0x26145cf86a716be 0x1b2413c8327139a 0x21dc21f86451232))) (q (q (w 0x191657089011286 0x191203ac07511cd 0x10746c046458616 0x1bcc33a81c3026a) (w 0x1b143638d6506fe 0x278c420877f0cfa 0x27444c4896713f2 0x20bc41c8831106e)) (q (w 0xe1c2e785f50bf2 0x190c318825f0b36 0x101457089010366 0x250c43b843f081e) (w 0x1a7c34586e900ea 0xdfa1c3c30b0c8a 0xcc46038a3f19aa 0x9a43798423065e))))) (q (q (q (q (w 0x29a4420877f0b16 0x19f436286c713c6 0x20e441888370cfe 0x17843538e4513a2) (w 0x18a44a18877087e 0x2b844808387130a 0x365457942698616 0x18fc2258449077a)) (q (w 0x21121c3c0750bea 0x1d42f08e431956 0x34da21fc2691262 0x1f422684a11abe) (w 0x21ec03a81b30896 0x24c403a82dd055a 0x32c1d5463f84d2 0xa0c34e82a70afe))) (q (q (w 0x18fc48086bd19d6 0xb740d98a570dce 0x112c206840f089a 0x24c4374807510f6) (w 0x2614237871104d2 0x25e4730897d087e 0x3984731443f9c8e 0x112c53e873b1cb6)) (q (w 0x10fc4c882691262 0xb3434c85cc84d3 0x1d4225844f03aa 0xb6c14182cc887f) (w 0xa3c6a3463f80ea 0xf344b3804f0fb6 0x2634225844912fa 0x351a027c07504d2)))) (q (q (q (w 0x16b44c2804f058e 0x113431f81bb1b62 0x2ccc41789f90896 0x10fc4c4864d0bae) (w 0x27ec4c8807505b6 0x1282027c269131a 0xb1e225844d1442 0x1a6c14980e70951)) (q (w 0x10146d3831505e6 0x2634225807d089a 0x38f415943cd84d2 0x18fe134898d04f2) (w 0xbc2163c2c70799 0x35c15b82771a56 0x369c18a82c712fa 0x1014454863f1232))) (q (q (w 0x2404134898d081e 0x20bc4f9804f0376 0x1cd461e8990858f 0x12a417186931312) (w 0x278415a897d019e 0x113c13c8e3d1152 0x9a44c6844b089a 0x24044178a2913e6)) (q (w 0x1282163c2c7009e 0x25f2171c44b089a 0xb8e45482e30972 0x288407380b305e5) (w 0x369c027807d05c6 0xb1c48c8315080a 0x39ea027c269131a 0x2d4c32042c784d2)))))) (q (q (q (q (q (w 0x1c2403a840f080a 0x1a243478269131a 0x1cf460042c7858e 0x9a44c6804f058e) (w 0x322472f8c9e809f 0x353c225844d19d6 0x1d4134898d063e 0x36fc05687da858f)) (q (w 0xa1452b82a50362 0x353c163836d1b4e 0x103c20282dd063e 0x263403a807f00fa) (w 0xc41e442c784d2 0x3984163897c85c7 0x22a2163c04f0e22 0x1ad413c897d13c2))) (q (q (w 0xd4c6f889191202 0xb1c4c886d51c7e 0x1134227804f064a 0x20bc4f98269131a) (w 0xcb44fd8990809f 0x192c3b642c7864a 0x26441968918879b 0x9a44c686d50db6)) (q (w 0x26241c38984889f 0x2aa21c3c5d70bc2 0x12a6740825f0612 0x2a3c1bd82c71201) (w 0x97c163c269131a 0x18fe464891905fe 0x18fc6d383190951 0x1444464898102d2)))) (q (q (q (w 0x263449884050a3e 0x5b445444a984d2 0x232428c863f9302 0xc941bb837d0612) (w 0xc642028da71d02 0x24c412f8269131a 0xdda322c83913c6 0x24c441c89e3089e)) (q (w 0x1db61938376889f 0xda44c486bb087d 0x1fc03e871118ce 0x1f6a1b4c9191262) (w 0x299c15280c5017e 0x393c39b87030a4a 0xb6414183691322 0xbf4227876d1202))) (q (q (w 0x12a4322891904be 0x28a403a840d080a 0x24c441c89e3105e 0x1036134898d009e) (w 0x1b5472787370c7d 0xbf41b482c71322 0x278c4178a2905c2 0x9a44c6825f1072)) (q (w 0xb1e498807505b2 0x1c3415181b30c81 0xb1c48c8da70632 0x103c20282d90506) (w 0xb1e134898d00ea 0x287a03ac87900e9 0x34ac03a89890bae 0x103c388836b05e2))))) (q (q (q (q (w 0x10146d3807f00fa 0x1d6498825f04d2 0x1f64c8873714f9 0x1dfc207864100ea) (w 0xc641428405106e 0x1c2c30f8269131a 0x10146d383190e1a 0x1d61638269131a)) (q (w 0x246403fc25f16a1 0x1034163890100ea 0x20e44f1804f1262 0x1d61418d46809f) (w 0x112422685110ac5 0x2bc2163c269131a 0x1ad44c489910bae 0x36d44be8a0d1cda))) (q (q (w 0xda6027844b089a 0x2bc2202c4c71151 0x26442028967070e 0x26341b482c70e6e) (w 0x13e724804f04d2 0x26345d686a100f9 0xb4a027c04f04d2 0x1f628f85090a36)) (q (w 0x124a134c7bf0fb9 0x147c45d42c7877a 0x205a1b4c90d1206 0x163a161cb270586) (w 0x5ec09643879686 0x103604b8052880b 0x103e31685e51891 0x103a21fc5e50b19)))) (q (q (q (w 0x8fc32f440f8cf2 0x112e5c3858a8893 0x7f604d80a103f9 0x11362bd8c551875) (w 0x15ec60f802700a9 0x123454a8d1c804f 0xbc246444f8916 0xc6c71844a98916)) (q (w 0x9e2fa80268c7f 0xfda322cc1f1645 0x1f6e02683bb08c6 0x2c3238ec71d0945) (w 0x13c4e4487787aa 0x206027808090f3 0x29ba427c04f109d 0x13c54e487b809e))) (q (q (w 0x23260278a029153 0x2b02473c04f1485 0x13c5d24901809e 0x24c60278bae9233) (w 0x5200bc04f002d 0x13c0064015809e 0x250e0278d92801b 0x2b4a4b3c04f1be9)) (q (w 0x13c5854979809e 0x26060278e0292fb 0x14ba4c2c04f14d9 0x13c189452f809e) (w 0x13e0278e408627 0x6624c4c677171d 0x2104713498d8c36 0x27266c4849e9323)))))))) (q (q (q (q (q (q (q (w 0x27362378ce70949 0x362a227c511089d 0x146446549fb84be 0xfc1654a03932a) (w 0x19dc5434a1f807a 0xf402084a49487 0x29be145869c94db 0x29ba53ec0170fc9)) (q (w 0x76c51d4a6f8dc2 0x2a762888d6c951f 0x1a72554c28b1561 0x18f45484ab18afe) (w 0x2032569c51b1583 0x2b8600a8017001a 0x2c2e00a80170749 0xf141e18b0d882e))) (q (q (w 0x167401283f09647 0x21cc1e08c5b085e 0x15ec23a84770752 0x2c9c01f83d10be6) (w 0x3400b80188783 0x5c4074b43802a 0x2b025c7c00d002a 0xf446c24ac18a2a)) (q (w 0x2e962878aa6973f 0x3400a83a71419 0x36a25d6c50f1302 0x11dc34e4baf851e) (w 0x146c2848e009803 0x335618d82f29957 0x3502225c3ad0895 0x25ba5d7c1d5175e)))) (q (q (q (w 0x2d0a673c5eb0bc2 0x2ebc34e4d1d8a36 0x2ebe2fa857b15fa 0x268a6afc6dd12b5) (w 0x167a6c0c6a30d4a 0x33c6144d858c76 0x19542c085cc9853 0xf4461285c89b13)) (q (w 0x140c5d64d938bee 0x173441685c4975b 0x1f5626087d4905b 0x365636a87370e55) (w 0x369e35486ad1215 0x33fc3764b939726 0x36a64ad8b2299ff 0x36c6040891917a9))) (q (q (w 0x19c26dac1db0b91 0x1b7c5914be997d2 0x37c62858b229b7f 0x3400a80170ff1) (w 0x5a451889889beb 0xcbc12a83769313 0x380600a882484ab 0x1cd2701c6e11a59)) (q (w 0x2f12718c6df0a82 0x17b40f54bc58dba 0x1b7436f80169c7b 0x3400b8e009c7f) (w 0x17602e812c9c03 0x3802720c02f0b39 0x40405b4e438a36 0x1b5439b844e9c8f))))) (q (q (q (q (w 0x30c0658c80889f 0x2a3e0098a8e9c93 0xfc2726c0c91571 0x36d2727c0250062) (w 0x1b5c6ac4db58b06 0x160c0d58dec9ca3 0x396e16c81d50506 0x11dc071871d016d)) (q (w 0x6c46ef471d851e 0xd6416a4ddf854e 0x20272ec6bb03ba 0xdda72ece5d15b2) (w 0x1b6c3844e5f93c6 0x18ec3a187089cc3 0x56c0b387549cc7 0x98e1318c4a9cdb))) (q (q (w 0x1d5a625c25706fd 0x312c3ec815b02ce 0x39be18684ef1aea 0x782738c30f1785) (w 0x39ee16a82f10476 0x39f616a819105e1 0x39ea740c7430e15 0x2243c14e7b9cfa)) (q (w 0x6dc0d780188113 0x31ae3678c6a9cfb 0x1c4e33e87130b51 0x20d2430c3a910c1) (w 0x2042741c1ab0362 0x6274bc1ab0362 0x39ea74cc1ab0362 0xc246254e7b8516)))) (q (q (q (w 0x3a8625889929d3b 0x33d2752c3190545 0x30da67ac5710baa 0x12c449a4ea784ae) (w 0xde4131837e9d53 0x3632131c2511cda 0x138c23d4c95992a 0xef454280189d57)) (q (w 0x3182542c1af036e 0xba40cc4ead97b2 0x734599857f1bda 0x16a433e8c609bdb) (w 0x391a2d4c9f91452 0xcb447b4e4788ee 0x6dc4114eaf8666 0x6dc0d787f09d63))) (q (q (w 0xad406c81bc9d67 0xa1451340d98566 0x24604887829d6b 0x17242e181890ef1) (w 0x391e1498e468ef3 0x39fa75bc30b1219 0xac1e44e7f850a 0x3aee59184909d73)) (q (w 0x3ac26cec67d1b39 0xdc1584eb1835e 0x5847394ebd806a 0x95c18483769ce7) (w 0x3b0641c89e31d7f 0x39e268ec5091a39 0x2b7438b852b0c8e 0xac415a81bb0cfe)))))) (q (q (q (q (q (w 0x6dc4064e798d72 0x33c73c4ec3835e 0x3b1603880609cf3 0x1afc41c89e31d39) (w 0x346668c82b29d8f 0x356a5f8c1c117e1 0x17742d68a050796 0x1dc45714d5b8382)) (q (w 0x1c6c42c88550f4e 0x30ca42ac3330c9a 0x1dc40e085d90e26 0x1c4e3d188530f4a) (w 0x30cc38988090c9d 0x2c923b8c64d0bb2 0x1c4e38987710cfe 0x1c5a3b8c14d0211))) (q (q (w 0x16a2365cc2b0d96 0x17a435f45a98c9a 0x20262f48ec68f4b 0x2b8e54583d11cf1) (w 0x160c615c291144d 0x3b1e21986409cf3 0x1dc6178877105ed 0x164269fcd3f0e31)) (q (w 0x1c4c42a4ec994d2 0x6c441147138666 0x111438d48558356 0x174c5b34ecb888e) (w 0x18b422c8c1696cf 0x347c6ae4c178bc6 0xa9c0d98dde9a3f 0x299c0d8882a9bbf)))) (q (q (q (w 0xbec18582ab1422 0x3b3e6f2848c9d9b 0x36126abc4711aad 0x28a43664d858afa) (w 0x1232366c64d13f2 0x21444208bc309ce 0x3a3e747848e9da3 0x2d7a5bfc3bd16fe)) (q (w 0x3a3c5794ed38bd2 0x1b8c75d4e8f877a 0x22aa75dc6930dca 0x288a76ac4c5177e) (w 0x385a76bc6bb03aa 0x1f141da450d8a1a 0x11ae23588289c2f 0x2aca72acd751ca9))) (q (q (w 0x1d8c3f04ab38db6 0x3b6631e870c8ec7 0x38a426d87731c01 0xc646e587090e16) (w 0x226c44e828b0db6 0x3b6e1928333065a 0x209238ec6bd0e39 0x324276ec1ab0362)) (q (w 0x317a648c32114ce 0x97c1be46f78dee 0x3b7e14282f098bf 0x3b8614182d90549) (w 0x45a771c27b1979 0x3b62772c9e700ae 0x38c2514ed98a42 0xd406f4ee788ee))))) (q (q (q (q (w 0x37e1428ea4806b 0x3a9648682d911e5 0x2b2a774c10318d1 0x31b438b4acb835e) (w 0x31b64f98a29181e 0x1d9a775c11d1185 0x66c06f416b82d6 0x3bbe02581ec9ddb)) (q (w 0x31225adc6bb16b5 0x3aca778c5710baa 0x6c44054eb38366 0xc5c45c4ef39172) (w 0x18b415c4ef591b6 0x62c4124ef7834a 0x372c01682f1015a 0x22d473f83190db6))) (q (q (w 0x18c46644ef9913a 0x10543718bc89df7 0x19342e88dcc9793 0x3bfe27686ee9dfb) (w 0xe861d083a30b4d 0xdea6e9c30b1ba5 0x976184816704ba 0xbda780c1ab1055)) (q (w 0x1b6c75a877109c6 0x3c0e0c783aa89c7 0x120a782c25f18f9 0x1ae461344838d02) (w 0x309e6b880548d03 0x2de07080fd016d 0x2ff2070c2651099 0x176477b40fd8616)))) (q (q (q (w 0x31dc5158c82909b 0x2ff602481ee9457 0xe8e1cf83a30b15 0xb94641c187038d) (w 0x1a0e3418cbc9ae3 0x32e2639cc731961 0x4dc3c14cb182ba 0x1e0e28c8ab2826f)) (q (w 0x95c0d283871629 0x3453e43878ae2 0x2b47034a7d802a 0xbdc3b880090026) (w 0x2ace3208611050a 0x1d8e025876308bd 0x161a0b5c15d02d5 0x3a144104b158c1a))) (q (q (w 0x3f62eb80fc9973 0x21046e94cbd8c9a 0x3a165d08e079062 0x2262044c0330111) (w 0x3122742c4c11d0a 0x22d277bc62d0cfa 0x8640f84e859d0a 0x3a162608e849e0f)) (q (w 0x22cc5eb8bb31149 0x178444d8bb3897e 0x381c35f4f098bae 0x381e74283331e12) (w 0x374a742c9e31379 0x3c26185825f163a 0x278c38b866706ed 0x199e41f884b1452))))))) (q (q (q (q (q (q (w 0xb32703ce071e11 0x13047034f0b8d76 0x22cc76b88b09c0f 0x3c3674288389daf) (w 0xde412a87cb1cd9 0x20e436689e3079e 0x39b62eb86bf105e 0x381e2608e071169)) (q (w 0x12c00081c90039 0x3c3e0b3837e8003 0x33ac25080e51791 0x12ac70083d5115a) (w 0x1454282855707b2 0x187c20f870d08be 0x168c326866d0ce6 0x1b6c1928bbf0a96))) (q (q (w 0x1d943ee82650516 0x229c42d8337066a 0x1ba477c80de8957 0x31cc25f80009793) (w 0x1d843c481670956 0xcd4199826306fe 0x994453885b021e 0x1e544f183191db6)) (q (w 0x1afc41b877f1072 0x202000c8990bda 0x2072c03d01ca 0x2272000ce070612) (w 0x60008167865a 0x98e14582d91791 0x19b4339841f08bd 0xcb419282628957)))) (q (q (q (w 0x381c000889d04c7 0x17b40f74001865a 0xdc43182651793 0x444d4edb8066) (w 0x24433a40018666 0x20dc4f1877f06fe 0x1c3435f861f1072 0xc6428c82650bda)) (q (w 0x152c45388971132 0xcd47038bbf0db6 0x3ba277cc001066e 0x335418d8ed918aa) (w 0x178445c88ef0a32 0x3be266ac6db0bda 0x1afc41c87951db6 0xc94000828b19aa))) (q (q (w 0x2d7276dcbbf1c0e 0x7ac0f88c2d011a 0x106431e88b1034a 0x187c3b986751c02) (w 0x226428c8bdd0e1a 0xcdc36d854b112e 0xdc4192828b05f6 0x1e54534877f1db6)) (q (w 0x1afc41c8831106e 0x381c5df828b19aa 0xcb444e8001064a 0x2b9c60f8d628003) (w 0xc6c69681d50d76 0x22cc76b88b10a32 0xcde14586db112e 0x59c00082631c0d))))) (q (q (q (q (w 0x1afa000c3331136 0x418481679e1a 0xdc62f6889884c7 0xdc42eb85e11765) (w 0x3802131c2631767 0x3b6462a857b1986 0x3bdc25688b1115a 0x2444598c790d76)) (q (w 0x19b433a864d0ca2 0x229c42d870d0c3e 0x29a43bf837d112e 0x20c441b8a2913c6) (w 0x99435f882f1072 0x225c44c85190636 0xa2c36d8bbf0a96 0xb646488e7e9987))) (q (q (w 0x8ee11d8e8899ab 0x353a6b1c4351d71 0x1aec6da4d4f863e 0x36263598d889b6b) (w 0x2aa25e2c6b31789 0x1ad47184aa98d6e 0x2b0639b8ac09c63 0x3b5268ec5111a39)) (q (w 0x1af47734e898a96 0x2c6e18e8b1a9d73 0x2b62537c6b714dd 0xc6c2864ad98516) (w 0x2de14780b68a1b 0xdd2729c6a31ca5 0x1ae46c9437585fe 0x2a3e1468a8e9b27)))) (q (q (q (w 0xbd22eac5d517e1 0x6d40ff42f583ce 0x1826368860883ff 0x396a368c6bb175d) (w 0xc344c44baf8d76 0x1b3635486cc9313 0x2422d4c6a90b51 0x79c70f40918882)) (q (w 0x387e1458e5c97e3 0x138a15cc5d10571 0xa346f644e3850a 0x36635880d89bdb) (w 0x3952358cecb0d95 0x1aec54746cb8616 0x175635785d4951f 0x1822389c6a90e25))) (q (q (w 0x18a467846098c4a 0xf0623783c099e3 0x138a426c25b1099 0x6b46f644e38632) (w 0x356e3578d5a9bdb 0x330a365c24d0d95 0x98c44b800119aa 0x315432f4cc39c0e)) (q (w 0xcdc76b88b106b2 0x173c2eb85e106e2 0x225c28c831b1986 0x381c5df871104c6) (w 0xddc0478136866f 0x31c438c82fd06f2 0x20bc41c8a2913c6 0x227436788a710b6)))))) (q (q (q (q (q (w 0x4dc5d986be826f 0x152c000833704c6 0x44de4137977e 0xec4315848284c7) (w 0xd661848262866f 0x4ec09c8add0569 0x3462241ca2913e6 0x28a44f98651037e)) (q (w 0x4de09b889a8c57 0x15ec6678ae717d5 0x229445988b10366 0xa1418c8bd706e2) (w 0x175c2e784bf0db6 0x1edc51286bf0bc2 0xd66703871106b2 0x26f62f68ec115e1))) (q (q (w 0x35c46074add8002 0x3725d9c2790d9e 0x1e2c3a982e7014e 0x2b6c6388bb3027a) (w 0x227406ec2790d9e 0x3b2c25684bf1cda 0x27cc3d48a291d7a 0x2b7418482630f66)) (q (w 0x4f60008359026e 0x2440448f070ce9 0x31e433f82b484c7 0xdf413181338266) (w 0x1dfc75e8ecb06ee 0x28a431589e30f2a 0x20bc41c883713e6 0x409b85ed15e2)))) (q (q (q (w 0x99409e8bbf0a96 0x4cc048867484c7 0x20bc41b89f30efe 0x12b4456413395e2) (w 0x22942bd8beb06b3 0x17842f588b31162 0x4ca3a9c5cf0bae 0x1dfc3368a290ca2)) (q (w 0x1d4c578882f106e 0xa14386861f15ce 0x1b6c2a5825f06fa 0x216c09b87110002) (w 0x225c18d8bbf0a32 0x30ea099ce07027a 0x31541e8857b0d72 0x175c45888a51166))) (q (q (w 0x391425f8bd70b9e 0x4cc3db8a250d7e 0x4f444b85190636 0x4dc3888bbf1c0e) (w 0xddc17e889c8267 0x4f6099800104be 0x175c44e82fd01b9 0x289425686bf026e)) (q (w 0x1edc4f987a91452 0x98c099813d0f66 0x391a000c6a10002 0x390460940dd81c6) (w 0x5c64041338552 0x2d47554137801a 0x361401782a8827b 0xb6469582ca805f))))) (q (q (q (q (w 0xb2e184837e84c7 0x104a18dc2d915a1 0x299c50f802d015a 0xb6413182a3054a) (w 0xc6414282f11b96 0x65c2c342638db6 0xb464046198c32 0xa945338a1f01c6)) (q (w 0xb6418d86bd0546 0xb6435d8dd48637 0x287e16c8b5a8ea7 0x2b460b183091679) (w 0x2cf2000c4c10001 0x29c01a4add82c6 0x15d42c640358272 0x1e3440d41398342))) (q (q (w 0xe401b85aa8f1b 0x2b9e0d88f009037 0x209207dc42701f5 0xa92609c0cb0186) (w 0x147c190848d0d36 0x31c4124c3b8192 0x2c8c24540c18182 0x1a4c37186e5018f)) (q (w 0x335601883a49987 0xaac15182871909 0x32c061880c9ae3 0xa1418b8b629bab) (w 0x3906065880a9c0f 0x20aa723c4a91b81 0x27a272aca110196 0x34fc56d4e5b84ae)))) (q (q (q (w 0x34fe51489f30d9e 0x169a636c6ad18d9 0x1b945914e5d8aee 0x3aae372869c9cdb) (w 0x3af606580c30031 0x396a760c317140d 0x15c46b34e5b834a 0x3b56371895a9acf)) (q (w 0x189e31c86270fb1 0xa1476047d989d2 0x3b5e4f98ada9d83 0x278276dc4b71199) (w 0x1b640634ee784f2 0xbda063c6930dae 0x19347824ee98c22 0x1a5c2c18e469def))) (q (q (w 0x39ec56c80e89df3 0x3432780c69308e6 0x26c02980250046 0x8e1de83f307da) (w 0x12a424583b71619 0x1a442bf8e48804b 0x6cc2ce8d0d0d16 0x1c32029c3bd0bf2)) (q (w 0x289a04dc6db0632 0x174477b4b0d8d7a 0x3c1e31a89d09a1b 0x2092786c8411b91) (w 0x37d2788c00f000e 0x17840b34f138dae 0x3c564cb81678d42 0x2b1a78bc0011155)))))))))) (q (q (q (q (q (q (w 0x1b8c7744ac78616 0x9fc1028ade9dd3 0x31dc361898a84ff 0x3bfe3638efe98ef) (w 0x34aa157c4f7055d 0x220451f44f78c2e 0x6dc1544881929a 0x145c02e4f19818a)) (q (w 0x83400b88790102 0x1384522405d8412 0x28fc6038cda948b 0x3c6e318866c99b7) (w 0x2202665cccb0f69 0x1b1466d488192f6 0x179463d4cdb8d8e 0x105c00a813698f7))) (q (q (w 0x185c11f865c826f 0x161e2c3869c9e3b 0x1a7278fc1a90b19 0x3c1262cc62d18b2) (w 0x152c3a14f219042 0x2fc6e782a29e47 0xc841418ee105b2 0x377416c88649e4b)) (q (w 0x27fc3764f278506 0x3cae1ae82cc9e53 0xd9a59fc5d9167d 0x1a0c6244f2d828e) (w 0xd9a341c5e5081e 0x2fb40a38d95048a 0x2afe35a8abf0a76 0x422797c3650a89)))) (q (q (q (w 0x3cc64ab82f1062e 0xd7c178823f0e69 0x4ac04a81269e67 0xc6c0a582629e6b) (w 0x1fca131c28b05e6 0x19b218dc0c5017e 0x37e612f8f051bf2 0x1eac42087b30429)) (q (w 0x1b2418587a113e6 0xd7c10882f6842b 0x1eae2738d6c8f43 0x354a79bc41d09f9) (w 0x27f43794d538cfa 0x190a4fdc63113f6 0x27c0c04f39886e 0x17e434c8a789e77))) (q (q (w 0xa3c5ef4f3d80a6 0x123c6f8848c97bf 0x3cfe23881369be3 0x26627a0c0d71349) (w 0x264c5cf8b5f0bae 0x1edc25c87d5144a 0x2e7e260890306fe 0xd8452887330fa9)) (q (w 0x1ad429d8abd1e66 0x264a1b0c6e10982 0xc5c1b087338972 0x2e7c0ab81631196) (w 0x371c590891b050a 0xdbc48184c5132a 0xd86260899b0616 0xb342a084f71e61))))) (q (q (q (q (w 0xd74397872d17be 0x2e7e14186b70dc2 0x371c3188325163d 0xc2c1b7853b174e) (w 0x1c45cf891b0d92 0xb641418ddb1b62 0x3c9c64984c11336 0x1ccc1b086b70982)) (q (w 0xf0434e43618982 0x15ec6c98655039e 0x1f542eb89971332 0x1ad42608b5f1c8a) (w 0x107466d43c18a76 0x1bcc338815d083b 0x1dfc12a837f0dda 0x20c441b89e31082))) (q (q (w 0x25dc32383c11072 0xf06260894910fa 0x173c2eb86811331 0x1f543db8a2516be) (w 0xf0439a83251aca 0x18c418586b50a76 0x2c8448d82850dc2 0x371c25c89930982)) (q (w 0x13041b784c5132a 0x19c63518a528783 0x35941928a1f1332 0x212c42289e3144a) (w 0x10547984b1f8506 0x287c599865d1736 0x1b2448d835d17ce 0x1c458f86ed0d82)))) (q (q (q (w 0x3c9c75c8ddb1b62 0x1adc185828305b2 0x14ec318836f1b8e 0xf0448187330982) (w 0x266c1b087450982 0x19721b0c4c106de 0x1a741af86130b76 0x1b841428abd0e56)) (q (w 0x3cea1afc53b0d6a 0x29845f68563028a 0x2021e0c53b08de 0x1cac4ee8151048a) (w 0xf045d686dd157a 0x29b46878d8306be 0x14ec2378a610d6a 0x233232ec36f06bf))) (q (q (w 0x9346b24b1f8972 0x3b415a424d865e 0x3b613c8327042a 0x2e7e13c832713c1) (w 0x26825d6c4b91239 0x283c44180531c8a 0x278c59e4bed8972 0x2c8448e4c939072)) (q (w 0x324c5f684b9050a 0x336e25c890497db 0x4045fd4bed97da 0x3b0409381ab0362) (w 0x2c7c0648513062e 0x58c0ab80ed175a 0x2fb65dc8bed19b6 0x19761b0865d0616)))))) (q (q (q (q (w 0xc5c7608e0315cd 0x364e1928327124a 0xd7c6d8c4b91349 0xd7e32e836106de) (w 0x3be232ec4c5123d 0x174c37989ab09ce 0x1a7402989a90c6a 0x1ad453686e1050a)) (q (w 0x27044d44f3188de 0x1bbc37684e70c6a 0x1afc798891f0d92 0x1ed43db8841144a) (w 0x380c74c4f3188de 0xc9462183171d82 0x2c846b2837f0cba 0x27dc5628f3104be))) (q (q (w 0x1a9c1af8361098a 0xd7c5fb835f151a 0x380e26289ac8cbb 0x2fa21afc35f0cba) (w 0x26fa1b9c32506e6 0x35741438b951b52 0x1b0427384e51c8e 0x97c31886ed1a16)) (q (w 0x1afc23786b514da 0x1ed43db8841144a 0x197629d86a7167a 0x1bcc1b9824d0839) (w 0x21043bf8d650dda 0x97c31886e113c6 0x217c41c8831106e 0x155446388bd1182)))) (q (w 0x19740b1815d01da 0x11bc35a86a71b06 0x14ec5308a210a76 0xd7c1b7874508de) (w 0x76c30b06c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523522113),(2,15089733908562725355524),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,10920940892388331929605),(17,8560320691627378655400),(18,8634067138275155001545),(19,609136323243999446936069652626),(23,76473229091767619497001093),(26,25994783057009696403808272),(37,9740205143287027277828),(39,1139539363417579677),(41,8449568162992469909638),(42,70125077064033227263737988),(46,37388959412266333352462608167037206662),(54,14942214005766452543494),(58,1139536612759625897),(62,1139539363417989148),(63,175926223003703),(64,95668115996806),(68,237708063293524588113074257929),(69,1657384043479703561),(72,237708969987889299084955287558),(76,8560118005452542083217),(77,139104060407995),(84,2531907130027948291587576501412923601295612102567050477574),(91,7748456757111532191891),(93,15237393441090730926099),(96,959355791609077784),(99,1139548709803753685),(105,11437512780695071825939),(108,421964591918609231565097876458729044574212),(110,7932942225441276723347),(111,139100771778724),(112,38387896242224961335820329),(114,968374536876777616),(115,100066162565266),(116,117658348609682),(117,117659959279767),(118,42374254065233542922824151192901582873),(125,234973840395916461804332000561300021585519225017171986),(126,572025879535607873),(130,120409141239955),(152,792376530320781445275872280607),(153,574473397570472579474946146468),(155,9224480051020600803506),(156,1603340847951945763),(158,117661972979867),(160,130869688240410236721250326),(164,1004400035360940166),(165,14362566807),(179,572012682375839804),(181,118477608307068424572575750),(206,10920940896237092413475),(207,13134568226422339739683),(211,13134644785965663854597),(222,1582191373794258791636246970105860),(225,13208337187768711438383),(226,10846928735012546469922),(227,10847144907794660253730),(228,10847144912193109418018),(239,819750800968704162),(240,1035923583082487970),(241,1035927981531660455),(242,1035927981531652258),(254,8560230603689764896913),(255,70126146975196649444515973),(266,11474437799539051552818),(275,10920972448372451778596),(285,100067035119783),(288,9445881521099733590183),(294,1441220604597821487),(296,11806488200064943906857),(298,1441187618913443887),(300,90673421238055629412868113),(302,1441187619047448593),(305,76473782318449445920235689),(308,3006801),(311,12886352040),(313,70124781916130796891324580),(314,16913375460),(317,14499438109751106387972),(319,11585127269531161944099),(320,119988322832710093093519364),(343,1711436583582408764),(344,1396149973036613654),(348,4685959440113609343012),(353,69823915691447922080555191),(355,1031445275242733716),(357,1441187618107949085),(361,1053962173263609884),(369,1026932878649893029),(375,855787295844155546),(378,990908478737612841),(393,77378373740823015798841478),(397,1144003376331268222),(404,11806208974139200757801),(411,881516070503235680685217390612),(412,10920801280799883427865),(428,14361993240),(431,633902378433093894553129517081),(432,77078319114301793599029273),(436,8154280603887161753628),(440,11275149336),(442,26296534919090384597655577),(451,31435871794160492832284713),(464,13208400242012188368963),(465,1603340847951945795),(466,887298196832829572),(467,109412279795844),(468,950348591616016516),(469,1022406185653944452),(474,11953868503918762827780),(480,633902377437140876657354604700),(483,70428378556213192811683972),(484,1026932878649892996),(486,128453054356547607387193386),(487,179226167279687),(489,14362935495),(490,15436677319),(491,15436792007),(497,436890949927436297),(513,14942340130748496445506),(514,68010194767478374821666956),(515,923326993851793540),(518,92369782382724),(519,195721056526377),(520,986377388634980484),(521,1058434982672908420),(523,128657491853447),(532,129661279064764051601522700),(540,56825417187140972093505668),(543,13134568224772870971428),(548,139654017663147),(549,7221164292125854253963563701674082),(550,5152358511344900926109019029422268),(551,77078356079878331315142856),(559,12396644407632368042000),(563,114912656949392),(565,124826092412243085223149587),(566,519972560238955430832119850388857202802694),(572,9224371956933029175443),(573,981902380739747986),(577,124826276879664029095944219),(588,846844682090599979304085807129),(592,122060220711062),(595,633902377437140868958155702406),(596,120960574963845),(597,911225422741639634535168999440),(619,1108007019066613958),(625,76473634906625891932274834),(631,1711436583984922653),(633,14020088505352818630716),(635,16040419495),(638,2150173130585465956269840052797468),(646,9335038892430503157900),(660,9298154428528259072029),(662,38387305919409498479984711),(663,69823399088026170202333318),(666,12913153249393756520478),(674,1008928926708973726),(675,1144037465621479582),(676,1144036915530088606),(681,12986944727088527310875),(682,25234210844),(707,619044377214708616912591798434),(724,15237582619218283315238),(739,1071984270166769830),(741,8781690628810659405990),(746,13208364209366676987945),(772,1891570674280710203),(780,126459139874987),(784,1603340298196131876),(787,15053106174029839581250),(789,124826276879664029096075305),(799,1153060607123480733),(802,609136323243927384943985213586),(807,886458763938104537795170590761),(809,13503584176538450182190),(813,139654017663206),(815,139654017663150),(819,943348697831769570419312934972),(824,3080295),(832,8781695141207789461705),(833,3969954613420059542492981232145787653613289476),(834,12013568058),(835,15532708014095745040434),(853,14093884496544365551703),(856,519972560543174243121513048712232929722374),(869,63140865323836744350787136037151031302),(870,15237582619218283118654),(872,75566387153117803982545065),(891,636377654011996476981967290409),(905,572013781887410217),(909,1720444884026638398),(910,9371954913970765332627),(920,1153061708313116862),(921,117661971939353),(931,207996898847158477818741964804),(932,14352044320389790793794),(933,14499438098204019703812),(934,65968943141580608564037695745023950854),(935,1026922978011357242),(936,14794766178158820032578),(937,1040432131183288470),(938,14610172612439680614406),(939,15089787958356128956422),(940,23958831208),(941,3547417),(942,124825944698659113875685407),(944,3252489),(945,237708971094869580593655521284),(946,14351918195407746891782),(947,14462598659850004201478),(948,126940679326662691903455254),(949,14794640053176776130566),(950,11806208974139200823344),(951,1711489362825265260),(952,619035913036677177452637946002),(953,8744815141316982169778),(954,120960977641620),(955,139105066270745),(956,609136625549358428175966994597),(957,3416349),(958,3547421),(959,3481969),(960,3514711),(961,1153060607928787101),(964,3252519),(966,3006759),(969,3449129),(970,3547433),(971,3416365),(973,37783433354932895166529548),(974,3547437),(975,15237542059880044871702),(976,5172633489680026598715508638630042),(977,3449143),(978,206716105695273),(979,3547447),(980,3383611),(981,1031442526463664221),(983,3547451),(984,89070240825423),(990,21542912104),(991,3187055),(993,3219781),(994,3252549),(995,3318085),(996,212947450041573385342862540804),(997,3252551),(999,1076457628526428294),(1000,14499618272979467206722),(1001,14610298737421724516418),(1002,14228717593),(1003,3318111),(1004,123315045777656295147028546),(1005,1044947826981871749),(1009,3416405),(1010,900808995714924616),(1012,1441187619047694377),(1016,756693807639068712),(1017,1144003375592931454),(1019,3514721),(1020,1026909785281298532),(1022,3088741),(1023,3449189),(1024,4320673225129173158221870147584060),(1026,292187098716354298092433571910),(1028,4353886500694698229789),(1029,729668911339962396),(1030,1035916984536039526),(1031,963859390498111574),(1032,864780198695960640),(1035,1040453574143320214),(1037,13208400238713586335751),(1041,819744202422255670),(1042,89070240825368),(1044,15237560108916392214578),(1045,1134996176338190460),(1046,74357719596934553090203814),(1049,572017633064190000),(1050,954852191243370580),(1053,3800322045599231057952),(1054,9224218816401005355167),(1056,3416445),(1057,75868581511854835132178579),(1062,69825901404201),(1063,9371990951564884238505),(1066,819748051988135990),(1072,66498779121444518171295876),(1075,1396215947962236935),(1078,837765198806908986),(1081,1053962173800874068),(1083,628943061456724268778541088951),(1084,1013405584475791494),(1085,869299743993495686),(1087,66801232054392092378579076),(1088,529870376669163829950157144080),(1091,990909029164671124),(1105,138003005079700),(1108,619026846056096037842839535750),(1121,1058449279075770522),(1124,1013416030708703366),(1136,980563363679057017564230549533),(1139,1148524020670529670),(1149,7859155233203050152083),(1152,1148522920890466438),(1161,837758600931737658),(1164,1148522920622030982),(1173,1112493574183149722),(1176,869299743725060230),(1184,9408708775686597656730),(1185,869290396399935622),(1186,9408708775686597656746),(1187,1148521271623344298),(1189,1067470223769706644),(1191,8117526774615312072845),(1193,8707876629818814046348),(1195,1148520721598988442),(1197,9224480051571094864050),(1199,8191322758109069492358),(1201,13422567448),(1203,532372554352735999789439778950),(1212,76473265985269511482540165),(1214,797232802361991302),(1216,1053966022695624867),(1218,869292046204256390),(1220,4612222000113721409565),(1222,75868766168444007664091299),(1224,1878069772077072444),(1246,571992890965041181),(1247,15436906601),(1248,1031445275242807497),(1249,126456051867702),(1250,1753185),(1251,6420237143906712600708),(1252,74356870952116174965629074),(1253,869295345141883030),(1254,74357350589988337096376502),(1255,25569443944),(1256,4612235522460361752636),(1257,1711436585125773371),(1258,1135036313546424476),(1259,1153060609606910145),(1260,9445872513899808170197),(1261,2150158270771006118228631549427716),(1262,864796144299327633),(1263,11437661434119002185778),(1264,11437373172956055093273),(1265,3547457),(1266,3481957),(1267,3166831055063687135480225824754870399061327878),(1268,257511175429753319072771342344),(1269,3088705),(1270,1053968771944571045),(1271,125355601207443),(1272,1638497),(1273,3383607),(1274,4612235516962535170108),(1275,1835208),(1276,3383655),(1277,4612122918173140287513),(1278,3121473),(1279,1715907196317302816),(1280,4353886500696107647008),(1281,9335047913369357680668),(1282,886458763938104537794700689430),(1283,959370086669648029),(1284,11437512786194039496726),(1285,3121467),(1286,1108007568553976006),(1287,1753288),(1288,117110606332051),(1289,886400735498763035597200613417),(1290,17047289982),(1291,572013781484757033),(1292,1108007568553975958),(1293,63475342889754390510394874568748515446),(1294,11806208974137992650777),(1295,1040435979809603753),(1296,12215083159),(1297,9076870067985375895718),(1298,3449209),(1299,9335160511064274591922),(1300,3383679),(1301,4686022498754931318832),(1302,3121521),(1303,1108003720128938134),(1304,1715907196182986784),(1305,1139534415078768788),(1306,1148557009039663292),(1307,9445872513898264363165),(1308,1013427028240867476),(1309,74356833941526190629372050),(1310,2150173131189928875084353894891550),(1311,2150158270771006118235229424582662),(1312,115457101795695840444506167),(1313,1711436585864306748),(1314,122606016749714),(1315,9224480051569819533475),(1316,257522660409556646080314417160),(1317,9445881521099197104343),(1318,1157564200911634496),(1319,7859114700806403817619),(1320,954858789118541908),(1321,25233899623),(1322,25233776741),(1323,106115422945444),(1324,9335115471767989420180),(1325,1139516820946305172),(1326,959364587500781715),(1327,7010591510958326464667),(1328,1148539965200285846),(1329,125906699354275),(1330,13423263798),(1331,103366442426531),(1332,3416421),(1333,1693493113303924838),(1335,1148542163887808695),(1336,70125113858429536483459204),(1337,9445881521099196866743),(1338,1148557009173881015),(1339,1603338098971279396),(1340,8560320698775009566884),(1341,9076761955752708743331),(1342,1053962173263970376),(1343,57430913249740898260172950),(1344,1711436584052031547),(1345,4353900011494855540768),(1346,69219268273659774753734752),(1347,1711436586065633340),(1348,1711437685778587708),(1349,1040449725517078678),(1350,1835222),(1351,1040449174016286883),(1352,1153061709319864540),(1353,25502392379),(1354,1153060609606656197),(1355,77379554481075716596400272),(1356,905332937783697448),(1357,1062977070912282820),(1358,9335083949321189236937),(1359,9076667381809868628118),(1360,1715941283929243707),(1361,38388006945223344514359351),(1362,7121289990347640266801),(1363,9445746396615486808224),(1364,1148520721666203798),(1365,103366442328211),(1366,124809335447700),(1367,1711436584656273473),(1368,9224480048271284650147),(1369,5071189253408354293524805956468892),(1370,123156175143044),(1371,120960709206164),(1372,1139528917520195732),(1373,9371810715761507786807),(1374,9445881521098324631742),(1375,42540468506039465153034009198131101878),(1376,1148557008570163405),(1377,1031425481684361364),(1378,1135030257842659389),(1379,138550947881021),(1380,25234841718),(1381,129757943210147),(1382,138542827675672),(1383,8523395679382683590806),(1384,175926222757913),(1385,9445881522747860492493),(1386,13577375654783514107984),(1387,8707908163813708046537),(1388,9224218816401340883101),(1389,1396185707433091094),(1390,1441187618913230873),(1391,94905362591999278646181930),(1392,1053968771273293926),(1393,63476924917700150610175988407841833015),(1394,8560329699926144762006),(1395,1135000025904070780),(1396,1711437685778645052),(1397,12214607926),(1398,1603340847884836900),(1399,10469777436),(1400,25233973352),(1401,1040457422299799716),(1402,1153060609606779073),(1403,9445872513899069874369),(1404,1130524467044917449),(1405,8707921674611717644457),(1406,8560320698775009304709),(1407,11806488200064943972400),(1408,10469695516),(1409,10469679132),(1410,140204713017537),(1411,1139531116543770772),(1412,1031445275242807501),(1413,8634058123378244501636),(1414,76472896987335993173926066),(1415,121506639339669),(1416,9224241334949502181530),(1417,1035916984737120284),(1418,1067479570826682530),(1419,940942028867007175288410308644),(1420,126458199326805),(1421,869295895367360566),(1422,1715907196317302832),(1423,117658213384217),(1424,68723839295543),(1425,1053968221517553861),(1426,11437445230550093021225),(1427,1040457422434017446),(1428,7708197100478522779962659396091940),(1429,8560320698774203957381),(1430,119859250946199),(1431,11437512782895236112425),(1432,10920940892388331823109),(1433,9076653869361651851427),(1434,17046683733),(1435,8707903660214080315556),(1436,8707894651363880411300),(1437,17047535735),(1439,195719982784553),(1440,13134568224771998818340),(1441,1053965472738410592),(1442,94906986175694842307764274),(1443,11806208975238779346969),(1444,17047142519),(1445,11806208975238712238105),(1446,968375087236694163),(1447,1603338648727093289),(1448,1441187618846335024),(1449,1031430430157848745),(1450,1130529413504925865),(1451,139105066270805),(1452,1153060606855192764),(1453,8523251547150365376681),(1454,61146678563863869729240144123164606480),(1455,25233784887),(1456,1004422576154566802),(1457,959370087072415901),(1458,1139527816062582941),(1459,13208400242012121243718),(1460,17046683745),(1461,16980598910),(1462,37782916828102027123327024),(1463,37783433354957086570020912),(1464,1657439569086054448),(1465,9261121310098747441318),(1466,869295894159401108),(1467,117111143162004),(1468,959374485118812308),(1469,1053962173263855674),(1470,1711436585125814331),(1471,8449568162993140826246),(1472,1711436584656052283),(1473,1013427027301343380),(1474,135804451725508),(1475,1139548159443697773),(1476,32644797613767974040444964),(1477,118211795779732),(1478,869298093518258324),(1479,1053962173935091798),(1480,1711436584387567645),(1481,139653413257335),(1482,9408965504506401276067),(1483,14093884498194169839678),(1484,70125113957525223174881425),(1485,16040419490),(1486,69218936097140862746165272),(1487,11437373174605591011353),(1488,25233899561),(1489,9408884439714182324393),(1490,9445746392767196111008),(1491,633902377326325287181832536233),(1492,109962438172777),(1493,126457260343401),(1494,117660226895897),(1495,76775312806084401725513891),(1496,1044956623343788230),(1497,427446166400878266673539187374803858604072),(1498,14094388937636923261046),(1499,15436677225),(1500,14362787959),(1501,8154447273364238590130),(1502,15033172053),(1503,1835093),(1504,1711498158918287452),(1505,1711437685778513980),(1506,1153061708111863998),(1507,1144019321196298385),(1508,1333091880732508168),(1509,572025879401398364),(1510,109964048375872),(1511,25233973289),(1512,633902378211913121206568935593),(1513,855784546460819582),(1514,7932955736791659724959),(1515,1753173),(1516,3137913),(1517,13909417057457074323518),(1518,8080529691580627828893),(1519,9076766462650938220691),(1520,8449410519962276364451),(1521,69521647279998025667510408),(1522,1112518865702125732),(1523,1148548761762881719),(1525,8781695141208057897161),(1526,4564072063540455258644683059331097),(1527,8523404677778193956936),(1528,77681601432501593035972649),(1529,1612358492500041766),(1530,262472608100405034160608231430),(1531,15033876534),(1532,963859390498111513),(1533,117658617004164),(1534,89464347903039054343880729),(1535,11806479192864413949977),(1536,9224480046622352752787),(1537,1148547663124029610),(1538,4203863354136999295101946025826373445905399814),(1539,517249968732870609721648218422389837643782),(1540,554626153516774707917492453380),(1541,138003474981012),(1542,1148547113166889158),(1543,1396185707433091110),(1544,97318457376927),(1545,117108861214744),(1546,102265050898493),(1547,1657380194719703105),(1548,1657384043480219689),(1549,1582191373794258791633498526580740),(1550,12961311744026692613809543955792052228),(1551,74357461333478982599090322),(1552,9224480037823776596131),(1553,139105066909720),(1554,1108010317802823878),(1555,70125077064033227263738005),(1556,118203875909655),(1557,9335160511064274591907),(1558,1603336998385950756),(1559,1053962173263904832),(1560,1108003168359620771),(1561,1720444884832018494),(1562,4103509997918718048664726944687801635594027014),(1563,4685936901222000189488),(1564,131407344877745),(1565,139102516609181),(1566,1720444883556614203),(1567,386269332112014665571836854288),(1568,1053962173263822902),(1569,1008892082800304153),(1570,74356833941526190629372053),(1571,131407546204334),(1572,13134568226422340206633),(1573,1441187618913329184),(1574,563017027657588777),(1575,1035951066443325465),(1576,1153060609606779037),(1577,11806488200064876650521),(1578,1139539913710731452),(1579,314473646569911892749278756912),(1580,881488874911660608101957804068),(1581,1062976521022054601),(1582,1657385143260479529),(1583,175926223028256),(1584,1720444884832018526),(1585,1720497661725851751),(1586,7121289990348714803263),(1587,1720444883556638779),(1588,1053962173263708200),(1589,14093884494344268292155),(1590,68626385329632782282582868442585980983),(1591,7971868418978875625020946746196004),(1592,1720444884563222575),(1593,6004321182859828938082193601011720),(1594,14093884494344469569567),(1595,1720513604644421711),(1596,14093884496544901898271),(1597,1333121018260430886),(1598,1657385142992019504),(1599,1603340298196131881),(1600,75566940325728392431321220),(1601,10847144907794861588519),(1602,89070979162196),(1603,864794493823778964),(1604,106115490046100),(1605,139100905013276),(1606,141295767789633),(1607,1441221704109482025),(1608,9334881256547739148312),(1609,207262304403488),(1610,572013781887442985),(1611,4686004476657223032873),(1612,69823350923305),(1613,1135035763589218428),(1614,8449478082752980951101),(1615,106115490046116),(1616,118479416146543790589607942),(1617,122514613403281874446455074329738315145222),(1618,1148553157863202982),(1619,25233784931),(1620,633902377252637376878817738777),(1621,9372085528807870210174),(1622,140200686051494),(1623,11437512782895235981337),(1624,119686534126683053747281926),(1625,138552693194777),(1626,16913170556),(1627,1062975419295498403),(1628,24764137576),(1629,9445881489759759949984),(1630,69827377815617),(1631,11274985512),(1632,14228455464),(1633,1130529415317070011),(1634,8117522257819062239356),(1635,564532698138107373520033136656),(1636,38388006945228844958187568),(1637,176480005865532),(1638,207266331443260),(1639,1062976521022021796),(1640,703177749821822150881258446868),(1641,202317388120143),(1642,887299847174111366),(1643,1008895386972848156),(1644,25301065787),(1645,117659958427673),(1646,11806208974137992618001),(1647,115457101795695841518247991),(1648,11437445230550361497641),(1649,1071984270166646947),(1650,208915598770235),(1651,15302459497),(1652,13134568228071808999492),(1653,999917328065290387),(1654,1040449724912951443),(1655,7379427294546869420060),(1656,1896084169378045988),(1657,4612235514761900949545),(1658,1603350193733673001),(1659,37783433363966486458794044),(1660,4612235514213554421796),(1661,1607853794636111932),(1662,37783433336941040001056809),(1663,37783433363966486458630192),(1664,38388006954238243303292976),(1665,38387453542906633067823166),(1666,314473646569911892749279019088),(1667,1130538761300140230),(1668,869298644414054428),(1669,37782916774043986845630496),(1670,1657394488773746753),(1671,9408947486809692741830),(1672,3984960646212582039593),(1673,56631627276329),(1674,887309743919513732),(1675,1058448727910678691),(1676,945879886451055143739527192614),(1677,138003005153428),(1678,1139539363417989216),(1679,68916889253817327128510664),(1680,76472970819351034809909448),(1681,100066363891858),(1682,9076667381809868628134),(1683,9335007370533189943442),(1684,37782990615083270971883568),(1685,15704875175),(1686,9224227824150619857043),(1687,1445714860993806384),(1688,3568263527607189239452275158109090302256349190),(1689,14056968488198980911154),(1690,5071142201107727433211534411808914),(1691,8449568153645681377414),(1692,5132068668962636007108238560764052),(1693,1031430430157774996),(1694,120960574709908),(1695,68625756520456334782940068844549922871),(1696,9076838541686392299686),(1697,9335119980317432561722),(1698,1139534415213011092),(1699,1139536612759584937),(1700,1139548710340690124),(1701,131407344877759),(1702,77378373745326615426236561),(1703,139101174309027),(1704,1153060607526346940),(1705,304568917034634306393404391472),(1706,14093884494345342271579),(1707,139102919499924),(1708,9224480051571229081778),(1709,886458768070675113715790438441),(1710,120960709206212),(1711,9408947492308190380210),(1712,9076766473646994014357),(1713,125357748953229),(1714,1441220604597878832),(1715,13134969048988400803941),(1716,7221052862712165347956814435360866),(1717,1612358492500041798),(1718,1031445275377049801),(1719,37783433323418694569132080),(1720,846777896022548564),(1721,5152356035463125016166069095678084),(1722,208915598762044),(1723,990909030103941189),(1724,13134635782615975370820),(1725,9445881521098727104687),(1726,135803981824148),(1727,38387896264764402700894256),(1728,15436791927),(1729,123709354033309),(1730,1139539913710534820),(1731,562187348275498763073344709732034985476134),(1732,1148547113099509926),(1733,11806353092076122800153),(1734,25233776681),(1735,940942028867007175288410374204),(1736,69823915659915026832359586),(1737,5172638435092511390874331198775351),(1738,9408979023553500029150),(1739,1148541614467727558),(1740,10883930309550351187974),(1741,94905178124557991190700058),(1742,13909399033711776538660),(1743,572025879401398332),(1744,13909912441870072168484),(1745,1148542164492017842),(1746,9371783744745506840637),(1747,126456052047991),(1748,619044377030187124733630783666),(1749,128106528039079),(1750,9445881518899301408958),(1751,70125113998062017867710609),(1752,138552827412505),(1753,11437553315291882373142),(1754,1044962120432017571),(1755,65139919988403118505392991128179048454),(1756,1603350193733672996),(1757,77378373745328265700499632),(1758,1040457421293019305),(1759,9408970009756571443397),(1760,8117526774612426276996),(1761,126456722931761),(1762,106115154288788),(1763,116561118134321),(1764,1711437685778587713),(1765,139100973129882),(1766,38388006954236044078710832),(1767,1144007225158811774),(1768,76774648705282249220989054),(1769,208915733127233),(1770,1035945023156428902),(1771,1022438075987951764),(1772,101167016345637),(1773,9408668240540568248489),(1774,1107986675685277831),(1775,64383048427811054055399572),(1776,42374213577183544972411760654457168039),(1777,950352441181880454),(1778,7859263336088056529030),(1779,633902378359595186578265948374),(1780,9445881518900173562039),(1781,9076626847213796245663),(1782,5152341175044940268721173840601251),(1783,9076870068535265927331),(1784,8634107667922820505748),(1785,609133602644387476056846033062),(1786,1053967671761666148),(1787,1657385143259897873),(1788,13577938670708035747905),(1789,9445872513899741094076),(1790,1657385142992019503),(1791,1878069772278399068),(1792,128657491853336),(1793,138553498501145),(1794,881479806750528351035410128994),(1795,117110539223197),(1796,1031441426750709908),(1797,114910240514180),(1798,828760199313653893),(1799,10920936398134553395236),(1800,9445881518899435651262),(1801,1031427680707567764),(1802,37783433323407697774977036),(1803,14647093138680357363716),(1804,14094172729670303137886),(1805,1697926886896476220),(1806,477902286077393010711875289232),(1807,5071174386037480880090008339480710),(1808,9335106465120168362038),(1809,103366643875988),(1810,66498447197149730050310276),(1811,1711436585864364092),(1812,1153060609606656188),(1813,959382182841000069),(1814,13134644787616005259300),(1815,126459139391593),(1816,1148548761561784510),(1817,1396170314471628838),(1818,906210194015870844047968247847),(1819,1693493113303924777),(1820,572016533284118576),(1821,4686036000205347209264),(1822,1333091880732508196),(1823,140204578537635),(1824,7859042644311810392092),(1825,9335106465120504160280),(1826,25233760311),(1827,990909030104055942),(1828,75566940483363176556175494),(1829,324047161981408834963733096024566796890998408252637190),(1830,139102651064477),(1831,8560226109437932511365),(1832,9335160516013486391474),(1833,59380540940324),(1834,76170185795474934163742844),(1835,999917329072046263),(1836,69827377823804),(1837,31435797845050211751428104),(1838,108203214782565496453390406),(1839,1950094376940568624),(1840,1153060608666992827),(1841,628950013739494313620378484924),(1842,619040748924427585254398927002),(1843,117110941868189),(1844,1153060608667254977),(1845,1333122667058085924),(1846,9261319493223376789691),(1847,517282369375152203173858713549940847779846),(1848,1711437685778513949),(1849,123616244075262640916799494),(1850,11806353092076122742809),(1851,1441256888481579056),(1852,9335160513813053661347),(1853,5071211536932491250450796930990230),(1854,1031447471044313184),(1855,139100771778708),(1856,76776124724053316537417916),(1857,954856040809250900),(1858,238048629997628),(1859,37783433336941040001097769),(1860,1736801),(1861,959370087273791645),(1862,959382729979379844),(1863,8523427203479959142534),(1864,14647039066893768007684),(1865,3456776132010745004018079223040450416768843780),(1866,69827377463337),(1867,864784048261840960),(1868,1008899236337696864),(1869,1441187619047702569),(1870,1441187617638187037),(1871,1441220604597878825),(1872,117661972045908),(1873,1711436583045398557),(1874,1135008819244875816),(1875,4685936901222000189481),(1876,117660629868608),(1877,9076816018191502762162),(1878,1697926886695166046),(1879,837769594772398143),(1880,1031424381300129846),(1881,125905155538984),(1882,1139545960823275707),(1883,1135007166018068534),(1884,122060220588179),(1885,9261296970277437530260),(1886,1008923425392205920),(1887,1441187619047546909),(1888,117110539059357),(1889,1035953819450753126),(1890,112160857497732),(1891,130307833233605),(1892,15385071003414905258020),(1893,210015244378174),(1894,76170185777452288376840253),(1895,8117526760319244992646),(1896,115762506486913437879214140),(1897,206714964467753),(1898,9076856556085707235506),(1899,1860056469052252182),(1900,9335178527111715979421),(1901,963856087063429145),(1902,92919806705688),(1903,1126004373065261226),(1904,103366375317652),(1905,4382518401253944540209882745913572929877098500),(1906,3166831055063687137960035354970245111832805382),(1907,11437373172956323569689),(1908,8744815140217403359386),(1909,71032546210019588858683541),(1910,139100771778597),(1911,402938189067800919618494819228475361198084),(1912,1603340847884836905),(1913,6088155213235491242012),(1914,851272692442398748),(1915,13577375652584423727169),(1916,1040456323258032262),(1917,4686036001857164771376),(1918,4686036001307274739760),(1919,1711436583985127484),(1920,334876068696045345795347235086906942619805),(1921,1022407834921386116),(1922,1657385142992019521),(1923,4612235522460093292604),(1924,69827377504318),(1925,8523251547150365376678),(1926,1878070871991296065),(1927,11806208974138462412817),(1928,10872741912),(1929,9335183030162460082276),(1930,68916593709524452335140924),(1931,116556755902488),(1932,1031427680707518597),(1933,1657393389731905584),(1934,16040902827),(1935,13134568226422340206597),(1936,1891572323615285313),(1937,141304291393633),(1938,9372085500766833582206),(1939,135252212244520),(1940,37783433354935644885319712),(1941,77078097640791172657332390),(1942,7084410014100092207265),(1943,77077286146200209800552631),(1946,8117414155484147122321),(1947,2150173130585465956271489454456860),(1948,138554371817693),(1950,8449568162991865888902),(1951,75566940577958013473226930),(1952,9298122851643283415063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2459422,get4 s2459422 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2459422 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd841858bed1519 0x270c35f40ed81da 0x29943db83d1144a 0x360c45d816306fe) (w 0x1ad4237825f1a1e 0x57675b8bf717da 0x123c24684311881 0x303424f8d610a82)) (q (w 0x299423785f707a2 0x1a7c3518bb91216 0x5761b080ed02ba 0xf441b9c4c712e5) (w 0x1d1435a841d9a1e 0x3b0446a465d86de 0x360a463cac70612 0x2bcc1b949c388de))) (q (q (w 0x3cf41ea43738366 0x29b60d986b51a1e 0xdbc3a283731b62 0xa9a1b9c3611122) (w 0x364c4438b3d9d4a 0xeb446a85130192 0xdfc1bb858b02c6 0x20e441889e314d2)) (q (w 0x26925f4c6710ae2 0x26dc35984b9083a 0x1784316874517d2 0xd84463836f04be) (w 0x394a1b9c3731366 0x26cc0cd841d8c5a 0x19746d848c78366 0x13044cd88c7136e)))) (q (q (q (w 0x11bc571465d91e6 0x1ac2463ca2913e6 0xb32229c45308b6 0xb3222dc28305ae) (w 0x20c2358c189031a 0x1afc41788391c96 0x432571c3010d92 0x28ea086c47308e2)) (q (w 0x7d40514a3b8312 0x24640c481b903e6 0xa6c16782d11bba 0xa0c092812d165a) (w 0x10542c341258d6e 0x13920f9c54509be 0x48476741f58dbe 0x79c16c8ee11e4e))) (q (q (w 0x1cd2090c0c90d6e 0xafc36e869d0c26 0x1adc1418a4f002a 0x2cb636e8d588b0f) (w 0x2fa603b80b70749 0x3a25f6c5e913a1 0x6dc1d34bf7828a 0x3082620caf3035e)) (q (w 0x3245c54c219c7e 0x2e2e1418a070062 0x184e3a286130e55 0x2ad26acc5131519) (w 0x11bc61085131716 0x1adc28e8a071ab2 0x256c0dc4b8b8506 0x2e2c00480150dba))))) (q (q (q (q (w 0x3b846ac846f1842 0x1adc14180c9140e 0x2cf25c5c51d0a16 0xa0c156819b034a) (w 0x29a44188a54967b 0x26cc4db8b3d14ee 0x7cc3094a55875a 0x293c36e80e30d3a)) (q (w 0x37745f483a5002a 0xa0c14d8c210062 0x144c28f86b71cce 0x2e2c08f851d0a16) (w 0x15120f9c0c9091e 0x2dc527858701c6 0x142c28982830192 0x2de5c5811f0a3a))) (q (q (w 0x1bbc37986c90e9d 0x184e26288b28b0f 0x1afc351874f9356 0x29542c38845144a) (w 0x2e2c17d8317091e 0x147c28980c909ce 0x5c1d288a294ab 0x5409b800d082e)) (q (w 0x142c28e8a55165a 0x228e06482830d6e 0x295659685e11be9 0x346fa85d31019) (w 0x1fe259ec6dd1c7e 0x38325c5c80d0ba6 0x2eaa5f4c28305b2 0x364e0648be91c56)))) (q (q (q (w 0x2cf45c58a47026d 0x7cc1534a4794aa 0x29546c98a47016e 0x1adc285851d1146) (w 0x37c205bc0c90506 0xa0c06480b71abe 0x11bc6ac40b78d6e 0x3cbc39540b7816e)) (q (w 0x167c30587450e5a 0xc1448841f38d6e 0x3c0a28ecac7127a 0x29bc6968bd30062) (w 0xc5c1ae86e11d82 0x32424882830e22 0x2adc54648a3816e 0x24b2523c0b70192))) (q (q (w 0x12e449a4a55898e 0x268259ec89f158f 0x1afc33c86a519fa 0x23aa666cccd0bda) (w 0x364e44c8d598972 0x1b244e182d9199a 0x36766ce89d0999b 0x270c6668bad1139)) (q (w 0x33346d888b4999b 0x399c28e8a471386 0x387c0148404999b 0x3c0402e814b10c2) (w 0x2b645ee88a317a6 0x3b0417882f31a5a 0x333418b835d0dc2 0x3243888a471386)))))) (q (q (q (q (q (w 0xb6405b86b70506 0x10160d783a880bb 0x34b44518f1917a6 0xc5c1ae86e11d82) (w 0x124a451c2830e22 0x1a4c2398c81078a 0x2dc35b82830192 0x291e05b80c9091a)) (q (w 0xc9474f86c91995 0x3c9c5e988711226 0x291c00780071122 0x147435b82830e22) (w 0x1476733805d1146 0x26dc49d8e9f11e1 0xf4c6c485fc948f 0x11bc5658cb7077a))) (q (q (w 0x84c36e895b0c22 0xa0c1b182bd0332 0x15fc45182d90d6e 0x2b6602e851d035e) (w 0x12446af8dbf0d39 0x173411f821297a7 0x76c1e981991b12 0x8fe2bf86b715e6)) (q (w 0x1cbc623807b0a89 0x167c5c187450e5a 0x11bc3498e671646 0x1adc05b8bd308e2) (w 0x7ca640c0c90506 0x320450783bd1706 0x1a4c2378471047e 0x15fc0d78ad917a6)))) (q (q (q (w 0x32402e88a30a3a 0x2dc35b8e670506 0x315479f8d3880bb 0xc8450380c91db2) (w 0x1c34204864083e7 0x2dc36a81f30642 0x124a11fc2830d6e 0x1c34064851d8866)) (q (w 0x228e05b86d50642 0x1adc141823f026d 0xa4762423f8daa 0x2b66093812d021a) (w 0x2e0e06480b70925 0xd9448c810d1e69 0x6e4008818905aa 0x2b645fb8b830062))) (q (q (w 0x1a744a3846f08e6 0x228c11f860d0c22 0xc84503870d03e6 0x1adc14180c90daa) (w 0x84a086c2d9016e 0xd8c15e81990c22 0x176086805c83e7 0x1ac41b1887913ed)) (q (w 0x10ac09281210372 0x2dc6b183c90812 0xa9418b86b71bba 0xa0c02e82a70062) (w 0x11bc074410d8192 0x624610836505a2 0x32415380130d62 0xedc35b828300ba))))) (q (q (q (q (w 0x48476781b88243 0x1adc6ee80b7021a 0xa0c02e82a70062 0x11cc5e9410d8192) (w 0x4340d7859319aa 0x377406482a7016e 0x17635b828300ba 0x124a086c1b70809)) (q (w 0x17606480b700ba 0x338205bc635162d 0x2c8446c4121864e 0x24e40d288dc824b) (w 0xc9c10a89e0847f 0x3c44441891304f2 0x44448886910e2 0x18d44e942bd800e))) (q (q (w 0xb4649c893d1222 0x79c0ae865d06bd 0x101635389d08793 0x227436486350bce) (w 0x22d445888a51136 0x282444e45938792 0x19760f386a701da 0x27cc32e815d1135)) (q (w 0x21e60f38587107e 0x2092451ce031169 0x33c527882301da 0x144c08f88a310f2) (w 0x79c02e80c909ce 0x6e414a831705f6 0x11cc15e83a8852b 0xc5c14a848d08de)))) (q (q (q (w 0xa561b7805d0192 0x277a15ec3c91135 0xc9c13c8a8b042a 0x1a9c2c9889d151a) (w 0x18d472988b30616 0x79c076819b1162 0x34b408087a08b27 0x360c2c947a18dc2)) (q (w 0x22cc3598b2d0f42 0xa2423986351ca6 0x3b40cd88251162 0x17414a82bd03ce) (w 0xf2445a40ed8372 0x3b602e81b901da 0xa24412815d1055 0xa560f3805d140e))) (q (q (w 0x79c0ae837306bd 0x123408f8a4e82bb 0x9e410a865d019e 0x22741448473064e) (w 0x57445a889b104a 0xa54760805d0192 0x1c7454640ed81da 0x17640e08a04823f)) (q (w 0x5764fc89f30c9a 0x5742d48c290b59 0x19340e085d913f2 0xc942958df282bb) (w 0x30cc63081bb0796 0x27e45148bf31ad6 0x227c2628936852b 0xd7e12d8c7a857b))))))) (q (q (q (q (q (q (w 0x1a341b9c5110915 0xae631682b88793 0x1afa2c9c0c31d2d 0x1b8c3b8465d9c4e) (w 0x80c125821c8e3b 0x1df43ce825913ce 0x18d436486f11096 0x59427a824b8606)) (q (w 0x33c442282d082cb 0xb4649c893d11ba 0x1afa3d0c30305c2 0x21e63ff8a25081e) (w 0x2374451c5e5108a 0x21e62f288789227 0xd040ac80d10ed1 0x1d243b286530a66))) (q (q (w 0xed407b87c10f7e 0x1c2a068c41b0e8e 0x2bc43bb84c5149a 0x20c40688ec882b3) (w 0x1640ac866d0c0e 0x96410e821f0406 0x21e441087990cea 0x24bc4948e53098e)) (q (w 0x23742f2889f10de 0x3420acc3030c5a 0x164433686750406 0x2cc419c8aed0c42) (w 0x29a43bf8259043a 0x20dc512879d0f2a 0x18b42f288391062 0x11f40ac40d18606)))) (q (q (q (w 0x1e8446e825b1272 0x20440c281af0542 0x32445f802d0186 0x3b8a0acc19b0b26) (w 0x87c3b380a900b2 0x1e5c5978caf04b2 0xc0c3c7879113e6 0x14ce36d870a8153)) (q (w 0x181e58b8e270eb1 0x179445f830f1226 0x19023a3c62d11ba 0x1dc43acc409082a) (w 0x1d1c49e809b0db6 0x24e406481591222 0xa8414c81af0316 0xb406188110336))) (q (q (w 0x260415e41598b26 0x2044438887f0e3a 0x244418182d0857b 0x34606886be85a3) (w 0x1a7434f87478bca 0x146c2848c2f0dae 0x121415e891105a2 0x63c49c825b02b2)) (q (w 0x23740c281af0316 0x164c44f8811117e 0xa8414c80c30192 0x11f4437892f1252) (w 0x1c5a0acc02d0336 0xa6619f82e50456 0x83a15ec5e10d7d 0x62c107c2e9047a))))) (q (q (q (q (w 0x872168cc03178a 0xba631688790f32 0x37bc0e784490331 0xbc219fc5831ca2) (w 0x17847164449841a 0x138c28f809a8b27 0x323c009818b113a 0x20e44f18f170372)) (q (w 0x1a8444c85e90d7e 0x144472347679162 0x1d9a08fc473023e 0x16442c7861f0ade) (w 0x1aec16c88990bd2 0x22c41d68a771166 0x1da660982a48ecf 0x1dc614182d91585))) (q (q (w 0x18f428d8dd70b3d 0xf146c28b071c02 0xef45074777836e 0x38023c7c48d08de) (w 0x1e3c65b8d850c7a 0x1e3e0d7848d08e2 0x22bc3d0c3bd12c5 0x1e3c38285110b3e)) (q (w 0x6bc143857f0552 0x22bc3d08d848f1f 0x142428d85111c02 0x1ddc41284731c8e) (w 0x14e46ca477790ba 0xb2e0b482ca8f43 0xddc1bc815b180d 0x192472e47bf89de)))) (q (q (q (w 0x1f0676088968c93 0x1dda438c5091c85 0xc5473047778f1e 0x12fc06388aa8f1f) (w 0x1e846a58dac90ff 0xb9c09d87188f43 0x1adc795413b8682 0x251e1458f0a9227)) (q (w 0x1a724efca631825 0x13547238ef9050e 0x28340a9854709be 0x1ae423783d11516) (w 0x1c4442e89e7951a 0x3a32504c9f71e2e 0x2bcc4e08afd035a 0x17ac4524a4f8af6))) (q (q (w 0x2bcc0d78c1294ef 0x217453b8ac39d1e 0xefc5fd4ad99e2e 0x1234249846f08e6) (w 0x2b6472288b0962f 0x2b6644d86a10d7e 0x304c35c8287067d 0x16743bb8a0f090e)) (q (w 0x15ec0d985f515e6 0x1a741438e46867f 0x2b0a3bbc6b908de 0x30ec44b4ac390ba) (w 0x6ac44c82df1d7e 0x281c44b4b8386de 0x3c5c0b382fb0612 0x226c19982871706)))))) (q (q (q (q (q (w 0x3c5c56188b113c6 0x2f4e6098b169707 0x2b6441c85111706 0x22d25c1cf171412) (w 0x2b0c4588b831b92 0x3c5c56c88311082 0x3060608b169707 0x1ae46a28e791825)) (q (w 0x20bc2378d3f113a 0x283c78b8a0915b2 0x1a8444d83331706 0x8bc6024bf790ba) (w 0x33c44b82b1061a 0x1c5c295895f1386 0x2fdc45a86c3172e 0x229450784b508de))) (q (q (w 0x20bc4f98a291706 0x216c44d833315b2 0x152c350885d114e 0x2ba2158cf171412) (w 0x210438b83770cc6 0x20e44188a2913c6 0x198e36186a1105e 0x12341b882d91bc9)) (q (w 0x199c3774ad990ba 0x338c6098ad909ce 0x173c36182b10c8e 0x1a8418686630d7e) (w 0x13ec36546679e2e 0xde42778bc302b6 0x21444f1884106ee 0x216c333871710b2)))) (q (q (q (w 0x1b0c35088a71142 0x21047374667861a 0x20e4418863913c6 0x216c1b886bf13a2) (w 0x226418688a71142 0xc9419a8283143e 0x1a8415886c30cce 0x20c478688b0866b)) (q (w 0x2b6450786bf1586 0x225c06485131386 0x3c5c50486a1066a 0x339a19ac8b50562) (w 0x213c19f8c4507a2 0x1aec1418ad905b2 0x14441b881d50b9e 0x282419a82b10e22))) (q (q (w 0xf44618433f9e2e 0x17dc15886bb1b6a 0x282419a851117a6 0x21746e046679e2e) (w 0x2eba427cf1708de 0x1c4442785831856 0x12a415886bb06de 0x14443338a0f08de)) (q (w 0x199e78b83351412 0x1d9a427c0c91e2d 0x2a3c19082a90336 0xefc68a83bd0182) (w 0x213c6a28493141e 0xcd428882b110ba 0xcfc35f883114d2 0x30678b8a090d42))))) (q (q (q (q (w 0xeb41de8b4f1161 0x14446a28493141e 0xc240d282e88ecf 0x22c40cc820104ca) (w 0x283c6228ac3053e 0x217477c82830d76 0x213e60981db0a22 0x11bc6158c8f1139)) (q (w 0x3be43b38c13109e 0x199c44c80c1112e 0x20e441889e314d2 0xcd4288833f0d7e) (w 0x1a8442e82b10d76 0x1a72060cf171412 0xc0433142b18dc6 0x3c743964335865a))) (q (q (w 0x1f7a19fc6e105e2 0xc3c37946678f8a 0x1b8c73647678c62 0x282618b88be909f) (w 0x3a4a2efc5df17f9 0x337a561c279195e 0xcf469f4ad98d9e 0x99e13381ee969f)) (q (w 0x7241da87c70f15 0x87c21285909707 0x1a3409b44258c6e 0x2f4e6ab848d0c6f) (w 0x541d283a90915 0x105e20b8017001a 0x10245b5864113b1 0x144423889c1082a)))) (q (q (q (w 0x1444320809a97ef 0x1a725fec4150812 0xa1c34f8b3b1df2 0x324c35f4c059c8e) (w 0x249c17f8c051857 0x22dc46b816317fa 0x22544da85e11b06 0x27045fb8a4d0e6e)) (q (w 0x14445b5854b08e2 0x289460286be97ef 0xdfc4d387b708de 0x58c184825f0972) (w 0x353c4da893f0bc2 0x22542888b6b00a6 0x20c435f4bfd850e 0x164434e8a690d3e))) (q (q (w 0x18b42f281a50b0a 0xeb41db89b5082e 0xa1c5b5848b1382 0x31ee25c89a6980b) (w 0x2ff447a8c0508de 0x30c06587f317ee 0x22dc06488d70a22 0x241434f8a7a97fb)) (q (w 0x26842f08e450d7e 0xdfc3db8a250972 0x301658f825f02c6 0x105c2c286110331) (w 0x14442538ba50396 0x2a5a0e5c0110e6e 0x84c20b807308c2 0x925d2c5110c22)))))))) (q (q (q (q (q (q (q (w 0xf5a640c6970b0a 0x25c1fb83ef0b72 0x2a545538461152e 0x2a3c04b8be287ef) (w 0xd9c2ad8181039a 0x1cb439584a702aa 0x1cdc1e083c90482 0x280204bc0110a22)) (q (w 0x22c444e889b064e 0x162a1b3c25f180a 0xd9c59e43c98ffa 0x2a5c0ab807303c6) (w 0xd9e6c087370ada 0x156c0c081470e61 0x268c1c38904894f 0x226a1c3c9a111d6))) (q (q (w 0x226445888b31a22 0x38bc59e83870972 0xd9c23284a70396 0x121c5ca869d0d6e) (w 0x18ec3058097075a 0x32040cc83f7082e 0x1c2c17d89d90c3e 0x25e28887370782)) (q (w 0x2e9404b8bf91825 0xa7415082970782 0x27643858af50632 0x32c0618bfd0e6e) (w 0x2fdc2888b6b0192 0x269c25c88b6812f 0x23ba0e5c0971a8a 0x17141d381cf0bc2)))) (q (q (q (w 0x173c2f689bf181a 0x377451d8860852f 0x11cc346869b054e 0xd9e24983bf091a) (w 0xd9c14d81f3162d 0x7ce246869b155a 0x2cf412f8d2f06ed 0x187c39b8a9708a2)) (q (w 0xc6419081f313ba 0x2ab46a2829715ea 0xbec1df83bd08e6 0x182c39683250e16) (w 0xedc34d8bd313b2 0x123434687370926 0x2dac04b81cb0a22 0xefc1db8b0a812f))) (q (q (w 0x7ce0558d228397 0x3a8c51f8c071e1d 0x1efa14bcd7509de 0x95475182970662) (w 0xa240618dde8537 0x30606088b286cf 0x2b7c07a80f71839 0x1d9a1c3c6cf05ce)) (q (w 0x13845b043c189ea 0x1b3c10383cc87ef 0x129e2bd8b36879b 0x227a2dcc46f1c11) (w 0x29a467a4861898a 0x27763598b2c93b3 0x2ca240ace911029 0x3b8251dca691082))))) (q (q (q (q (w 0x178c2c54a978192 0x2a744b845e38c52 0x12e426389ab1346 0x58c4594aa7898a) (w 0x278c556c26506fe 0x181a585c30d1096 0xc345858635034a 0x2da303c9b10bd2)) (q (w 0x2c2e4208a69034a 0x7c409a822d0111 0x1e544f1837703d6 0x1bbc3ec86ec9653) (w 0x1b1c2a88f368fb3 0x35d44e886f30cea 0x1dfc41888410c62 0x2b822a8c6bf106e))) (q (q (w 0x2b8259bc6e50dc6 0x367a5b0c6df0dba 0x2f4e2f08ba58c52 0x2f8e16d81cd14bd) (w 0x2fde2b183e71709 0x55c1998dc31401 0xf9c39e85651276 0x291425184a117ee)) (q (w 0x357415686a11442 0x2fe66a280c308de 0xc6404d88c30c81 0x128c39e8bf69187) (w 0x314c295893b0942 0x20e451489e30e32 0x1a844df8af1105e 0x20ba5fbc6cf08de)))) (q (q (q (w 0x2fdc57880cf1dae 0x230c491833d137e 0x357472383b717f2 0x268c4b889b108de) (w 0x223c25c84c7154e 0x1c3a461c9b711a6 0x1cf418f8af51a92 0x25c1db8c531276)) (q (w 0x24ec39e8e6897ef 0x113c21989b918a6 0x11bc6ae8bf71a42 0x25c2227c9e31166) (w 0x26fc5354bf7898e 0x20e45fb80970e22 0x113e4598589089e 0x22cc2278aa71361))) (q (q (w 0xb9c50586ec889f 0x2a9e26088b29417 0x2ff60648bf99332 0x23c0f48d991905) (w 0xacc17281310446 0x1e9c3d7876d06f2 0xc9c13c86a713c6 0x1bb4334876c811f)) (q (w 0x71a0f4c6c90602 0x18143e887871742 0xb942688229030e 0x7a43d987a905ce) (w 0x109c19382790566 0x23c42586ed0dde 0x1b2418086a70d7e 0x134408880fa830f)))))) (q (q (q (q (q (w 0xde44e886ef014e 0x210415a82e70262 0x27cc3d489e3011e 0x1a9c41788391062) (w 0x1b24180832704f2 0x23c10a8186811f 0x25644468279064e 0x181c4db408f930e)) (q (w 0x2c430c8956814f 0x11cc1918aa914de 0x6ac0d8880d1422 0x3ee16c805d0366) (w 0xef41868bd31361 0x11bc4e1848f11a6 0x131c25c89711346 0x24ec4dc86131356))) (q (q (w 0x4c61d685908223 0x26dc6a284b91345 0x22cc30989ab0222 0x7a640489b08223) (w 0x7a210acb3b1d86 0x3a720f4c1631676 0x128c4d1422382c6 0x29e45d544d18972)) (q (w 0x2894302c6bf0b9e 0x7a42bf82230f6e 0x203459d88f1042a 0x2ff446981630196) (w 0x7a649d81111166 0x26da10acbf71165 0x314c49180df1c36 0x26c415e883913c6)))) (q (q (q (w 0xa8c17d821500a6 0x22cc0f482d90356 0x32c5fe880d11a6 0x2cec141888f0222) (w 0x2662088c93b1372 0x24ec08881e98002 0x29c46941119372 0x26642468a390a22)) (q (w 0x2f4c4db40a78982 0x3b8408f82fb1362 0x26ac44780a711e2 0x30c00989b90c26) (w 0x22cc260899908e6 0x26aa053c1111276 0x30c23986131466 0x22cc26089990222))) (q (q (w 0x3aec18b8d2c842b 0x2f0c0b184e711a6 0x291c18583251896 0xcd44f188411246) (w 0x266406188391062 0x26dc478893b0982 0x1afc7048baa8447 0x29c3b882150446)) (q (w 0x13044cc80c308e6 0x26e459d81111166 0x123c2818b22814f 0x1812088cd5f091a) (w 0x11cc237810d1b02 0xf0c5b042158d2e 0x15fc4c0869d0916 0x44406580c3101a))))) (q (q (q (q (w 0xa0c44782151abe 0x29c35b86131356 0x234c1868aac8223 0x24ec47880a700ba) (w 0x446088883913c6 0x1dc45368a7b1ba9 0x223c4db811105b2 0x29c35b86131356)) (q (w 0x18ec3d08ae08223 0x1cdc36a8ac10e0e 0x184c4d581110a22 0x268a088c0a70d6e) (w 0xf544b88d0f096a 0x1c4430989ab012e 0xc8a10ac0a70d6e 0x30c40681cd1226))) (q (q (w 0x3ec15182a70196 0x26dc30388f105b2 0x1744698111042a 0x2fe4053893b0506) (w 0xc2c31a8d8e814f 0xf9c1f580a281f7 0x24c41c0838307aa 0x44635e82cf145e)) (q (w 0x18d44788b3b17d9 0x33544d881ab1842 0x1b2408880e31d86 0x10c449189b700c6) (w 0xbec188831f0062 0x3224153848f091a 0x1af416b8283111e 0x44623780a71cce)))) (q (q (q (w 0x85635086c91e0d 0x852111c3bd17ed 0x22cc11189b1137e 0x26dc188892305f6) (w 0x1a7210ac0a7063e 0xd4c5b0845b0326 0x29c14182151372 0x30c406846f0d7a)) (q (w 0x2fda10ac1110196 0x8564598215076e 0x26c40b2c1a502c9 0x10dc287859f1356) (w 0x64c478869d16c2 0x22341a9845b1666 0xb5c141898712b2 0x234c23788b30d7a))) (q (q (w 0x61405c80a71cce 0x64e06580c3101a 0x6640e68bed11e1 0x26042c2869d0c36) (w 0x1b2431a84c51356 0x13643078ae08447 0x15fc65b869d086e 0x64c59d82231362)) (q (w 0x248c4db82151aba 0xbec188831f0542 0x11bc45986bd0506 0x32c061880d014e) (w 0x113c43b41938222 0x1b5c570851b15f2 0xc0c78389b70db2 0x17a44918b3b0d82))))))) (q (q (q (q (q (q (w 0x26c41a383530d3a 0x298c358818f11e2 0xb5c14182a314ce 0x399c469846f0d7a) (w 0x32c061880d014e 0x2032053c1930222 0x13044cc41118196 0x29e45980a70327)) (q (w 0x6bc4d88305150d 0x12e445942158d92 0x29c19ac9a30447 0xe5c1a88984814f) (w 0x1cf457b4383873a 0x6c405689c6889f 0xc4416b8a571912 0x1c40a18e1c89b3))) (q (q (w 0x38da302c10900f6 0x181e2c88a691062 0x10f44b88461189d 0x9d430383ad075e) (w 0x46c08e89991c5e 0xbbc459860516c6 0x6ac0c5863511e2 0x66c761880d1362)) (q (w 0x1a5415182a5005a 0x26dc37086e5166e 0x8cc108411b8db6 0x10f65088bf8875f) (w 0x1574268411b8236 0x266462786890d26 0x29c0f98a111166 0x1d1a268c695054a)))) (q (q (q (w 0x250c45988d30982 0x2e4c32d825b048e 0x223c44687390dae 0x23c44d8898712b2) (w 0x18166788844848f 0xc14303c6350dda 0x6244788247136e 0x26c40c281ab0316)) (q (w 0xe542688ec3101a 0xa8c016819b0d82 0xa94053811b1246 0x12f44cc42478d2a) (w 0x284430dc9ab09a3 0x299c4c2880d02ee 0x92a32dc02d111e 0x3b0c40689b1030a))) (q (q (w 0x13d425e89991422 0x5cc0bb88d31356 0x66c4c38959111a 0x2d8c26844bd82ae) (w 0x328a268c9ab0306 0x334410e825901f2 0x1df43ce8113022e 0xc1427c86f11096)) (q (w 0x61435380d08cd3 0x3b0c40689b11c5e 0x234c33489991422 0x88431884d102fa) (w 0x196c47884bd0102 0x261c4ac888f111a 0xb405c819b0d82 0xa9404e824902ae))))) (q (q (q (q (w 0x29c48586950546 0x1ec13840d19166 0x12f604e81838306 0x10cc4f7848b0199) (w 0x12f428a870f0c7a 0xa8c152802d0d26 0x1b6457083910d2a 0x248c06889b70dae)) (q (w 0xe4608782470236 0x5dc25ec4c51355 0x22cc4478391130a 0x5f430d4391848e) (w 0x22cc1c888d316ca 0x1a5412380d1136e 0x1bda068c11b1246 0x181410a42478dd2))) (q (q (w 0x91c1c8c9b7042b 0x6bc0d589b111e2 0x66c4698b1316c6 0x248c34a82a50546) (w 0x1ce45c98746848f 0x13464c38959111a 0x26c40c283918722 0x2844761880d1166)) (q (w 0x66c0538bf908fa 0x1a5415182a5005a 0x2032123c2471246 0x91c4788a67087a) (w 0x3441cb83930492 0xa8c152802d0236 0x19446fe40d18d2a 0x91e42087668237)))) (q (q (q (w 0x32c155443d9062 0x299c40681b10c37 0x33545bb465b9422 0x203406582ab054a) (w 0x248a334ca11111e 0x234c45982f10722 0x2d8c4d8819b0316 0x6141438a630546)) (q (w 0x11f432d88f10cd2 0xe5c1c9824917f2 0x8521c8c0d1014e 0x96c26842158336) (w 0x6140538215136e 0x113c0c142158336 0x29a42074183813a 0x26e2054c7910152))) (q (q (w 0x139429585391546 0x25c44a98ae108e2 0x41c30e80a90672 0x23240bb82750472) (w 0x59412589ab09ce 0x17c0c189b70c6a 0x8541ca8249013a 0x63c17889230606)) (q (w 0xa8c4d8819b0316 0x22cc0c2828714c6 0x32c064880d11a6 0x2564447888d0172) (w 0x344053890b130e 0x284423e839102ae 0x123a02fc65b11e2 0xa9434d828719aa)))))) (q (q (q (q (q (w 0x223c508805f0556 0x2a635a872c80bf 0x367a02fc05f17f1 0xa145a940d1861e) (w 0x248c1a689b882cb 0xaaa0c1c6c90d86 0x60c4e841118222 0x3a2c46942158c6a)) (q (w 0x854182830f1246 0x266432d88f10bd2 0x242c353805f154e 0x10ec0944215814e) (w 0x1b541b68ae1029a 0x1c3c11b86d90dae 0x1e0c28c839d15ea 0x1cf402f80a702fa))) (q (q (w 0x2d64570414d936e 0x2bd42b486d90dae 0x14440c9424b8e7a 0x29c1b681550496) (w 0x113c0c942759356 0x8dc13a86d50327 0x1cf4459805f073a 0x8de10a89ab136e)) (q (w 0x1ea43be827f1dc9 0x1784535882f1072 0x139c2888999017a 0xc0c4c38959111a) (w 0x3e451e40bd9372 0x278417387190c42 0x1ea45148a69195e 0x29ac417883113e6)))) (q (q (q (w 0x2b840cd84190bc2 0x1a5436c86d70546 0x26e436780bd15ea 0x55c464822106aa) (w 0x248c13c8303046e 0xc944c38959111e 0x242c45986a700be 0x234c4db873d014e)) (q (w 0x2f610a89ab029a 0x2c3c2828ee915c1 0xd2c299878f1c52 0x2f414286db1cfe) (w 0x26dc02f89ab0e7a 0x3ba4732405f842a 0x39fc06f834b161e 0x131402f40bd850a))) (q (q (w 0x1b5c570405f9166 0x2cc4341414d8db2 0x3b0c088421584b6 0x26c45fc8a631422) (w 0x1a2c708405f80be 0x10a4010821e8223 0x16427d826108ae 0x81c00287d10ed6)) (q (w 0xa643f587ef0fea 0x1e7429a8adf04fe 0x3dc07c87a91452 0x20fc425884901ea) (w 0x9e45748aa31416 0x223419e86310d92 0x369c309898712b2 0x242c18e88d305f6))))) (q (q (q (q (w 0x26dc1888923014e 0x23c2002c05f063e 0x2e844cc89bf14da 0x1a9c44784c10d7e) (w 0x26ac45980a71216 0x1bb44228a250c26 0xc4449186c905f6 0x17c18f89b70c62)) (q (w 0x88c4d180051372 0x1bbc3d589b0800b 0x1cec55e405f950e 0x1b0436181831372) (w 0x60c187805e8307 0x131c4d1899912e2 0x210445984b90982 0xb744788ba11062))) (q (q (w 0x14053890b0d4e 0x268c4e1899880bf 0x17c46984b90982 0x18ec570405f9166) (w 0x1e3c71485051566 0x1416e86db0a66 0x17c4db831f0e7a 0x37ec5704183821e)) (q (w 0x81e28a8505029a 0x2bd4387863d0299 0x26dc39e831f040e 0x96410a422180be) (w 0x27cc3ce879514d2 0xcf441788391062 0xc0c2f681a5179e 0x2dac0c942158c5a)))) (q (q (q (w 0x25640c18923042a 0x29c48588b3130e 0x17c4db82211362 0x1600282dd11e2) (w 0x4b409480bf07ed 0x2bd4387814d0876 0x5f43c185190496 0xc7c39e800511a6)) (q (w 0x2512002c05f136e 0xc14173405f850a 0xd3430b8730829b 0x1425e4183928a) (w 0x1b3c52040059166 0x8861a1862a8327 0x1baa111c6311831 0x297211bc6c709d2))) (q (q (w 0x351419a424b8512 0x29c485808f136e 0x25a13ac0051276 0x242c26389711186) (w 0x22cc4db8511014e 0x242c047827517fa 0x9d6002893b014e 0x26e45b58737157d)) (q (w 0xce64db8005014e 0x7a600281e91275 0x2c621a1c9eb00fd 0x9d40f489990672) (w 0x29c4858923011e 0x184c4d580051276 0x6cc2f688f08673 0xdb62be85cf0b36))))))))) (q (q (q (q (q (q (q (q (w 0x1c141b687bd00fd 0xce4282820715c2 0x7a44dc8ac10e6e 0x242c04789b70d4e) (w 0x9d4002893b014e 0x23e49186131356 0x29c48583431c89 0x23c4d880051276)) (q (w 0xc3414d408f9246 0x20c4420883913c6 0x81e2a88c4a83d3 0x20e40f489e30616) (w 0x22341328ba10bda 0x242c353898712b2 0x2a9c002893b014e 0xa6e4e1833484eb))) (q (q (w 0x266430989ab11a6 0x14c5db4335954e 0xcd40f486bf137e 0x2a9c4cc827511e2) (w 0x261c4ac888f111a 0x242c353808f050a 0x9d6002893b014e 0x26e4000829b1331)) (q (w 0x1449d87830e6e 0x160478275136e 0x9d44db85110e9d 0x26e446188b28537) (w 0x184c4d580050e6e 0x29c485829b0a66 0x23c13a89b70632 0x2f8c588400597f2)))) (q (q (q (w 0x29ca047c291068e 0xa2c17840a78e72 0x29141794275868e 0x291214dc0130522) (w 0x2e6c17882ef0526 0x1b84396872f0536 0xcd63c686528527 0x217219cc5d713e9)) (q (w 0x1af41b6c8830972 0x2f3c432439190d2 0x13045178a508853 0x14ac5ed444f9e22) (w 0xe44227836c897b 0x1bc0208011007a 0x2ea21b6c07900ee 0x1a9c35f8429012e))) (q (q (w 0x175c002439186da 0x12fc441887515ca 0x173c01f803d095a 0xef42f0888a8853) (w 0x173c020803b07e6 0x220c35c8d40889f 0x179c25a888f1116 0xe4422788750bb6)) (q (w 0x10a45288041007e 0x1dc1b686a70d7e 0x2e2a1c8c06f00f2 0x21d457283f3077a) (w 0x6425884c31106 0x173c2148a510722 0x1c01e800f0d7e 0x10401f803b0022))))) (q (q (q (q (w 0x1a9c03c807700de 0x3c55a403b86da 0x26a01fc011000e 0x15c4436858b0c3e) (w 0x14ac1d680050326 0x11bc2508d5d1516 0x1dc0378041007a 0x25c288836d00f2)) (q (w 0x44003800f17f6 0x20bc514836d0d4e 0xec01f883114d2 0x3c54e8bfa8077) (w 0xea037c011000e 0xfc037888b089e 0x21d4263885c8077 0x130442e403b8076))) (q (q (w 0x3c01d803f906a 0xfa01dc011000e 0xfe0088007001e 0x1b0c2278ead0d7d) (w 0x1ad42958005112a 0x28bc25088751516 0x3c445fd84c708de 0x44003803d001e)) (q (w 0x22441b686a70082 0x2bd2003c03f0076 0x842c5400f8e72 0x178433940119ca6) (w 0xa1418889408077 0xfe2d185fc807b 0x17ea020c5a307a9 0x168c1eb406f8b46)))) (q (q (q (w 0x1e62bd800480ef 0x27b204bc5810009 0x16cc002436d8b46 0xf562de80048723) (w 0x121ebc5af0009 0x16c400244298b7e 0x13462d189be889f 0x1227dc5c30009)) (q (w 0x1714002457b8b92 0x16be2e380048b03 0x7922d8c5cd0009 0x168c0f041e58b46) (w 0x78e2d181e283c3 0x122d9c5f30009 0x17dc00245bd8d76 0x170e2fa80048b7f))) (q (q (w 0x122e2c6b90009 0x16d400245c78d66 0x7560ea80048b6b 0x122c1c5830009) (w 0x16ec00245c98cae 0x173632a80048b77 0x122edc6590009 0xf4400245b78b6e)) (q (w 0x76e0ed800487a3 0x120e7c1cf0009 0x74c00245c18b82 0x7760ee800483a7) (w 0x120ecc1d90009 0x2c9c00245e79516 0x17d657980048be7 0x122fbc5a31085)))))) (q (q (q (q (q (w 0x2e8c00245fb972a 0x184e60680048bfb 0x12310cc030009 0x333c002462b99c6) (w 0x195e62d80048cab 0x1232ccbef0009 0x3644002465b99da 0x1a0e54d80048cd3)) (q (w 0x12358cbeb0009 0x307c00246b39af6 0x172e2e580048d73 0x1235dca1b0009) (w 0x14bc00246f1959e 0x9e01380048a5f 0x12226c44d0009 0x205c00246458c8a))) (q (q (w 0xb0e16180048def 0x123a7c82d0009 0x1b44002476b9b6a 0x1e0e6c480048da3) (w 0x2cea3c6cbc50009 0x288c00247a18b46 0x1ebe2d18d808f57 0x123f7ca8f0009)) (q (w 0x394400247f5975e 0x1de63bc80049013 0x12406c5a31cf5 0x3a3c00248179cf2) (w 0x210e6de8004905b 0x12424cb5b0009 0x1d4c002485d943e 0x21962d18b148ea7)))) (q (q (q (w 0x12434cdef0009 0x3be400246818d02 0x21d6636800490db 0x1243bc5a3188d) (w 0xb440024883965a 0x222e620800485a3 0x1219fc5a3067d 0x1ddc002488d93ba)) (q (w 0x223e4f380048eef 0x12253c4a70009 0x293c0024891918e 0x164a38004912b) (w 0x1862459c5a31e39 0x168c61c46198b46 0x2ad41b988348b47 0x20941d283a90982))) (q (q (w 0x27242524373800e 0x231e6cb8bfa9187 0x2ad2299c3190a65 0x1c1d483a7118e) (w 0x29c402180f0918f 0xccc04285cf006a 0x44c08b86bf044a 0x1df4512837f06f2)) (q (w 0x212c42289e30eb6 0x1b0c0b1830d0dde 0x139c05c880b0d42 0x123c3f28d830fe6) (w 0x12e455a88c71b82 0xea43d883a5098e 0xd600384c1106a 0xd601a83731055))))) (q (q (q (q (w 0xc0c1c34085904a 0x44e45985c681e3 0x21ea040c0070101 0x1c4544225800e) (w 0x5260038148870f 0x239a3adc0070f9d 0x1c48047cf800e 0x22a6003891890f7)) (q (w 0x257a463c0071261 0x1c20348c9800e 0xea600383a8880f 0x1042209c0070825) (w 0x1c1d54411800e 0xe9600383a48757 0x3452469c0071a6d 0x1c4b348e7800e))) (q (q (w 0x24060038dc091e3 0x25f2485c0071bc5 0x1c6b94913800e 0x248e00389849233) (w 0xc4a297c0070a5d 0x1c7244313800e 0x24ee0038de49263 0x20b24a0c00716fd)) (q (w 0x1c723482d800e 0x21b6003886c9287 0x14a4a3c0071a7d 0x1c66a4053800e) (w 0x47e003811e92a7 0x72a4acc007169d 0x1c3bb41cb800e 0x223e003888e8eef)))) (q (q (q (w 0x2252086c0070219 0x1c26c4895800e 0x1e003838289b3 0xe0e23785c50d39) (w 0x2024afc5bd05a9 0xe5c11a8145013a 0x18ac5da82cc92cf 0x35c56d497183b6)) (q (w 0x26065ec8a5292fb 0x85e10c82170cd9 0x2a4210cc7cf0e5d 0x8cc48949858c76) (w 0x244e11282f28467 0x1a724c3c6b71bd1 0x26662c185bd051a 0x19124d1c63b15f5))) (q (q (w 0x16f40ea86d108e6 0x9668e80248c8b 0x2de24d5cbbd1329 0x6474c80cb077e) (w 0x13044fb89951422 0xc7c16e8d4f115e 0x174c44749b1935a 0x1edc51286bf13ee)) (q (w 0x1a9c388833306f2 0x15fc68e8942936f 0x26e64d686970afa 0x26b46c283bd13ed) (w 0x22bc26089950366 0x34746b689f6937f 0x26544d68a8d137e 0x38924dfc8af0982))))))) (q (q (q (q (q (q (w 0x6c474c851d0202 0x1fc48f8ec10136 0x241c722883913c6 0x32428f8321152e) (w 0x22bc2608995135a 0x26fc4d489b1126e 0x191c0ea85ca8a3b 0x391478286a3120e)) (q (w 0x1ee4512877f057a 0x27dc546837f0f6e 0x14744678c430612 0x26c449b88af04be) (w 0x14764df89a90bc2 0x1eda4d8c9eb1c89 0x270e03f89bf90f2 0x26524e3c51d11da))) (q (q (w 0x22bc16f84c11d16 0x7c40a49c986de 0x2341f0822f0ca6 0x7c40f58c7f0b22) (w 0x1e5453486751e0a 0x21e441c88311042 0x6942f4825716be 0x147415689c8845f)) (q (w 0x26b44e3891f0632 0x271e4f58adc902b 0x18b45c4822f16be 0x6942f482570e22) (w 0x233c184851d11da 0x310c4db422f902a 0x26bc5df88af132a 0x20544678309045e)))) (q (q (q (w 0x233c6218e9c845f 0x20543a1863e902b 0x26544f18c8f123e 0x1afc5df88af1072) (w 0xdbc4d689af0d42 0x18fe28e88ed0bd2 0x26aa3a1c4c11329 0x347443649b780ba)) (q (w 0x11bc6c6888d0d3a 0x12e43db899f144a 0xa0c28e88ed102a 0x26dc35b89ad0daa) (w 0x265411789070c7e 0x2e82117c8af0982 0x256c68e43438686 0x18f434b859e8c7f))) (q (q (w 0x361468e8b430922 0x26b40db83c5160e 0x27cc3d9807e902b 0x256a446c279164a) (w 0x34e416f8d1d0d6e 0xa2436a8c871422 0x1a724dbc4730186 0x11cc14486d51372)) (q (w 0x26b411789a91356 0x171c41d89069373 0xc8462189b90d6e 0x147447689ad136e) (w 0x26ac11789a906de 0x20ea4dbc8af123e 0x1a3c2e38b651886 0x20ec0778a489373))))) (q (q (q (q (w 0x230a41dc2570bba 0x27dc546888b08de 0x241c16f89b91076 0x1474476836f135a) (w 0x247c4d5822f1352 0x2a3241dc9b7115e 0x11bc31f49b78706 0x1adc4fb8a8d1ada)) (q (w 0x8bc4d4883b0506 0x18fe4d589ad0daa 0x1ad42378ed51a39 0x26a44fb8a8d1ada) (w 0x26b431f8285045e 0x398c68e463f9356 0x26b436d83191d02 0x26541b7822f1352))) (q (q (w 0x247a117c63f177e 0x18fc4d7822f1932 0x1fba117c51d11da 0x63c4d482b90706) (w 0xb5c64f8a630336 0x293475e8287063e 0x8bc49b89ad04b6 0x223a0c7c51d11da)) (q (w 0x20bc4fb8a8d02ba 0x26b452686a10e72 0x1474476822f126e 0x17b435f818f120e) (w 0x8bc4d68a4d0d42 0x247a0aec51d11da 0x2acc34f81a50e8e 0x18ec34e825b1352)))) (q (q (q (w 0x347428484850c1a 0x57438587091c52 0x233c4578185050e 0x25444bf80c91d7a) (w 0xc7c28e88ed110a 0x11f44d6822f126e 0x39e14480e682bb 0x379c23785e70706)) (q (w 0x26bc3c685c706ae 0x25fc45789f7042a 0x182c30688cf12a2 0x322448389a91a26) (w 0x2acc48f88ed02ba 0x18ec28e8e290a12 0x28dc384870b1a3a 0x26b41178937063e))) (q (q (w 0x12164a9848e831f 0x27842ff8891133d 0x1afc41789f310ea 0x64367833d102a) (w 0xa141438289123e 0x1a9c34c82770d1e 0xc7c0ae8c89120e 0x26b40c785ed149a)) (q (w 0x1474476822f126e 0x20564db863f915e 0x34743868da10d7d 0x15bc03c80971352) (w 0x18fc154819b102a 0x57464489070d4e 0x24dc4d685ed063e 0x18fe28e88ed045e)))))) (q (q (q (q (q (w 0x66c41c87951cd5 0x247c14282a90d7e 0x17b431f81c1142e 0x241c353818f149a) (w 0x1474476815d1912 0x26b41178937063e 0x26a412d874682bb 0xa7c467818514c6)) (q (w 0x25444bf80c91d7a 0x247c23e831f110a 0x22bc4d786a10db6 0x1474476822f126e) (w 0x26b40ae86d50336 0x1b5c36c8b431a36 0x26a20c7c9ad02ba 0x1c3c31e8215842a))) (q (q (w 0x1b544d7895112fe 0x241c45786db123e 0x63c50388cf193e 0x2d0c68e851d11da) (w 0x24dc18f86d70db2 0x57434a89ad045e 0x25444bf8214853f 0x327c4838a07119e)) (q (w 0x1b6c48f86d5135e 0x1474476818f115e 0x26b41178937063e 0x32da10ac15d0d2a) (w 0xa7c37a82151646 0x1b5c0c782a91d7a 0xc7c0ae86950db2 0x5764d6822f126e)))) (q (q (q (w 0x1f7c3b084c10095 0x164404583b308be 0x20c43ca8a6903e2 0x6945e784bf1072) (w 0x17b443c88210cea 0x18b42c883b104b6 0x20c453485ed034a 0x5744d5418f979e)) (q (w 0x8560d28c2c82bb 0x8be44580c31059 0x6614382890031 0xbec1878b63119d) (w 0xcf4619429f82ba 0x18fe03c869c8a3b 0x1aea37ac57f0755 0xc4415247478b7e))) (q (q (w 0x1bb4364891f050a 0x20c415e481582ba 0x20ee49d848c905b 0x1cd2445c5f91655) (w 0xd3414d805f1166 0x273c37948918622 0x26b631a85e1133f 0x22bc4dbca790e85)) (q (w 0x1ad454649b98afe 0x247c56e89371122 0x26bc36086c913c6 0x36346cf83391072) (w 0x173c2fc85b311da 0x43c31888af1372 0x2742448c15d061e 0xb7452b891f0d92))))) (q (q (q (q (w 0x1a8c2f0815d0c62 0x24dc4e386be9373 0x22bc2df86a31372 0x26e60ae830f0bc2) (w 0x80446181db0331 0xba42e2858307a2 0x23b403781a504b6 0x2a344ca846f1372)) (q (w 0xc3c1438013177e 0x1be44889a902ba 0x21e441888450cb9 0xba62f086311616) (w 0x160c0e786590af5 0x196634f86a30d4a 0x238401084f91c2d 0x162c2c686f31d46))) (q (q (w 0x20c433e8a691082 0x19762f086bf13a2 0x1bc17488ed0cb2 0x254418788911352) (w 0xf640ae863112fe 0x3cc05d890680df 0x276c49b803d011e 0x84211899506c2)) (q (w 0x163437983171d82 0x1b14363891f0b16 0x26bc360867d0d92 0x25444428d9f13a2) (w 0x18c445786e912fe 0x29a441781e7030a 0x178435f88311082 0xb7452b402182ba)))) (q (q (q (w 0xc14562891f126e 0x26da047c15d0dd2 0x23c01089a90afe 0x23e03788cf115e) (w 0xbec05dca070e85 0x233c14388af0042 0x16fc32c402180de 0x26a232cc3d90d46)) (q (w 0x196404780210bf2 0xc2c26082068043 0x20e44f1825b0bda 0xc7405d408f9742) (w 0x25fc0ae808f126e 0x22bc14388cf12a2 0x241c02e87428177 0x2ec35086a7135e))) (q (q (w 0x1bc467802111da 0x223c4ca4021915e 0x24dc4a289af031e 0xc145628e53123e) (w 0x26a447682e905f6 0x66c73e8e990316 0x57431886e90042 0x247a010c2870026)) (q (w 0x281c76082fb13a6 0x844fb406f82ba 0x2ee32385b08043 0x241c196805d135d) (w 0x2c844f1825f06ee 0xc7448f884b126e 0x281c760806f05f6 0x5743188bbd132a)))))))) (q (q (q (q (q (q (w 0xc745c688ec80df 0x2c844e889370bda 0x241c36483050d4e 0x1bc1428283123e) (w 0x57431888cf19ae 0x222c4d4406f8042 0x17ac2f088ed12da 0x1b2435389d10bda)) (q (w 0x64141891f120e 0x5743188699050a 0x13042fa89948033 0x17ac2f0896d1352) (w 0x22bc364833913a2 0x26aa0c7c15d0c62 0x17844b689a90bea 0xaa2103c5d70bd6))) (q (q (w 0xc4427c89951d7a 0x7a442089370ece 0x247c10386bf1062 0x254444286a7031e) (w 0xc3c00c802112fe 0x2c5a0c7c15d00de 0x58c68589f709ce 0xb5c49b820784be)) (q (w 0x18c44578ebd054e 0x1bc18780190042 0x1d0c0c7890702ba 0x4bc0754019915e) (w 0x40460485f311f6 0x265475e80a513de 0x131c4b68021177a 0x6fc0dd819d1662)))) (q (q (q (w 0x7c402381eb0382 0x1a9c35f88390f2a 0x640cd85ed120e 0x1be47688af04b6) (w 0x106c1da866708bd 0x1bc561891e831f 0x164c4d48e7d014a 0x88c0238c1b031e)) (q (w 0x1dfc59881eb03e2 0x20dc4f9879514d2 0x1afc41788391062 0x254473389070d4e) (w 0x17b45de899512fe 0x640cd825b098e 0x1be0ae88af11da 0x3af41748a851351))) (q (q (w 0x25b40108bbd132a 0x5744578019098e 0x233c0378936833b 0x23b40ce830f158a) (w 0x24da037c15d0dd2 0x1ba4562829f05ba 0xa245de899502ba 0x67600c806f1d32)) (q (w 0x6fe16e831d16c5 0x24dc0768d9f135d 0x57431886e9037e 0x6c45de89950042) (w 0x26a42f08e990512 0x67400c806f0366 0x18c410388ae81db 0x2ef44ca8ebd02ba))))) (q (q (q (q (w 0x3b4467819d0042 0x164c1d6848e81db 0xb7440a88450ffe 0x26a40ce80ed126e) (w 0x1bc74c81b308e6 0x66c5de89951d7a 0x57431880210032 0x171c0ed8ca48033)) (q (w 0x1be36189d08043 0x3b614182d7054d 0x1d340f780470ea9 0x2d341a781e082bb) (w 0x16f4692419d97be 0xa0c16c82a6840f 0xd7435b833e853f 0xf446b045938516))) (q (q (w 0x50c53f46598b8a 0xc043b64667828a 0xcb43318bce8d8b 0x27e42ea46638602) (w 0xcf443a4743905e 0x1e7e06b879e902b 0x201243ac3331d95 0x1b0c68248058ae2)) (q (w 0x221622284470882 0x223e2e283d10af5 0x1a4c36b86d90049 0x5400687b0804b) (w 0x18f432b4891802e 0x1b5438a898e915f 0x233e22284470d82 0x6201dc2650075)))) (q (q (q (w 0x5f400c473d8e7a 0x1cee39d801882fb 0x6239bc7370031 0x146400c45118a22) (w 0x5ee0bd80188a33 0x62289c5130031 0x145400c446188c2 0x145e28b80188a2b)) (q (w 0x62287c50f0031 0x14ec00c45578aae 0x14e629c80188a77 0x6229fc53f0031) (w 0x14f400c455d8aba 0x15662ac80188a7b 0x62232c4650031 0x157c00c455b8ab6))) (q (q (w 0x140e28180188abf 0x622b0c5610031 0x141c00c45058a0a 0x14de29b80188a0f) (w 0x620bbc1770031 0x5fc00c417582ea 0x15b62b6801882ff 0x622b1c5630031)) (q (w 0x15a400c45678ace 0x15962b280188ad3 0x151200cc56b0031 0x152c2a345458a96) (w 0x15ae2a587448a8f 0x1492291c54b0a45 0x152c29345258a96 0x152e2a5873e8a4f)))))) (q (q (q (q (w 0x1a39fc5111405 0x1ab40c9400785b6 0x1d163568ad88327 0x22520a3c1470ccd) (w 0x1ab424146678b86 0x225618589fa8907 0x4ea110c6ad0441 0x1b3c14c413b8d9e)) (q (w 0x23b63648a0a8533 0x251a47dc33d1765 0x18a432e49078d5a 0x1efe18687be8cbb) (w 0x245c4728165198d 0x334c36785ed0bc2 0x20dc514877f0e2a 0x19c2228447105e))) (q (q (w 0xffc1fc806b00d2 0x254a48fc6a10802 0x1314453418d831a 0x1c2a4a3c73d126f) (w 0x25b601289518a22 0x229a4bfc53b0e55 0x25b44cac9770982 0x251e4a3831f126e)) (q (w 0x1c2c71485051121 0x1ddc25c897a9353 0x229c262851110da 0x26ae4ca898f0daa) (w 0x26be4a38001125d 0x355c24685470a21 0x19643b58034936f 0x229c4db80cb0186)))) (q (q (w 0x11bc2528a0d02a6 0x26bc4bb871107a2 0x12964a3892f1356 0x26ae4bd84b9114d) (w 0x126445344a5894a 0x216442b87a70f02 0x263c47f88750666 0x17142e385bd12f6)) (w 0x251c49784450886 0x933 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523522113),(2,7010605022307299934310),(3,9445602263833748250784),(6,128657491853445),(7,1148557009979408577),(8,107598382910852910686158853),(10,128657491853459),(11,128657491853475),(12,1153043564357484640),(14,10920940892388331929605),(16,1148524020133814374),(17,8560320691627378655400),(18,1139548708729856096),(19,609135717711106417505751679078),(23,76473229091767619497001093),(26,729663412841750553),(29,13577299089739947188265),(30,140200686084250),(31,128106527785063),(32,13423403111),(37,9740205143287027277828),(39,1139539363417579677),(41,1031441426146541737),(42,70125077064033227263737988),(46,140202028228765),(47,1148524020469555370),(54,14942214005766452543494),(55,4686036009554082070588),(58,1139536612759625897),(59,14362927207),(60,15369789542),(62,1139539363417989148),(63,175926223003703),(64,11678236816),(66,89070240825409),(68,237708063293524588113074257929),(69,1657384043479703561),(71,309520676011013049096410988569),(72,237708969987889299084955287558),(75,15772442726),(76,8560118005452542083217),(77,139104060407995),(83,9408979025752523022519),(84,9445881521099197046974),(91,114861087508177387602280484),(93,9076816006643677257830),(94,5132068671380524449743206421586104),(96,69825834000408),(99,1139548709803753685),(104,572025879401398301),(105,11437512780695071825939),(108,421964591918609231565097876458729044574212),(110,7932942225441276723347),(111,139100771778724),(112,38387896242224961335820329),(114,968374536876777616),(115,100067571908759),(116,117658348609682),(117,117659959279767),(118,106115154346132),(120,3501389872573015421419716306220483021105053700),(125,114861087508177387602346049),(126,572025879535607873),(130,120409141239955),(134,125908242702482),(136,1153061707574919358),(137,140204310388907),(141,1657394488840855599),(143,76776124557397586443665555),(144,11437445232199628939305),(146,6715371516291514327080),(152,13134969048988400787492),(153,574473397570472579474946146468),(155,9224480051020600803506),(156,1603340847951945763),(157,945881095376874730880709836831),(158,117661972979867),(160,130869688240410236721250326),(163,6936818046012461686943),(164,122607426191521),(165,14362566807),(166,94905289075240060961832986),(172,959372284820365376),(174,27038940035551093305120939767898747064441079218182),(178,1031430430157922473),(179,572012682375839804),(181,118477608307068424572575750),(186,88521357631584),(187,106113677910112),(189,88521223315552),(190,106113677893728),(191,106113677795424),(193,633902377806084753234494709938),(195,62480003658384018352044946061995204614),(198,108313909174418),(199,29017319088586640263872516),(201,1720444882952609847),(206,4990005135052663660285314892718183),(207,13134568226422339739683),(211,13134644785965663854597),(222,1582191373794258791636246970105860),(223,959372835448758429),(225,13208337187768711438383),(226,10846928735012546469922),(227,10847144907794660253730),(228,10847144912193109418018),(229,1053962173867958469),(231,92919941062758),(233,96218610196582),(234,100616656707686),(236,96218475946086),(237,100616522457190),(238,100617059360870),(239,819750800968704162),(240,783718705347706983),(241,819750800968704103),(242,819750800901554279),(244,933444571431029033247564865542),(249,100066363891861),(250,9408839397670125191322),(254,8560230603689764896913),(255,70126146975196649444515973),(259,7121285486749557244006),(263,105016045428898),(266,1603336998385950761),(267,1657385142991691813),(268,77380661420849020725108880),(272,1860056468783751209),(273,1657393389329055785),(274,106115691405456),(275,10920972448372451778596),(279,1031441426146713702),(281,97318255992987),(283,1711436585126076507),(285,100067035119783),(287,1026926279431553061),(288,9445881521099733590183),(291,229256563752989),(293,117108324352147),(294,1441220604597821487),(296,11806488200064943906857),(298,1441187618913443887),(300,90673421238055629412868113),(302,1441187619047448593),(305,76473782318449445920235689),(307,10920940888539839733768),(308,3006801),(311,12886352040),(313,70124781916130796891324580),(314,9224241334949502181546),(317,14499438109751106387972),(319,11585127269531161944099),(320,119988322832710093093519364),(329,77380661402803833608298652),(330,8377244297794020322519467390984293),(331,517282369375152200151507248507221616861190),(332,945881095376874730880709836847),(333,75566091829558493723254940),(335,100616656683156),(343,1711436583582408764),(344,9076856554436439793842),(348,572013784303271972),(350,25233899621),(353,69219194495690680512733286),(355,1031445275242733716),(357,1441205211434975261),(360,77380661357792576413147238),(361,1053962173263609884),(369,1026932878649893029),(372,68726255222825),(375,855787295844155546),(378,990908478737612841),(393,9445602263284059545757),(397,1144003376331268222),(404,11806208974139200757801),(410,10884146518071693852718),(411,881516070503235680685217390612),(412,563017030879207484),(415,633902378211769004919182737511),(417,531460494117494825),(428,14361993240),(431,162734499242022),(432,77078319114301793599029273),(435,7859258841285528985747),(436,8154280603887161753628),(438,1053967672365326439),(440,11275149336),(441,139099093745796),(442,26296534919090384597655577),(449,9224389968582357172326),(451,75564800543957035869487248),(456,128108339716198),(464,13208400242012188368963),(465,1603340847951945795),(466,108312768168068),(467,109412279795844),(468,116009349562500),(469,124805442584708),(471,128654740119714),(474,11953868503918762827780),(480,208915598680093),(483,70428378556213192811683972),(484,13909331477518141374532),(486,15680304479186604277819),(487,179226167279687),(488,118210990497894),(489,14362935495),(490,131406874599526),(491,131407277744230),(497,436890949927436297),(507,122608030015634),(513,14942340130748496445506),(514,4612235516962534817847),(515,112710814679172),(518,92369782382724),(519,195721056526377),(520,120407396073604),(521,129203489095812),(523,1053963273715228876),(526,6913040420),(530,881503981245039526145455161380),(532,124807925784678),(540,56825417187140972093505668),(542,207266331197469),(543,13134568224772870971428),(548,75566534551416262752616611),(549,7221164292125854253963563701674082),(550,5152358511344900917096870495879270),(551,128108339978342),(553,519972560543174244632928595670747008188422),(557,1107991623957405862),(559,12396644407632368042000),(560,114912724066400),(562,114912455172192),(563,114912656949392),(565,124826092412243085223149587),(566,519972560238955430832119850388857202802694),(572,9224371956933029175443),(573,981902380739747986),(577,15237582596125317390363),(578,7859258822042598932626),(588,1139546508900483151),(592,122060220711062),(594,9335160514362204799055),(595,1062975417483559014),(596,120960574963845),(597,911225422741639634535168999440),(606,13909849404121283477566),(616,15301681255),(619,1108007019066613958),(620,58337570702943825849295003),(625,76473634906625891932274834),(631,1711436583984922653),(633,14020088505352818630716),(635,16040419495),(637,9076870068534930620518),(638,2150173130585465956269840052797468),(641,121510733455456),(642,139103053766752),(643,121510732996704),(646,9335038892430503157900),(647,121510330736736),(648,139103053717600),(649,121510330343520),(650,139103053652064),(651,121509793472608),(652,139103053258848),(654,14093884496543895478327),(657,9298154428528259072097),(658,8154442781860312612961),(659,9298154428527721807969),(660,9298154428528259072029),(662,38387305919409498479984711),(663,7933005281335363051622),(665,140754468700347),(666,12913153249393756520478),(667,122610245099616),(668,140202699612256),(669,140202699579488),(670,122609976205408),(671,140202699120736),(674,1004422578033639521),(675,1144036915529629793),(676,1144036915530088606),(677,141304291885153),(680,20771581015989459902792361546885636124),(681,12986944727088527310875),(682,25234210844),(683,141302211256416),(684,122610378874976),(685,122609573568608),(686,141302210764896),(687,141302076940384),(688,141302076547168),(689,1153043565163184224),(690,999920077515260000),(691,1153043565162791008),(692,9445732885816805687392),(693,141304157175905),(694,1153042464845856864),(701,9076843043636752203878),(704,9076870068534930358374),(705,15235047526),(707,14020552418997270446140),(713,9445881487010913771623),(721,131407344443495),(724,15237582619218283315238),(727,1071984267951915110),(728,9076870065234516426854),(729,128108474212454),(730,131407277514854),(731,131407277252710),(732,1031442526463664276),(733,131406874861670),(734,16577388646),(735,128106594902118),(736,131404995551334),(737,128108473950310),(738,16577650790),(739,17114783846),(740,131407411535974),(741,8781618563517892575334),(742,140203773485158),(746,13208364209366676987945),(749,140203772993638),(751,89464311009550906924777497),(753,13134644785966536532036),(755,968389382095683686),(761,1031442525658071142),(762,1031441426146426982),(763,75866884406888206613766247),(765,9408965492959381577830),(766,9408884436961980653670),(770,1715940184283226148),(771,4612235513111291174948),(772,1891570674280710203),(777,1148547113166618726),(780,125359560679527),(781,959370087072301189),(784,1148547663123529830),(787,15053106174029839581250),(789,1071984266945257574),(795,9224425999028509573298),(799,9224480048271284650086),(802,619039238505004813318645686374),(804,13208400240362920927302),(807,886458763938104537795170590761),(809,13503584176538450182190),(810,1062975419631042662),(811,1062975419899781222),(812,7933045818129988624486),(813,968384433085374566),(814,309520676859617323532547489821),(815,139654017663150),(817,572025876515348521),(819,8449599694788474773606),(820,69218936178212807294337126),(824,3080295),(832,8781695136259517259878),(833,1062977070777794662),(834,12013568058),(835,15532708014095745040434),(853,14093884496544365551703),(856,8781695138458540515430),(857,9445881521096176820326),(860,74357387276285060783947878),(861,63475342877371665387029117773519175782),(866,11806479192865622122544),(869,63140865323836744350787136037151031302),(870,15237582619218283118654),(872,75566313294082264026914918),(888,8191322758109136601190),(890,125909316288644),(891,999917328266346598),(905,572013781887410217),(909,1720444884026638398),(910,581897711858115769205664219282),(920,1153061708313116862),(921,117661971939353),(923,141304359002208),(925,141304358510688),(926,141304224292960),(927,1139532208202743836),(929,13909340484167639949353),(930,1720444884026351671),(931,63475221155677851123268181240914559078),(932,14352044320389790793794),(933,14499438098204019703812),(934,65968943141580608564037695745023950854),(935,74357719574409954863661158),(936,14794766178158820032578),(937,824256599686299750),(938,14610172612439680614406),(939,15089787958356128956422),(940,15906668763),(941,131403519107230),(942,124825944698659113875685407),(944,3252489),(945,237708971094869580593655521284),(946,14351918195407746891782),(947,208915598639133),(948,7859159753297231101976),(949,1044943977483362406),(950,11806208974139200823344),(951,1711489362825265260),(952,125906363687060),(953,8744815141316982169778),(954,120960977641620),(955,9224389971331270746214),(956,609136625364764877852272533606),(957,3416349),(958,3547421),(959,3481969),(961,1148547110884655206),(964,3252519),(966,1153061708111528038),(967,1153060608667033787),(969,3449129),(970,3547433),(971,3416365),(973,37783433354932895166529548),(974,3547437),(975,124825944698655265249345561),(976,17046626407),(977,3449143),(978,206716105695273),(980,3383611),(981,9076870066881837711462),(983,14362271847),(984,89070240825423),(990,21542912104),(991,63144820480365259176496424994962907142),(992,959369535973195800),(993,3219781),(994,3252549),(995,3318085),(996,212947450041573385342862540804),(997,3252551),(999,140200686117008),(1000,14499618272979467206722),(1001,14610298737421724516418),(1002,14228717593),(1003,3318111),(1004,1010273924621969205002758537276),(1005,1044947826981871749),(1009,3416405),(1010,900808995714924616),(1012,1441187619047694377),(1015,963871487609299046),(1016,756693807639068712),(1017,1144003375592931454),(1018,76773873933023404409249894),(1019,3514721),(1020,1026909785281298532),(1022,3088741),(1023,3449189),(1024,4320673225129173158221870147584060),(1026,292187098716354298092634898502),(1028,9335160516012076843110),(1029,729668911339962396),(1030,5071211524843159262822410688315495),(1031,963859390498111574),(1032,864780198695960640),(1034,8377244302933504330179503731466295),(1035,9335160502266637869158),(1037,13208400238713586335751),(1041,819744202422255670),(1042,89070240825368),(1044,15237560108916392214578),(1045,1134996176338190460),(1046,27918254181),(1049,572017633064190000),(1050,954852191243370580),(1053,990909028359282836),(1054,9224218816401005355167),(1056,3416445),(1057,1031433178601300070),(1060,7010591510958326489190),(1062,69825901404201),(1063,1130529414847176891),(1066,819748051988135990),(1070,855784546461098086),(1072,12885696576),(1074,1067478471247413351),(1075,1396215947962236935),(1076,9076870068531105128550),(1078,124809335447654),(1080,1139539363417989144),(1081,1053962173800874068),(1082,1720444881946026039),(1083,131407545745511),(1084,28253659177),(1085,140200551866512),(1087,9335183030712349040664),(1088,529870376669163829950157144080),(1089,9408947492306915049574),(1090,4686036009554082070607),(1091,990909029164671124),(1093,8449626709787021705349),(1094,3800322047248767049769),(1095,8560307181928007909478),(1096,128657491853391),(1098,563003285909807129),(1105,25569304617),(1108,140200551833744),(1111,1139536613565079654),(1113,16040419431),(1121,9076766473646994014354),(1123,106115691372688),(1124,999917328870736022),(1127,1720514162721734735),(1129,1031441425005576340),(1136,980563363679057017564230549533),(1139,108314177724548),(1142,37782916638933249178353690),(1144,64986884076261718724296848),(1149,52178487109482210287288256334559297576),(1152,990909030104055940),(1155,1022603459961061694091452440631),(1157,116009819480210),(1161,75564985015906321535549584),(1164,628949711360244752949959606404),(1167,13909714329667701145679),(1169,106114751733918),(1173,1112493574183149722),(1176,9224480039473044013205),(1179,794703),(1181,959382731456061588),(1184,1031441426146623636),(1185,120960574963874),(1186,9408708775686597656746),(1187,139101711376463),(1189,1067470223769706644),(1191,8117526774615312072845),(1192,9445872513898264363104),(1193,108312969625746),(1195,1148520721598988442),(1196,1022603459961061694095210537015),(1197,9224480051571094864050),(1199,7010587004609114587238),(1201,13422567448),(1203,633883637795520632512555835543),(1206,9445872493556493942880),(1208,519992335122039003631696772935862404956262),(1212,76473265985269511482540165),(1214,11437553330685313736729),(1215,77380661420849021799030880),(1216,25703661671),(1218,9445881522748263276764),(1219,1153061708312830135),(1220,4612222000113721409565),(1222,75868766168444007664091299),(1224,1878069772077072444),(1226,1736783),(1228,1126015367845797990),(1231,4612217502564025598012),(1233,9335110973117842399401),(1236,77380587633866126534639695),(1237,1753167),(1238,563014831386099772),(1240,21542772791),(1246,571992890965041181),(1247,21542772777),(1248,1031445275242807497),(1249,454899300452196393),(1250,1753185),(1251,1697892797673349145),(1253,869295345141883030),(1254,74357350589988337096376502),(1255,25569443944),(1256,4612235522460361752636),(1258,1135036313546424476),(1259,1153060609606910145),(1260,1878069771003273257),(1261,2150158270771006118228631549427716),(1263,8449568155846046818328),(1264,11437373172956055093273),(1265,3547457),(1266,3481957),(1268,257511175429753319072771342344),(1269,3088705),(1271,125355601207443),(1272,1638497),(1273,3383607),(1276,3383655),(1278,3121473),(1279,1715907196317302816),(1280,4353886500696107647008),(1282,886458763938104537794700689430),(1283,959370086669648029),(1284,864795044853841948),(1286,1108007568553976006),(1287,1753288),(1288,117110606332051),(1289,886400735498763035597200613417),(1290,17047289982),(1291,572013781484757033),(1292,1108007568553975958),(1294,11806208974137992650777),(1296,12215083159),(1298,3449209),(1299,9335160511064274591922),(1300,3383679),(1301,4686022498754931318832),(1302,3121521),(1303,1108003720128938134),(1304,1715907196182986784),(1306,1148557009039663292),(1309,1032479775680835256241600561188),(1311,2150158270771006118235229424582662),(1313,1711436585864306748),(1314,122606016749714),(1317,9445881521099197104343),(1318,1157564200911634496),(1321,25233899623),(1322,109964048203801),(1323,106115422945444),(1324,9335115471767989420180),(1325,1139516820946305172),(1327,7010591510958326464667),(1328,1148539965200285846),(1329,125906699354275),(1330,13423263798),(1331,103366442426531),(1332,3416421),(1337,9445881521099196866743),(1338,1148557009173881015),(1339,13422632984),(1340,8560320698775009566884),(1341,9076761955752708743331),(1342,1053962173263970376),(1344,1711436584052031547),(1345,4353900011494855540768),(1347,1711436586065633340),(1348,1711437685778587708),(1353,25502392379),(1354,1153060609606656197),(1356,905332937783697448),(1359,9076667381809868628118),(1360,1715941283929243707),(1361,38388006945223344514359351),(1362,7121289990347640266801),(1364,1148520721666203798),(1365,103366442328211),(1367,1711436584656273473),(1368,9224480048271284650147),(1369,5071189253408354293524805956468892),(1371,120960709206164),(1372,1139528917520195732),(1373,9371810715761507786807),(1379,117660629598233),(1380,25234841718),(1381,129757943210147),(1382,138542827675672),(1384,175926222757913),(1385,9445881522747860492493),(1386,13577375654783514107984),(1387,8707908163813708046537),(1389,1396185707433091094),(1393,170160791682970799638740713947170217541638),(1395,1135000025904070780),(1396,1711437685778645052),(1397,12214607926),(1398,1603340847884836900),(1399,10469777436),(1400,25233973352),(1402,1153060609606779073),(1404,1130524467044917449),(1405,8707921674611717644457),(1406,8560320698775009304709),(1407,11806488200064943972400),(1408,10469695516),(1409,10469679132),(1410,140204713017537),(1411,1139531116543770772),(1412,1031445275242807501),(1413,15385147564608570490921),(1414,76472896987335993173926066),(1415,121506639339669),(1416,9224241334949502181530),(1419,990909029500076180),(1421,869295895367360566),(1422,1715907196317302832),(1423,117658213384217),(1424,68723839295543),(1425,1053968221517553861),(1426,11437445230550093021225),(1428,4828252908898837158861699840469568119355179032),(1429,8560320698774203957381),(1431,11437512782895236112425),(1433,9076653869361651851427),(1434,17046683733),(1436,8707894651363880411300),(1438,14362869824),(1439,195719982784553),(1440,13134568224771998818340),(1442,94906986175694842307764274),(1443,11806208975238779346969),(1444,17047142519),(1445,11806208975238712238105),(1446,968375087236694163),(1448,1441187618846335024),(1449,1031430430157848745),(1450,1130529413504925865),(1451,139105066270805),(1452,1153060606855192764),(1454,61146678563863869729240144123164606480),(1455,25233784887),(1459,13208400242012121243718),(1460,17046683745),(1461,16980598910),(1462,37782916828102027123327024),(1463,37783433354957086570020912),(1464,1657439569086054448),(1465,9261121310098747441318),(1466,869295894159401108),(1469,1053962173263855674),(1470,1711436585125814331),(1472,1711436584656052283),(1473,16949360856853033301863918540675104772),(1474,135804451725508),(1475,1139548159443697773),(1476,32644797613767974040444964),(1478,869298093518258324),(1479,1053962173935091798),(1480,1711436584387567645),(1483,14093884498194169839678),(1484,70125113957525223174881425),(1485,16040419490),(1486,69218936097140862746165272),(1487,11437373174605591011353),(1488,25233899561),(1490,572025879132938300),(1491,633902377326325287181832536233),(1494,117660226895897),(1496,1044956623343788230),(1500,14362787959),(1501,8154447273364238590130),(1504,1711498158918287452),(1505,1711437685778513980),(1507,1144019321196298385),(1508,1333091880732508168),(1509,572025879401398364),(1510,109964048375872),(1511,25233973289),(1512,633902378211913121206568935593),(1513,69827377799228),(1514,7932955736791659724959),(1515,1753173),(1516,3137913),(1518,8080529691580627828893),(1519,9076766462650938220691),(1520,8449410519962276364451),(1522,1112518865702125732),(1523,1148548761762881719),(1524,100616656552069),(1528,77681601432501593035972649),(1529,1612358492500041766),(1530,262472608100405034160608231430),(1533,117658617004164),(1535,11806479192864413949977),(1536,9224480046622352752787),(1541,138003474981012),(1543,1396185707433091110),(1544,97318457376927),(1545,117108861214744),(1546,102265050898493),(1547,1657380194719703105),(1548,1657384043480219689),(1553,139105066909720),(1554,1108010317802823878),(1555,70125077064033227263738005),(1556,118203875909655),(1557,531481934996930592),(1559,1053962173263904832),(1560,1108003168359620771),(1561,1720444884832018494),(1562,4103509997918718048664726944687801635594027014),(1563,4685936901222000189488),(1565,139102516609181),(1566,1720444883556614203),(1567,386269332112014665571836854288),(1570,74356833941526190629372053),(1572,13134568226422340206633),(1573,1441187618913329184),(1574,563017027657588777),(1576,1153060609606779037),(1577,11806488200064876650521),(1578,1139539913710731452),(1579,314473646569911892749278756912),(1580,881488874911660608101957804068),(1582,1657385143260479529),(1583,175926223028256),(1584,1720444884832018526),(1585,1720497661725851751),(1586,7121289990348714803263),(1587,1720444883556638779),(1588,1053962173263708200),(1589,14093884494344268292155),(1591,7971868418978875625020946746196004),(1592,1720444884563222575),(1593,6004321182859828938082193601011720),(1594,14093884494344469569567),(1595,1720513604644421711),(1596,14093884496544901898271),(1597,139652339056665),(1598,1657385142992019504),(1599,1603340298196131881),(1600,8375812721243221205155),(1601,10847144907794861588519),(1602,89070979162196),(1603,864794493823778964),(1604,106115490046100),(1605,139100905013276),(1606,141295767789633),(1607,1441221704109482025),(1608,9334881256547739148312),(1610,572013781887442985),(1611,4686004476657223032873),(1613,1135035763589218428),(1614,8449478082752980951101),(1615,106115490046116),(1616,118479416146543790589607942),(1619,25233784931),(1620,633902377252637376878817738777),(1621,9372085528807870210174),(1622,140200686051494),(1623,11437512782895235981337),(1624,119686534126683053747281926),(1625,138552693194777),(1626,16913170556),(1627,1062975419295498403),(1628,24764137576),(1629,9445881489759759949984),(1630,69827377815617),(1631,11274985512),(1632,14228455464),(1633,1130529415317070011),(1634,8117522257819062239356),(1635,564532698138107373520033136656),(1636,38388006945228844958187568),(1644,25301065787),(1645,117659958427673),(1646,11806208974137992618001),(1650,208915598770235),(1651,15302459497),(1652,13134568228071808999492),(1653,999917328065290387),(1655,7379427294546869420060),(1656,1896084169378045988),(1657,4612235514761900949545),(1658,1603350193733673001),(1659,37783433363966486458794044),(1660,4612235514213554421796),(1661,1607853794636111932),(1662,37783433336941040001056809),(1663,37783433363966486458630192),(1664,38388006954238243303292976),(1665,38387453542906633067823166),(1667,1130538761300140230),(1668,869298644414054428),(1670,1657394488773746753),(1673,56631627276329),(1675,1058448727910678691),(1676,945879886451055143739527192614),(1677,138003005153428),(1679,68916889253817327128510664),(1682,9076667381809868628134),(1683,9335007370533189943442),(1684,37782990615083270971883568),(1685,15704875175),(1686,9224227824150619857043),(1688,3568263527607189239452275158109090302256349190),(1689,14056968488198980911154),(1690,5071142201107727433211534411808914),(1693,1031430430157774996),(1694,120960574709908),(1697,9335119980317432561722),(1699,1139536612759584937),(1702,77378373745326615426236561),(1703,139101174309027),(1704,1153060607526346940),(1705,304568917034634306393404391472),(1706,14093884494345342271579),(1707,139102919499924),(1708,117659018788889),(1709,886458768070675113715790438441),(1710,120960709206212),(1711,9408947492308190380210),(1712,9076766473646994014357),(1713,125357748953229),(1714,1441220604597878832),(1715,13134969048988400803941),(1716,7221052862712165347956814435360866),(1717,1612358492500041798),(1718,1031445275377049801),(1719,37783433323418694569132080),(1720,846777896022548564),(1722,208915598762044),(1723,990909030103941189),(1724,13134635782615975370820),(1726,135803981824148),(1727,38387896264764402700894256),(1730,1139539913710534820),(1731,562187348275498763073344709732034985476134),(1733,11806353092076122800153),(1734,25233776681),(1737,14362673192),(1741,94905178124557991190700058),(1742,933444572906957731772242559012),(1743,572025879401398332),(1745,1148542164492017842),(1746,9371783744745506840637),(1748,619044377030187124733630783666),(1749,128106528039079),(1751,70125113998062017867710609),(1752,138552827412505),(1753,11437553315291882373142),(1755,65139919988403118505392991128179048454),(1756,1603350193733672996),(1757,77378373745328265700499632),(1762,106115154288788),(1763,116561118134321),(1764,1711437685778587713),(1765,139100973129882),(1766,38388006954236044078710832),(1767,1144007225158811774),(1768,76774648705282249220989054),(1769,208915733127233),(1772,101167016345637),(1773,9408668240540568248489),(1775,64383048427811054055399572),(1776,42374213577183544972411760654457168039),(1781,9076626847213796245663),(1782,5152341175044940268721173840601251),(1786,1053967671761666148),(1787,1657385143259897873),(1788,13577938670708035747905),(1789,9445872513899741094076),(1791,1878069772278399068),(1792,128657491853336),(1794,881479806750528351035410128994),(1795,117110539223197),(1796,1031441426750709908),(1797,114910240514180),(1799,10920936398134553395236),(1801,1031427680707567764),(1802,37783433323407697774977036),(1803,14647093138680357363716),(1804,14094172729670303137886),(1808,9335106465120168362038),(1809,103366643875988),(1810,66498447197149730050310276),(1811,1711436585864364092),(1812,1153060609606656188),(1816,1148548761561784510),(1817,1396170314471628838),(1818,906210194015870844047968247847),(1820,572016533284118576),(1821,4686036000205347209264),(1822,1333091880732508196),(1823,140204578537635),(1824,7859042644311810392092),(1826,25233760311),(1830,139102651064477),(1831,8560226109437932511365),(1833,59380540940324),(1834,76170185795474934163742844),(1835,999917329072046263),(1836,69827377823804),(1837,31435797845050211751428104),(1839,1950094376940568624),(1843,117110941868189),(1847,517282369375152203173858713549940847779846),(1848,1711437685778513949),(1849,123616244075262640916799494),(1850,11806353092076122742809),(1851,1441256888481579056),(1855,139100771778708),(1857,954856040809250900),(1858,238048629997628),(1859,37783433336941040001097769),(1860,1736801),(1866,69827377463337),(1869,1441187619047702569),(1870,1441187617638187037),(1871,1441220604597878825),(1872,117661972045908),(1873,1711436583045398557),(1874,1135008819244875816),(1875,4685936901222000189481),(1876,117660629868608),(1877,9076816018191502762162),(1879,837769594772398143),(1880,1031424381300129846),(1881,125905155538984),(1882,1139545960823275707),(1884,122060220588179),(1887,1441187619047546909),(1888,117110539059357),(1891,130307833233605),(1894,76170185777452288376840253),(1896,115762506486913437879214140),(1897,206714964467753),(1898,9076856556085707235506),(1900,9335178527111715979421),(1901,963856087063429145),(1902,92919806705688),(1903,1126004373065261226),(1904,103366375317652),(1907,11437373172956323569689),(1908,8744815140217403359386),(1909,71032546210019588858683541),(1910,139100771778597),(1911,402938189067800919618494819228475361198084),(1912,1603340847884836905),(1913,6088155213235491242012),(1914,851272692442398748),(1915,13577375652584423727169),(1917,4686036001857164771376),(1918,4686036001307274739760),(1919,1711436583985127484),(1922,1657385142992019521),(1924,69827377504318),(1929,9335183030162460082276),(1930,68916593709524452335140924),(1931,116556755902488),(1932,1031427680707518597),(1933,1657393389731905584),(1935,13134568226422340206597),(1936,1891572323615285313),(1937,141304291393633),(1938,9372085500766833582206),(1940,37783433354935644885319712),(1942,7084410014100092207265),(1948,138554371817693),(1952,9298122851643283415063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2459422 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283445384c50a75 0x263c440899507a2 0x289435f8af10d4a 0x23944c1803b1042) (w 0x12942e785bf0b66 0x19c22384410932 0xffc1fc806b00d2 0xee4a3892f0802)) (q (w 0x28a430f88cf0e11 0xc7c350882f123e 0xec26389648933 0x14ec440403b914e) (w 0x1e062eb803a894b 0x1e9e2b885d30b15 0x21644f18c53114d 0x30fc48b832d0e36))) (q (q (w 0x111422383210632 0xfe4035806900ce 0x292a42bc40107fe 0x2c1429d89a90c16) (w 0xc7c4d5898f16d6 0x1c3a467c9370e7a 0x126435f491f8a2a 0x1cf446786a90f02)) (q (w 0x3b1a24cc9370076 0x1c2c38786d7018e 0x126442b892e8f03 0x11046a98a2a90af) (w 0x245a467c4470886 0x278c30f8b4b0136 0x21d419988591a06 0x239453382d911fe)))) (q (q (q (w 0x229c42b88cf04ca 0x14447268943187e 0x1104000897708de 0x1a40338445088e) (w 0x10041ff83f900d6 0x24bc35189371356 0x111601d85d70932 0x97c3398e5f104d)) (q (w 0x91443b870905f6 0x14ec397872b064a 0x263c36a86b50e6e 0x111c22085d7088a) (w 0x126449789371356 0x27c2b1403b8076 0xf444b2409f8ace 0x127a222c5d70bd6))) (q (q (w 0x131c453449987a2 0x2012339c3d112ca 0x111c22184410c52 0x167a221c03b1316) (w 0xa1c0d7895b0c1e 0x32c061857d0f62 0x143c281848f1122 0x110c6638d6d077a)) (q (w 0x111433980410d46 0x1ac0348067141a 0x11bc20083ff07f2 0x263c31888848887) (w 0x1a7c2e286b50bae 0x110e01d898b0886 0x11162d9807915ad 0xfb40d981b71c15))))) (q (q (q (q (w 0x8bc1de85f507e6 0x8bc2f58964845f 0x260a1f6c5d70b9e 0x19aa1f6c3ed0bc2) (w 0x18c433546739972 0xec4c584470882 0x25ec35283ed1972 0x16cc11744438886)) (q (w 0x20162378d1e845f 0x60404082091289 0x32414e8143020e 0x27c2728013050e) (w 0x140c2b38943091a 0x263a42bc6df08e2 0x19c35086a5094a 0xffc1fc806b00d2))) (q (q (w 0x2f6457844a58802 0x229e01d8c7710eb 0x137626a84dd0915 0x2204453853b131d) (w 0x1ac0348067096a 0x129420083ff07f2 0x187c0d7859e80cf 0x224444287b10afa)) (q (w 0x143c4c780cb0186 0x11bc6b6853b091e 0xef426e803b1316 0x129403389651356) (w 0x19ca033c44307da 0x260c22384410c52 0x129401d898b00ce 0xee49b83ed0886)))) (q (q (q (w 0x1e40d985c30b35 0xee01d899480cf 0x21740ea838103f1 0xa0c2e181b316a6) (w 0x1ae29f873080d3 0x7da1c0c9d9100d 0x37ac463892300a2 0xa0c0d581cd1666)) (q (w 0x5fc00c43ed85b2 0x74422d43f988ca 0x1cc21ffc8f1118e 0xe5c135814910ee) (w 0xc7c39c8b05072a 0xf3c324414985ba 0x1fb43f587cb0fa2 0x36bc45244018076))) (q (q (w 0x5c00680848883 0x111e6178443802a 0xdca063c6fb018d 0x129636c86d7002a) (w 0x146c20380c30921 0x1a4c36b8b23094a 0x146c24844a58db2 0x1b5c349802d001a)) (q (w 0x6bc25244dd8db2 0x2c8c348859f09ba 0x31e06386d70db2 0x5400b800d06e5) (w 0x137636c86d7094b 0xc7c324c0011799 0x1c6429585628ce7 0x323c26187b31452)))))) (q (q (q (q (q (w 0x246c4b48933065a 0xa8c37c831f0ce6 0x1a8436d86c10d2a 0x25a43ea887e8ce7) (w 0x167c21883b9018e 0x1ec626e86910c7a 0xa743878bf10c92 0xee421886db0ce6)) (q (w 0x18f4348859f0856 0x19ce5b580c709ba 0x19243f5c7d51155 0x19245b54807863e) (w 0x137431e859f0772 0x1a54151831f0d22 0x129c6e38c368c93 0x192448d88e91266))) (q (q (w 0x1a5415182fb063e 0x18f40638b6b0db6 0x22aa324c67309ba 0x147447c4877898e) (w 0x237448884a705b2 0x19cc36d86c10002 0x1ec435f882f1452 0x137431e859b0b9e)) (q (w 0x2dac35086490d22 0x2d541c78cc48a3b 0x192414e870f0a3a 0x10c406386db0dd2) (w 0x1374348863d0b3e 0x2dac06388068a3b 0x167c2188a590772 0x147426e86910c7a)))) (q (q (q (w 0x147603d8c1089bb 0x15b2324c31f193d 0x12fc439467382ae 0x1b5c36c863d018e) (w 0x7b40dd845a8f63 0x209c0218eb10f2a 0x19b41f98325067a 0x175c759825b1afe)) (q (w 0x113432687b10fca 0x340008811074e 0x165c4398015002e 0x1bf42ca8d430df6) (w 0x1b04344861f0c7a 0x1b5436c86d70db6 0x13740cd80c716d6 0x1cf425d87ea87e7))) (q (q (w 0x5421883b90e1e 0x1b5c348859912a6 0x6bc1f980c70db2 0x21da218c31f09ba) (w 0x17dc644444d818e 0x285c481859585ae 0x20d422689690b66 0x2dac36d891b11d2)) (q (w 0x6bc0db81b3018e 0x1136218831f09ba 0x16cc50b85951135 0x130444e8825114a) (w 0x1b6c0d781b70366 0x32fc18f84dd16d6 0x113421884dd0366 0x165639e891e8863))))) (q (q (q (q (w 0x10c622684bf0861 0xf4a226c1d50f55 0x166642181d5169a 0x23822fbc815105d) (w 0xec3aa46fb8076 0x1d5601d87d28dfb 0x1b23b2c03b0ec9 0xec3ab406d8076)) (q (w 0x1eae01d87d08eaf 0x1d223a8c03b0ea1 0xec20147498076 0x1ec601d8c6e8807) (w 0x28fa27ec03b09f9 0xec65047d18076 0x201e01d8c348fa7 0x6f2413c03b1a61))) (q (q (w 0xec23641bd8076 0x21fe01d8db688db 0x362440c03b1ce5 0xec73740d98076) (w 0x1b2e01d86ca910b 0x32c2044c03b0111 0xec0b548918076 0x229e01d89da82d7)) (q (w 0x2b8a313c03b0c4d 0xec3df48cf8076 0xa5e01d82968f7f 0x1542078c03b01e1) (w 0xec0c345518076 0x238601d8b28830f 0x1f620f4c03b03d1 0xec32e47d98076)))) (q (q (q (w 0x23e01d808e8cbb 0x325a01dc03b02b9 0x448d89690be2 0x195c35080c70db6) (w 0x1b645b58431088e 0x23a20aec3f30dae 0x246a1f9c1b30002 0xfcc0ae8001192a)) (q (w 0x2dac26e80c70db6 0x24cc260889e82bb 0x57421880c707e7 0x14444c28136818f) (w 0x22aa0aec0c715a6 0x3bac64244318a26 0x37439944dd862e 0xaa416f81af006a))) (q (q (w 0xba44cb8f19054a 0xc5c0f3836f0616 0x239643984dd050a 0x23944cd84b30a31) (w 0xdbc16f80dd1326 0x22ac43988e909ba 0x12ce3188bca81bb 0x2674384899b0bda)) (q (w 0x374499803d0712 0x6cc47482a509ce 0x20d40808d2d1dd2 0x3c6426e82a9035e) (w 0x21cc18b86e3050a 0x2396744851881bb 0x212c4f18e751155 0x23fe18086c90dde))))))) (q (q (q (q (q (q (w 0xf4430986631339 0x131c4b485b30e66 0x141c28b843110e6 0x266a218c4e711fe) (w 0x163a218c43111ca 0x28943da8a69194e 0x8c414b458f8f6e 0x1dfc713866d0aa2)) (q (w 0x18c441888371082 0x8c6185837f026a 0x3a331c86d0eed 0x1f143aa400f8daa) (w 0xc7c5c64777876a 0x1714237849891cb 0x229248bc52b11ff 0x13142618e891282))) (q (q (w 0x9e419e814c923f 0x38944a7812a829b 0x24be35a8d5e8257 0x24de14185bd0d39) (w 0x1d9a4a2c31d1555 0x228c375494789f2 0x16c2451c62909ce 0x35740ed81cb0c2a)) (q (w 0x228c4a1866310da 0x11bc1e8849f0a6e 0x28544ce89a7136a 0x1a7c33b86a11692) (w 0x2e8425c84c1098a 0x228c3d08ba09147 0x25961178a149147 0x25de23885031381)))) (q (q (q (w 0x228c6c68bcf12c9 0x228c5e7899c9147 0x77422d48a38982 0x25ee45188b692cb) (w 0x1ac24c1c18b12a5 0x21ca4c2c9930c8e 0x1454223498b8a0a 0x1cfc385498f8a0a)) (q (w 0x26a678b8932932b 0x30ca4d5c3211195 0x26be36189819302 0x1cba226c5bd0899) (w 0x2e424dbc6b50a76 0x14e443949b9939e 0xc7c4cd49c98e56 0x274e31a8e52939f))) (q (q (w 0x27663538d9d16bd 0x1cdc3858e291315 0x1cdc4ca498b8daa 0x1b6c4eece8913b7) (w 0x3a0c16f49e79336 0x246c1768e7f0552 0x266c17d836f05fa 0xbf448d42ed8616)) (q (w 0xbb6176810113db 0x1434094852110e5 0x43c4ee836a8a43 0x1cca4eec6db06de) (w 0x27741608eb508ea 0x22ac030887300e2 0x65c04d82a30876 0x844027800b0316))))) (q (q (q (q (w 0x1b6c14282f7047a 0xbf448d830b1336 0x279c1b5404f85f6 0x10e40dc80711dc2) (w 0x1c3415480dd0052 0x10541068ee9190a 0xdbc087804f0816 0x1b6c14282f7047a)) (q (w 0xbf448d830b1336 0x2541c3404f85f6 0x266c36d82fb009e 0xbf448d82850616) (w 0x22ac262817a809f 0x148426e8128812b 0xc2c4cd80950246 0x21ca04ac04f05f6))) (q (q (w 0x28044cb8c551db2 0x266c4ed8dc702da 0x22ac176811d0616 0xbec192836f021e) (w 0x40c37089030d4e 0x1c41b7836b012a 0xe1c286407180e6 0x2f74372804f012a)) (q (w 0x7a4722404f8206 0xaf43fe843e80e7 0x211437586770cfa 0x20204ac62919e2) (w 0x2e5a08ec17702fe 0x44c39841238d42 0x44e370872f05e2 0x135a0cbc30d168d)))) (q (q (q (w 0xa52176c5c507a2 0xf442ff42958d7a 0xa1c445883486d7 0x24da1c3c6990512) (w 0x10e62c68aed0ade 0x1afc21fc6a71205 0x143629d849e89bb 0x1904290c4150a49)) (q (w 0x1ff64df8e9c8dcb 0x2dac34f864712fd 0x1afc782899b133a 0x28943bf8a9315e2) (w 0x1ed43db87b91082 0x58c25c837f1326 0x22ac4dfc2fd0bc2 0xcb40b349dd932e))) (q (q (w 0x26524fac2fd13cf 0x23a41b089f796d6 0x27d44ce87b710f2 0x23a4351885c93f7) (w 0x178451288790d7e 0x27dc4cd4a038506 0xc9450188451526 0x27ec03f83771206)) (q (w 0xbf44ee88ab13ea 0x3a244cb89331b8e 0x349c49189ee93bb 0xe541cb817d02ee) (w 0x23a24fbc2d7193e 0x262c3c68d130292 0x7c1f0818e8293 0x7c42c886750116)))))) (q (q (q (q (q (w 0xf8631681a504b6 0xe541cb81771245 0x29a41f049fb85ba 0x20e441888210f2a) (w 0x178457883e190f2 0x182c53989029417 0x2dac582898b0292 0x27ec4748a0b133a)) (q (w 0x181454941499336 0x27ec47481a50292 0xc1436484048293 0x17841f086be8c0b) (w 0x3dc07c88a687c3 0x1f443ae87fa81ef 0x366c33e86d31892 0x164102820301ee))) (q (q (w 0x1e6410f821d00b6 0xc0c13c81a50f5a 0x7c06d80d880b7 0x1ffc0f882b50b22) (w 0x264c02d87930f46 0x1804305872b0a76 0x2dac582898b13b6 0x344c2e386051336)) (q (w 0x240c04182790d4e 0x282c4ce83530f9e 0x1784316887d1292 0x96c0d28149064a) (w 0x16e4cb8e8913ba 0x1e2c26987d70a69 0x9e436788fb05ce 0x35c45558e8281b3)))) (q (q (q (w 0x231c0bf800681b7 0x30f406c8718840b 0x28a44f08caf0532 0x2bc441789f30f52) (w 0x22ac06d88cb0606 0x17844ce86cf0d42 0x240c13c82dd064a 0x134e0a488e9040a)) (q (w 0x1f3c491817f0739 0x23a416e84d306ae 0x3a244ee814900b6 0x1014481405b932e) (w 0x1784316814986a6 0x367c4ce44d38d92 0x18b418f899b09a6 0xd82269c2fb0bc2))) (q (q (w 0x22ac47489bf1356 0x371c0b386d3933a 0x265c19284d31266 0x1b4a269c05b05f6) (w 0x265c4998dc713ea 0x280c21f46d380b6 0x21142f0862d13a2 0xc7c4cd86c91526)) (q (w 0xbec4cb84d30da6 0x24ca21fce8900b6 0x18b44e18605139e 0x3a240c744d38bc2) (w 0x1643ff859107be 0x3854679884500ae 0x232c4cd86c91526 0x1784316831d063e))))) (q (q (q (q (w 0xf7e12d81a505f6 0x266c3238b6b0e59 0x1fa4549866d064a 0x26743db88451042) (w 0x394c4fa88790b7a 0x134c48183df1266 0x16c21f81a504b6 0x16e4cb85e10c5a)) (q (w 0x22cc4ab80b11489 0x261c35b8aa917a2 0xa1442e8efd133a 0x3c244ce43df85b2) (w 0x23a41ef832506ba 0x266c4998dc705d2 0xbec18c83170622 0xba602d891b132e))) (q (q (w 0xa141ae859310b9 0x1d4c0558e8287bf 0x266c3268e7f01be 0x21043bf8dc90cda) (w 0x26745788831106e 0x178431682d907be 0x16c48d8285132e 0xf7e4998dc705d2)) (q (w 0x10fe78b84c51415 0x19b43238987133a 0xf7c47488791042 0x178431689331b8e) (w 0xf7e02d891b132e 0x8d44ce884d0009 0x248c138898711d2 0xe5c0a3809d0eb6)))) (q (q (q (w 0xf7c1a382d71b76 0x16c48d899705d2 0xed43e1887e800b 0x115422e801f0cfa) (w 0x7c4624859108b2 0x8843ca8a690cea 0x20e4418882110a6 0x282c5788879105e)) (q (w 0x96c0d285e10c5a 0xed43e38818828f 0x116422a801f0ca6 0x7c41138c7f0b22) (w 0x1e5453486750cda 0xf8441c88311042 0x17843168b5f10f2 0x344c12d81a50d4e))) (q (q (w 0x21f4138c147046b 0xc441a689fa85d3 0x117625c88aa87bf 0x164e4db84d39326) (w 0xddc18480711195 0x164c038c32510f6 0x371c5af883913c6 0x23a42f083df1266)) (q (w 0x164e370890305d2 0x266c46580731265 0x252418c83170622 0x2a42a246d390fa) (w 0xbcc3238bdd029e 0x1c433688cb0226 0x20dc4f1877f0596 0xa1412f8b5f1072)))))))) (q (q (q (q (q (q (q (w 0x248a038c6e11206 0xb740898395029e 0x1c4499803d069a 0xa142f0862d0b26) (w 0x240c36982e911d2 0xbbc53383ae80e3 0x248c41e81430dc6 0xb741428395072e)) (q (w 0x1e3c05e8af48597 0xb2c068899b0db6 0x2f616e83131196 0xc240b686db1329) (w 0x38ec0b38a011336 0x24cc6e383331e2e 0x1b4c038899d017a 0x240c35382e911d2))) (q (q (w 0x178402d891b000a 0x1c1a002c9970c5a 0x10b400c405b8a2a 0x145443940718ace) (w 0x79c1b040bd8a0a 0x31c18c870885d3 0xc7464282a885df 0xd8611282f08627)) (q (w 0x3212216c62709e5 0x13ce18e8dc514c6 0x33ca2c9c3271119 0x2a0a313c6c9060a) (w 0x2d7c35381e90aa2 0xb5c27941e98616 0x264c3528ba089e7 0x154603c85b30d62)))) (q (q (q (w 0x206422f80650ca5 0x2ba43a484030fba 0x21042778d751d46 0x19b432385511062) (w 0x96c1ec89490446 0x2e822a8c30f0bda 0x20844208a251c4e 0x141878551103e)) (q (w 0x184c43945519d12 0x264c369c3d11b46 0x240c352899d0506 0x17b45af86bf15e2) (w 0x1c2416886548e93 0x1d22168c0c70c76 0x266c45785b300f2 0x1d2600288cb0aa2))) (q (q (w 0x246c18f8c8f1265 0x1406382ef0e12 0xc64647891a8ebb 0x141457a870b1266) (w 0x31c3ae863b10e6 0xb444e4478b800a 0x191c3c5899d0b8e 0x20dc4f1877f0cda)) (q (w 0x31c45787491072 0x3a2400285511336 0x15462f6825b1196 0x7ac4c981bb0be5) (w 0x1edc4d487930972 0x21cc168899d0eba 0x1c1c3848505063e 0x19544cd819b018e))))) (q (q (q (q (w 0x154430f86310cae 0x17b412d80051d12 0xe1c369873285a3 0x16cc2ce84331156) (w 0x23a40d984a700f2 0x1cca2a8c00505a2 0x1b4e321860b0d62 0x264a3a4c5b300f2)) (q (w 0x1134358890306ea 0x1b3c19687170c8e 0xc643d9891b1452 0xc240b1870b06fe) (w 0x18ec4998dc7131e 0x1a843a480c71a8e 0x22ac2198551133a 0x6cc1c384a70b3a))) (q (q (w 0x1e42d982d111d2 0x1fac4658e89000a 0x31c39f8c5085a3 0x5f46544375821e) (w 0xe1e1688e891156 0x19dc352898519fd 0xba418588e9011e 0x22ac1c389331b8e)) (q (w 0x18c408780791292 0x3a2416883751336 0x1443b89690b66 0x15460bd8080870f) (w 0x1cac1f3853f0ada 0x10cc321860b0c26 0x6cc2fe84a70b3a 0x16cc1c385ed11d2)))) (q (q (q (w 0x1e42e3887712d2 0x1474482d106ea 0x22ac21986d2870f 0x17f60d984a70b3a) (w 0x17b42f588e912d2 0x17f2369c0790b9e 0x134a2fec5b300f2 0x142d980790d62)) (q (w 0x1d2432388328e93 0x18c42fe88e904b6 0xb441ba899b0da6 0x20ca2fec0051d12) (w 0xc2c6cf47498c62 0x26742fe87ea8ebb 0x13721c3c3870bfb 0x191c22644dd89e6))) (q (q (w 0x10c467f890311d2 0x13744998dc70d8a 0x212c42289e3144a 0x1b241828a930da6) (w 0x145c28380dd1236 0x312a218c99b0c62 0x240c22688e90ce6 0x21144f18a2516be)) (q (w 0x1bb432384511096 0x371c1858cff16de 0x1b4c4cd86311266 0xdd421883870d82) (w 0x141e0028e8905a2 0x23a417a86e10bf9 0x141c18e817d16aa 0xb441ba8431070e)))))) (q (q (q (q (q (w 0x15b2168c0051d12 0x1dfc111838788a2 0x175c00284dd106e 0x19fc3cf443185a2) (w 0x27444c981c1105e 0x32ec4db89030d7e 0xc441a686e11156 0x175c664899d0d46)) (q (w 0x141e12d863105a2 0x141c48d83870c4d 0x175c21888cb061e 0x26dc399438785a2) (w 0x3324360899d0f9e 0x22ac465830f13a2 0x175c1c3817d02fe 0x96c31882d10d46))) (q (q (w 0x232c28b80dc870f 0x21041a687671776 0x1afc5e58831133a 0x139c31882850622) (w 0x1b2418289d081bb 0x3a241c380dd1236 0xb4435185d7000a 0x1ac49140dd8c62)) (q (w 0x2ce43ea406b8b46 0xe6c2ac88ab0222 0x13744ea8f3900d6 0x246c5498845144a) (w 0x23a40d982dd14ae 0x1416885d701ba 0x18c42eb81490dd2 0x295c48d86c9193a)))) (q (q (q (w 0x37447481b305ba 0x117a035c2d1000a 0x22ac08b84c70842 0x1dc40ab87e10172) (w 0xd04481839b0eae 0x1d141248261064a 0x31c46648c3d0cd6 0x139c035899d0c9a)) (q (w 0x327431886a310fa 0x212c3be883f1452 0x137446588470efe 0x246c5498845144a) (w 0x23a40d982dd14ae 0x1416885d701ba 0x14ac228856280d7 0x1934630866b0223))) (q (q (w 0x158c29d84d2822f 0x1f3c23289688293 0x156c4c9839b096a 0x1f3c39843878a76) (w 0x9243238387013e 0x52422886750cd6 0x175c0358117133a 0x20fc51486c90c62)) (q (w 0x246c54988470efe 0x23a40d982dd14ae 0x3a24168800501ba 0x18ec74480bc80d7) (w 0x31c18f8af50e12 0x1ae002806b1336 0x2f206ec1631505 0x232a05ec63b098a))))) (q (q (q (q (w 0xbf4744837501ba 0xb4435185d71236 0x24cc45580051b8e 0x2f438540dd80d6) (w 0x22ac06e831905de 0x3592002c005018e 0x1afc41c89e30462 0x371c002899b017b)) (q (w 0x175c351806b1266 0x1643e894905a2 0x27942c8818f0ce9 0x13a43e8406b8efe) (w 0x45e288870681bb 0x52622886611ad1 0x299c6e7831b16e9 0xb4618e82dd128a))) (q (q (w 0x26d2177cad1116d 0x2854029831b9c8a 0x267417787b7144a 0x37a177c90f166a) (w 0x235a1bac3191ba2 0x381c142838785de 0x2702218cb35133a 0x1bbc23789b509ce)) (q (w 0x12e442089a70c6a 0x2d2c79487b5142a 0xc9c45b899d02c6 0x144c41d44d38d92) (w 0x131426988d70192 0x22dc59a899d0616 0x13764878431124e 0x269c50a8d6d0635)))) (q (q (q (w 0x1edc4f98a25173e 0x22dc1938b4b0f66 0x235c2188927121e 0x26ec59a899d1876) (w 0x144218dc93f09ba 0xc6e18d8431898a 0x267445b84dd1376 0x235a26ec93f166a)) (q (w 0x22dc26282ef0a26 0x13a61428b35133a 0x235a218c431116d 0x2674262851309a6) (w 0x10c44dd8301116e 0x2cd44ce84e9124e 0x134a218c93f121e 0x11bc4d344d38602))) (q (q (w 0x324274c4b9091a 0x22dc4ce84d311ae 0x1c2c14e84e889a7 0x267426989bb16d6) (w 0xbbc49f44d3916e 0x11cc080812a85df 0x32476081b11b9e 0x2cd44ce82ef11ae)) (q (w 0xc5c1c3412b850a 0x134c493812b050a 0x243c49f84dd0862 0x186c3f9412b966a) (w 0xbbe5088a671b9e 0x6cc1de80790b39 0x17ac4da8975070f 0xce420285cf0bc2))))))) (q (q (q (q (q (q (w 0x1b2417d890f0c62 0xb741778311124e 0x4ac59a899d0863 0x134c18f89ba89a7) (w 0x267409582dd05de 0xc7c177412b966a 0x2d2435f44d385ba 0x2674269831a89bb)) (q (w 0x3c8a18dc8b7166a 0x26ec59a899d09a6 0x15c422544e98256 0x12343318d5d053a) (w 0x13a428885e116d6 0x26d4722883114d2 0x11bc4dd831b121e 0x285214ecb35133a))) (q (q (w 0xa7479185111ada 0x2cd44ce84d30256 0xa7645b8c7b1376 0x1ba4095836f0e81) (w 0x10c449f412b853a 0x2cd44ce829d0256 0x32c06187f28257 0x13441f685711002)) (q (w 0x11bc35e852f136a 0x12e44ce89a700a6 0x22dc31884c1142a 0xffa14ec12b0506) (w 0x369414e431b8d7a 0x8144fb429d927e 0xffe18f8075149a 0xdb4386840b0a41)))) (q (q (q (w 0x269c35e869d10ca 0x2ac3a983ff095e 0x349c6448b57015e 0x192418f8d4f133a) (w 0xa0c45b84d300ea 0x136203ac93f0256 0x2c4413a8a5f03a2 0xb6414183470622)) (q (w 0x2ac6e7436d8256 0x1a2452b8c89153e 0x26ec14e831106da 0x24fc09582d900ea) (w 0x197203ac93f05a2 0xde43da86291322 0x269c35e8b33064a 0xbec4b084c70972))) (q (q (w 0x235c0b182d905de 0x32c06180350192 0x22dc260899d053e 0x31ea14ec12b00ea) (w 0x26d4168cded0d7a 0x32c0618035053a 0x2674177836f053e 0xb6445b80750982)) (q (w 0x2d3463d429d8256 0x4ac16c8e5303aa 0x18d46e7819b116e 0xa7614e81b3136a) (w 0x26ec5f4811f0069 0x13044ce812b053a 0x24c208fc8b700ea 0x16f43fa811f16d6))))) (q (q (q (q (w 0x26ec1ba836f0506 0x267409582d9053a 0x47e45b80750982 0xbec3d085d31855) (w 0x26ec79288d702c6 0xb64177811f053a 0x1d445b84c1133a 0x4c4a1411f8256)) (q (w 0x30c1688034853b 0x47c4da87710196 0xdbc260899d05de 0x22dc09582d900ea) (w 0x8e435c827280eb 0x11342e1864508e6 0x47e2de81d50da2 0x230a095c5f914f1))) (q (q (w 0x99a11cc69b0512 0x194c3374267808e 0xb461448c0084e7 0xe52177cb1b1175) (w 0x1c10281771246 0x12ec003c2db0e7a 0x32c203436d9172 0x353c44c43758186)) (q (w 0xffe0658825113e 0x10c618c831f1221 0x222a225c0790b35 0xb7444c41b5836a) (w 0x227406f84d3913e 0x13a6684891089b3 0x13a627483111411 0x225a283c7c11155)))) (q (q (q (w 0x145e455889d1c0e 0xa401588870625 0xae064847d0016 0xc4e2c181cf111d) (w 0x22a443d82451e59 0x202122c72b0e5e 0x11cc1d4452188ca 0x11bc35a850c8ab7)) (q (w 0x135626a85448a1b 0x7ea078c27f01e1 0x162a0fdc1cd0356 0x15c431486c919f6) (w 0x66c09845a38ba2 0x17f63de83788263 0x191631e863b0029 0x2e62330c7370e15))) (q (q (w 0xb6c1a888c71246 0x16144c6869c86a3 0x19be5508a928b0b 0x19ce39d811d0735) (w 0x16402b827901e1 0x2f3c4bd89ba81e3 0x1354288847a8d8b 0x17ec0c887830936)) (q (w 0x55410781950026 0x1e342e686210e56 0x1c1436b84150b8e 0x6460a9854682ab) (w 0x124c239898305e1 0xac20cac48d1816 0x644506420f812e 0x6520c8c3d10bce)))))) (q (q (q (q (q (w 0x15fc09541958a26 0xc4e2df83128563 0x24c220ac511162d 0xb6448582a714f6) (w 0x11bc239868d0506 0x126e491867288f7 0x2ac22fdc73d12a1 0x11bc0c84621851a)) (q (w 0x7542df83508323 0x18ac1b585b086a3 0x1af45ef84848da7 0x8cc13a448588de) (w 0x259c1ca42339622 0x1d4e18f8c8884eb 0x11aa3bec0c70e15 0x1774509427d84fa))) (q (q (w 0x14ac2b2446b8d4e 0x100620085348f17 0x162c67485710ca5 0x1e6608682a88f1f) (w 0xaa23cfc73715a5 0xb8e248894b05c6 0x356a3d0c7890df9 0x1cd22d4c5a90a56)) (q (w 0x185c2d847a38b9a 0x198628c86608f5b 0x233a3e0c4c11e2d 0x9e435389d10c5e) (w 0x17d23e3c6c9064e 0x14c40a047d18366 0x112a0a0c0d50906 0x120e35f8a530b9e)))) (q (q (q (w 0x15923ebc7951791 0x35e2392c56d0e4a 0x178441889d114d2 0x6423f0c2bd0c52) (w 0x14fc29048338b8a 0x148608e85670ada 0x53e270814f0a89 0x15161df80cb091d)) (q (w 0x20ca41dc73d12d9 0x20ce23786591aae 0x1c2a26bc4d7156d 0xc7c39e85110dae) (w 0x219648582a2907b 0x5060af83450281 0x14ec4db83f90f9d 0x119402883f482bf))) (q (q (w 0xad4614871a90ff 0x1a9c4c0867f0d9a 0x175c51489f30c9a 0x19340e085a88d9b) (w 0x16a64fc89f30bda 0x25c3848e290c81 0xa44224471b8d22 0x32460542918dc6)) (q (w 0x1b6c06389208893 0x223635e86209117 0x37ea453c52b0ad1 0x35543aa48c38dae) (w 0x14b631286330a5a 0x11543ab834508d9 0x14b456a866d0126 0x19341e787cd0f96))))) (q (q (q (q (w 0xd1622a8b828127 0x22b222acab71d51 0x6b4158446d8962 0x14b650588dc835b) (w 0x2bc4319c4c51499 0x63a3aac5e1113e 0x19b4335826107b6 0x1c443268d6b1e46)) (q (w 0x278406c43db8c5a 0x9e46578193187a 0x233e3508c71067a 0x15c400883db0b15) (w 0x237446788f90fea 0x1c443508f2307c2 0x28a4534877f0c66 0x20dc4f987a913f2))) (q (q (w 0x17843aa882f1062 0x32c408889f0c5a 0xc6421882fb0186 0x123423d852c87b7) (w 0x134a218c455149a 0x11bc49a893b0972 0x23e4138848d11ba 0x1c0c43783db0862)) (q (w 0x12d449643db8df2 0x4342cf8935077a 0x123434b846f08e6 0x76c3d68be08863) (w 0xf1420983d3007e 0x166c2cf8b23077a 0x11bc2398471021a 0xfe14186970d1a)))) (q (q (q (w 0x204465b83bd14a9 0x30c0658159113e 0x24e438087030862 0x12dc49a43c587b6) (w 0x5d60ba855087b7 0x1b3c6cd827f01ed 0x11bc58644318606 0x11561458e89138a)) (q (w 0x3bcc508836d1195 0xb6c6a786491916 0x25621b6c36f03ce 0x131c46244b788de) (w 0x27cc15981bb0b96 0x191c44b8555105e 0x9e43538c3d0e8a 0x22ec58088cd067a))) (q (q (w 0xd5c491436d86da 0x5da296c397073a 0x154649187590a4a 0xe543e786e502fd) (w 0x14b616e852d0aa2 0x2844779861b1015 0x2c14714852d0aa3 0x1ce46a782dd001e)) (q (w 0x28a41b688d70daa 0x322c0f38555105e 0x28942aa436d86de 0xc1454388450a5b) (w 0x23441b688d50d92 0x79c533855086db 0x8661fc82188aa3 0x1bf22cfc74b0fa5))))))))) (q (q (q (q (q (q (q (q (w 0x22a416645cb8f96 0x1c5427381108c37 0x208442986eb0cd6 0x15a2088c6c3108a) (w 0x14fc24d463388a2 0x16640ea80268937 0x5ec2328564804f 0x16661f3856282f7)) (q (w 0x1ad429d8737141a 0x2d7a372c5111aba 0x132c36546eb905e 0x2f0c1bc8c790c72) (w 0x1b0c037812315fe 0x28a418586a70666 0x210441c89e3105e 0x15dc304406f9062))) (q (q (w 0xde65fa866a8247 0x101e20384110a45 0x18c41118a2d0de5 0x15de12d8efa8a47) (w 0x209a304c6af1b0d 0x10b63ec86c7085a 0x10b231cc5830755 0x22c2216c30b1aea)) (q (w 0x14e410c46af8982 0xe9a10cc73b0dbe 0x5600b800d002a 0x1fca2f7c5ef1149) (w 0x12e445846cb836e 0x16c41b585808df3 0xdae04b85c50c16 0xfe2380c6a316cd)))) (q (q (q (w 0x295c44e47038a76 0x14443864715913e 0x1d561878b0a8e97 0x56615181590549) (w 0x97c61b83191139 0x21c23d6c0c105f6 0x2bea3e9c77d1186 0x22944e088710e0a)) (q (w 0x1f4c4e284c308de 0x1c441b78f231e2e 0x22d465e80c08fb3 0x3745e147d98fb2) (w 0x5844f1884104a2 0x20c4317862302de 0x2e846cf8a831072 0x216c45088b5159a))) (q (q (w 0x226413283710d42 0x1af44ad887081bb 0x226c44e89c10516 0x1c4c753846f114a) (w 0xbec06089c50986 0x226406e80c70fa6 0x1c441b78f231e2e 0x1ae415840dd8fb2)) (q (w 0x11bc239855b07a6 0x1a84199898082c3 0x946306887082df 0xac641b877f1ded) (w 0x188e06085d715e2 0x19b430f87ad0e95 0x188c45880dd04be 0x22d457888370efe))))) (q (q (q (q (w 0x193478b86c10d86 0x38e206ec0c10bae 0x1b6c3a5861f0bae 0x188e0608f1704be) (w 0x115438582510e11 0x226c18c86231e46 0x1c441b786db02de 0x37606e80c11e2e)) (q (w 0x227419688751879 0x37606085d701ba 0x193406e80fd1169 0x21c457c40c18182) (w 0x29da06ec6d71846 0x3f62e7876b07a2 0xdc42f58b9d1161 0x1a9445686a30bc2))) (q (q (w 0x264727882482df 0x16fc30d81fd169a 0xa0c16c81d50626 0x1ca44af41fd87a2) (w 0x127a128c0e319d6 0x127a311c3d10e52 0x1ae635183d10d3e 0x1ae42a087db1c01)) (q (w 0x209431182d501ca 0x16bc34b85db04a2 0xf443c182830af6 0x1a8445b86a5115a) (w 0xfba128c69f0d46 0x3804311c4630776 0xb54072804d1b46 0x188a35cc2830d3e)))) (q (q (q (w 0x1a8c35288ad07a2 0x368c7004623809a 0x176c35c88a90c46 0xf443c1828307ae) (w 0x1a8445b86a5115a 0x127a128c2510d46 0x22a43118e010a82 0x1a5c35088b70f06)) (q (w 0x22b41e882510b62 0xf5e34f86a30d4a 0x1cd429d85451d11 0x16c4348869707ae) (w 0x1a8c34f83d104a2 0x1a8445b86a5115a 0x1a9432d88ac84a3 0x94441243d78d46))) (q (q (w 0x21e4790425187ae 0x188e1808a4287af 0x16cc32383d71161 0x1dac0ed85b1113e) (w 0x196c41286390042 0x7f444c83d102de 0x1a8445b86a5115a 0xfc20fec69f0d46)) (q (w 0x126445643f188c6 0x126634f86a30d4a 0x204026846307dd 0x341dd84990a86) (w 0xf4434986dd0dbe 0x1a8445b86a5115a 0x7f4005825103ba 0x16cc59544638d46)))))) (q (q (q (q (q (w 0xe0c7444499836e 0x1a9445682830a76 0x118c35186a1116e 0x11942db83f48d73) (w 0xb240728735009a 0x3a240ee83d10dee 0x7f4005825108c6 0x23fc34f86a1116e)) (q (w 0x1a8c35288ad0d72 0x1bc4164873487eb 0x1341dd83f088c7 0x150c2a08081001a) (w 0x25c1ea839108c6 0x7741fa86910d2e 0xf440fe800b04a2 0x1a8445b86a30d3e))) (q (q (w 0x14ea006c6a5115a 0x3445281fd8986 0x1a9445686a1116e 0xe46006896284a3) (w 0x1a4421483d51bc1 0x3b7404c43bb8d2e 0x1a7c1288c2487ab 0x2c721f8c6a5115a)) (q (w 0x99445a86230602 0xf5439588990e6e 0xafc1f8844f0b76 0x1e4458869101c6) (w 0xeec656889f0722 0x1a8c35288ad04a2 0x227445483250d3e 0x128c35088b706ba)))) (q (q (q (w 0x1a9445682510d2e 0x16ec24f40e38d3e 0x1a5c12880e30e6a 0x22dc351869f0d22) (w 0x38e35288ad0d42 0x1434128c4bf1155 0x3445286a5115a 0x94215fc6a1116e)) (q (w 0x27c36f8e010a1e 0x1c7c34e43918e5e 0xb5424e80e50722 0x22b434f82bf0b82) (w 0x38c00688a50d4a 0x1a8c2e685db0506 0x229426186a1116e 0x116431340e5801a))) (q (q (w 0x226400688a502de 0x22d414186a310ba 0x18ac1e185fe82df 0x143c25489011aba) (w 0x38040b784bf1156 0x227434986d50dba 0x3945f387351c62 0x22dc351869f10ba)) (q (w 0xa0c35288ad0d42 0x942072c00d114a 0x1a8c390816f8706 0x229414186a5115a) (w 0x1a8445b80e3001a 0xb5625f88a4857f 0x2d140cc4391801a 0xa7c41f8c130f52))))) (q (q (q (q (w 0x2d344588edd150e 0x19ec16c81d5089a 0x227c18083250cee 0x1c9c1ae889d06a6) (w 0x38c1c888ab0706 0x1a8c35288ad0506 0x27a1ddc6a1116e 0x226413289890a1e)) (q (w 0x368c4418e010776 0x22ac02e846f112e 0x1a8c34f82bf0722 0x38c14186a5115a) (w 0x3941a9889f1152 0x5ba072c6a1116e 0x1a8c07288b50daa 0x1a9445686a1116e))) (q (q (w 0x38c00688a50506 0x22dc00688a503fa 0x38e35288ad0d42 0x39628285151c01) (w 0x2660ea85bf0131 0x3920b7c3010f8d 0x6020fec77d1186 0x1a3427281430232)) (q (w 0x27c2178e01048a 0x30445b85670ac6 0x30444f4119913e 0x1cdc39e88b70287) (w 0x9160d284d28303 0x7f4458819b0556 0xafe0c0889f063e 0x2bd434a82450545)))) (q (q (q (w 0x227c18f81fd1162 0x366a122c19b0302 0x3dc367833d04f2 0x6940d481a109b2) (w 0x39419b88970c02 0x2e412284e70a32 0x216c450819b057e 0xc7c0fe88b10bc2)) (q (w 0x1ea40c080c1113e 0x20c453487e3105e 0x6ec1af88988173 0xf4435885b10b7e) (w 0x183472988a50b8a 0x1c2431684bf0c16 0x1e5428a80e51846 0x22c42f086bf1072))) (q (q (w 0x30444f831f03fa 0x16c207bc6a10302 0x6ec32388a507a2 0x303c3a28b411ca6) (w 0x1a44344889d0c3e 0x3dc57a85330e1e 0x27cc25688ad0172 0x20c4534882f1452)) (q (w 0x7f445885e10d7e 0x604060889f063e 0xf841ff40b98d42 0x1a4c38782e30186) (w 0x254428880250d2a 0x22c435080b91156 0x30444f831f03fa 0x1b4a05cc89b0302))))))) (q (q (q (q (q (q (w 0x22743678c570c8e 0x16f422d8d25064a 0x213431c87ef03b6 0x27bc0dc862d04b6) (w 0xb5c45885e10d42 0x3224003802d1132 0xc7c0fe80b90c92 0x2e60c080c1113e)) (q (w 0xd6207bc6b506b1 0x182c07b872b0a76 0x1c2c4a880e51156 0x2e45b588b70e12) (w 0x182c08c40f78302 0x3dc18f8b6b0e0a 0x2e445b853b0302 0x39433881548233))) (q (q (w 0x14ec39581190e0e 0x2dac45b84ad115a 0xddc3db8a250172 0xc7c44f825f05f6) (w 0x22c2072c18101ee 0x22642f08a0f0cce 0x22b43528ba10d7e 0x22ac28886710cc6)) (q (w 0xddc3db8a2501ca 0x97c17d80b916d6 0x39607b831f113e 0x11ec3b886211825) (w 0x35746188c128233 0x4643208a951296 0x45c23d869d0c1a 0xa0c05c8b6b0a22)))) (q (q (q (w 0xc9407241198302 0x283c02988b082ab 0x22ac44c8a251c8a 0x1db425685930f6e) (w 0x171c35b88ad1136 0x7f612f868f0d6a 0x22740fe832701c9 0xbec18f889f0632)) (q (w 0x39605c88b701ee 0x22c2122cbd71155 0x4640ae889907c2 0x1cbc29c824508fa) (w 0x5544db88ad0d4a 0x227c18c889d03fa 0x22dc07b82fb063e 0x226c14180b916d6))) (q (q (w 0x98a05cc18101ca 0x39636a831906ba 0xb641908c911dc1 0x175c07e8c1281ef) (w 0x97c5418e89138a 0x225c0b482fd01c6 0x22dc072889d01ee 0x2a0a07ec0b90182)) (q (w 0x22c408cc25f0bc2 0x225c0b480fd0ee2 0x39444e82fd01ee 0x30445b80b901c6) (w 0x225c02e8e8881cb 0x3de06088b70172 0x115448f857f1825 0x1ff425d88b11156))))) (q (q (q (q (w 0x227418c80b902d2 0x3f607b80e51132 0x5a407e82ff1505 0x22641b8826501ee) (w 0x39605c80e301ca 0x79c3a98a1107fd 0xc7c072889f05b6 0x1d4a07bc0e5113e)) (q (w 0x227c18f82d713be 0x18b460c40fd81ca 0x229426180b882ab 0x6060c889c482bb) (w 0x2e451a88b7109a 0xae40c041918a12 0x182c053825b116e 0x142436b831f0322))) (q (q (w 0x57444f80b910e2 0x3dc44c81a501ca 0x6063888180814f 0x191c0c08a75116d) (w 0x29a43bf8ef10cda 0x57444f8831106e 0x96c05c85e901ca 0x1d6415e80f71132)) (q (w 0x3de30f858901c6 0x1c3206ec0dd02b9 0x29c07b80dd063e 0x22c2053c0e5113e) (w 0x3bba053c0a701fa 0x96c63e40dd8392 0x2e40538e8881cb 0x1c5c0dd80ba814f)))) (q (q (q (w 0x2ee4f98a29181e 0x1da207bc4bb0171 0x226418f82dd1a9e 0x22c407b88ab028e) (w 0x1a5436a80c7116e 0x3de053889b10b6 0x28446098edd11c9 0x226418f82dd1a9e)) (q (w 0x226c42d827101fb 0x2e4744847d014e 0x35ac0e180928303 0x20dc4fc8a290efe) (w 0xaf42b886ad105e 0x12c4356885b1142 0x24e2f080b91136 0x64623688331d11))) (q (q (w 0x34620e1c5bd014d 0x15ec35881bb0c8e 0x6420fec3d10b8a 0x64638880b90386) (w 0x24c05386bd1389 0x24e1ec80b90322 0x2e207bc68901ed 0x60445841919d12)) (q (w 0x22dc049815c8303 0x14240c84093801e 0x5746b68e88848b 0x24c45880b908da) (w 0x25e20aec2450127 0x1a741438825036e 0x11b4168819108de 0x2e4700863b0afa)))))) (q (q (q (q (q (w 0x5740c0831f01ee 0x5760db882481ef 0x3dc28d84bb1155 0x3172049c0b90126) (w 0x6bc5f240f78c3e 0x1f4c1de8c130dfe 0x2294346891f1382 0x13720c0c0b90986)) (q (w 0x1ad40c088b10e86 0xc7c04989c51d12 0x6062ee82ad0172 0x60445a83810ba9) (w 0x356c29d88b68323 0x16b424b88ad0b52 0x20bc4f989f9140a 0x7042ee86a71742))) (q (q (w 0x19f45e08cb6848b 0x139c609846b035e 0xef470489f91082 0x11bc41788311382) (w 0x271474486bf114a 0x177435382450986 0x6444588181116a 0x6461438e128303)) (q (w 0x7bc28b84f10111 0x109c12b88851896 0xcbc56686ef080a 0x11ac327867d0662) (w 0x27e44f187951082 0x20bc41c883113e6 0x1a9c374816f0d7e 0x216c45081c10bba)))) (q (q (q (w 0xab40c082df113e 0x3bb444e408983ce 0x27cc3ca81211c1e 0x2d7c0e0882f1072) (w 0x227c16f8089116a 0x17740f382ad0302 0x177c00e87c88113 0x6063188404803b)) (q (w 0x172a0f7c31f0f01 0x741e780d504a6 0x16b450285790072 0x27e406983a108d6) (w 0x70413386a713e6 0x1cdc002401d8bba 0x1e54263801c8073 0x1a9c5d0882f1072))) (q (q (w 0x7604484b90112 0x1ec1ab851d0ce5 0x3561938aba8113 0x916526873b1279) (w 0x24d2129cf411169 0x35c12286d5136e 0xc9444f80d5127a 0xe64124803a81ab)) (q (w 0x253418f8af50ab2 0x2e436a80d301ae 0xab443382b7165e 0x94c29d82790d4e) (w 0x303c12287310a76 0xee3538279056e 0x2544122c4c10009 0x26ec39e8b6b063e))))) (q (q (q (q (w 0x336406a803b116e 0x1e5400e86470bba 0xadc60781211072 0xcec19286a70382) (w 0x9e441789f3164a 0x7046078b688077 0x35601d882f13e6 0x1b5439c80a91389)) (q (w 0x2c94192801d0c8e 0xec13c882f13e6 0x131445a40a981aa 0xec4dc80a901ab) (w 0x48443086a70bba 0x2a601d882f13e6 0x3822090c4c50075 0x18242b888b10192))) (q (q (w 0x3a2445286b508de 0x70413c84c3138a 0x48444b882f0bba 0x303c5b480a90076) (w 0xec0e0882f13e6 0x1cdc326899c8077 0x1a9c01d86be8153 0x33d44d0403b8bba)) (q (w 0x193400e4121934a 0xf3c0e285ac84a7 0xa9a0e2c7cb0f12 0x2e9a133c1b3050a) (w 0xb6c1a98ddb0936 0x6cc46942b78e76 0xafe1ae88488573 0x25fa171c6db05e1)))) (q (q (q (w 0xc4413a42ff8d6a 0xcbe1a38d25153e 0xcde21984370915 0x225a19dc53910ad) (w 0xe4646283819db6 0xeee06580c31231 0xa7a1eac6af132d 0x266421c89310336)) (q (w 0xfc62de828308f6 0xfd645284c112d1 0xffe28981750e49 0x312a213c8810859) (w 0xc3c51d44298616 0x1542216c1a50c6a 0xc2c585442f89d2 0x113e31883388873))) (q (q (w 0x155403c85c30bed 0x171436788b906da 0x43222acb01119a 0x19246448937015e) (w 0x2332231c079018e 0x2e5a235c5c51602 0x194c6fb446d914e 0x1e1440c817100ca)) (q (w 0x12ec3a88403026a 0xabc6ba8d6506fe 0x18c4185825f1dfe 0xd3439d8292826b) (w 0x1ffc2f083f082e3 0x374c08f884511a2 0xafc42488d705d6 0x23543188285117e)))))))) (q (q (q (q (q (q (w 0x2c0c46585510632 0x23441c388c48527 0x232c2e785e10bd6 0x11ac76a42af9606) (w 0x190c1428267090e 0x112c21985510646 0x1e458188cb0b3a 0x99e37481b30b86)) (q (w 0x22ec3b689eb0aa9 0x31c12f88bd023e 0x6cc13388d501be 0x2c0c465855105f6) (w 0x26c43b6411f917e 0x14b43db837684cf 0x22ec1418849064a 0xc6412f88bd04ce))) (q (q (w 0x232c2a882fb11aa 0x47c46888bf1606 0xa4c0f488ba823f 0x230442f832304be) (w 0x2c0c4658551117e 0x47e08f86e9055e 0x8c20f4c46f0bcd 0x278c74f82570bda)) (q (w 0xc6446a82679072 0x155458188c110be 0x23542de84e28527 0x234413882671176) (w 0xd431c8a630316 0x388c15188970196 0x217c14282931422 0x155458188cb1182)))) (q (q (q (w 0x7ac4988dd88527 0x1b5416681bb03b6 0x235c19285bd0506 0x323c3f488bb11aa) (w 0x217c2f6807f04ce 0x278c58188cb1182 0x95c2aa88390f2a 0x304a149c293117a)) (q (w 0xd606180cb006a 0x47c45c8293117d 0x180c1da878e823f 0x8bc32988d107fa) (w 0x12402288c50956 0x1e2440c87dd18e6 0x224403687650f86 0x225c6c58cdd02d6))) (q (q (w 0xddc194832d0656 0x232c42f8c4b0eda 0x20e43ca89e31606 0x20dc3bf883114d2) (w 0x1b613285ed0aaa 0x2342149c6a118e1 0x2dac45e8c1513ce 0x11bc1c18a27018e)) (q (w 0x160c58188cb0b8a 0xb6445c42bf850e 0xbf403f806d1176 0x1b62aa883913c6) (w 0x22fc44b82bf163d 0xabc118407f91aa 0x217c1338d651172 0x20e44f18b031182))))) (q (q (q (q (w 0x1fc118c25f0aaa 0xd142c8407f917e 0x9c460b8227033e 0x18b4207815507c2) (w 0x6c0db88d11e0a 0x20c45348b0310be 0x66c0f588370efe 0x17b42aa88390f2a)) (q (w 0x11ac31f401b84be 0x22e400d81b90ab6 0x316200dcb031196 0x6cc2ad88d108d6) (w 0x66c00d82af0362 0x1fc14280350552 0x8c446a83190db6 0x232c45f806d117a))) (q (q (w 0x15544188a691606 0x1cdc08b401b823e 0x104286838080db 0x18ec1698977118a) (w 0x2c0c465806d0f3e 0x2e1a036c01b018e 0x319c33688bd0632 0x20bc41b8a290efe)) (q (w 0x1b446b864d0aaa 0x31c39f85d704be 0x1b645f801b1606 0x175c03fc25f0179) (w 0x230442f811f8d46 0x2354118c01b1606 0x1b657788bf00da 0x162a157c42309f9)))) (q (q (q (w 0x140453487e71c2e 0x394c08f88310352 0x230442f862d0aaa 0x15c42e988bf1606) (w 0xfec03688d10036 0xafe46684b50962 0x102118c231117d 0x250a175c50d0dca)) (q (w 0xbac26188c51902 0xafc23786b50d3a 0x15c4351882904ee 0x133426784c909ce) (w 0x232c03688d10036 0x8c446a86d51606 0x8c441785548463 0x1b431688d08463))) (q (q (w 0xa9c618803484ef 0xafe14186b705b2 0x1f9c27f830b1ae9 0x108c1da87770f8a) (w 0xca46ae83808653 0x21042c58011075a 0x23042aa883114d2 0x174c45f8b031196)) (q (w 0x1b4468801b0ae2 0x46118827709ce 0x22f445d8b9f112d 0x22e40cd8319057e) (w 0x9dc4668ef10b1a 0x235436a89db05d6 0x27cc5348841155e 0x232c2aa882f1062)))))) (w 0x15c42e988bf1606 0x4403688d10036 0x1195de 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523522113),(2,17181605972),(3,9334921799391490941024),(6,110513200488472),(7,140204712886465),(8,140200618721308),(10,128657491853511),(11,128657491853475),(12,1153043564357484640),(13,105563586084892),(14,60480052191273),(16,1148524020133814374),(17,8560320691627378655400),(18,1139548708729856096),(19,74357387415906546045231206),(21,8117526765266241953925),(23,76473229091767619497001093),(26,117108861214785),(28,1148557007428255828),(29,56628808704041),(30,140200686084250),(31,8707894644217726034088),(32,13423403111),(37,9740205143287027277828),(39,42041277739344567266812877476182106173),(41,1031441426146541737),(42,70125077064033227263737988),(45,9445872513899808006240),(46,140202028228765),(47,1148524020469555370),(51,129757741391974),(52,8449478081654409207910),(53,578497970453159175937049452976410764378116),(54,125906967560220),(55,933445177628103920827117264902),(56,1153043564156158048),(57,37782658402533364264574982),(58,17047036030),(59,14362927207),(60,15369789542),(62,1139539363417989148),(63,37783285762979102328365062),(64,11678236816),(66,89070240825409),(68,9408708773486299177056),(69,1657384043479703561),(71,37783285591831869449797657),(72,237708969987889299084955287558),(73,139104731275288),(74,563005484932866084),(75,15772442726),(76,60755311661705892692369510),(77,139104060407995),(79,1153043565162668128),(83,139104731193368),(84,77682818917565372318875732),(91,114861087508177387602280484),(92,16979329048),(93,562187348498575560873317479744620261236791),(94,309520676970324806273966931974),(96,8523358232),(99,16980599013),(104,572025879401398301),(105,11437512780695071825939),(106,16912449633),(108,234991013240874057862871503236141138340979123733987358),(109,7822266265149207978068),(110,1814694741419613348008145838254556868258111653805836861444),(111,139100771778724),(112,38387896242224961335820329),(113,12281896984),(114,1657385142992019497),(115,100067571908759),(116,117658348609682),(117,117659959279767),(118,106115154346132),(120,52174774864004437523367522917486272518),(123,1657454962383061033),(125,114861087508177387602346049),(126,1139527816665432088),(130,120409141239955),(134,125908242702482),(136,8519245897221822683026733994410080),(137,77380661294717442551406770),(139,9445872513899808071776),(140,531480285729488928),(141,1657394488840855599),(142,106114550341728),(143,4612149935372925149190),(144,107603696131653515860426793),(145,230904623325243),(146,6715371516291514327080),(149,8449626716386238996644),(152,13134969080324750639205),(153,574473397570472579474946146468),(154,517290348698315642435612811503910598705176),(155,9224480051020600803506),(156,1603340847951945763),(157,945881095376874730880709836831),(158,117661972979867),(160,130881457555898974932819993),(161,12885942296),(163,4685927904467770220550),(164,7221035530642633479064664073322577),(165,14362566807),(166,94905362875760140031025178),(167,122609909063777),(170,1657381844255637545),(172,7859177769895166623808),(174,1031415035249967128),(175,77380661420831976885592160),(176,4990039803419388945244282319568998),(178,1031430430157922473),(179,572012682375839804),(181,14462540113055049785350),(183,37782769082997806790533126),(184,77078097667814969713066080),(186,95668317429856),(187,106113677910112),(189,8191345271156518297696),(190,106113677893728),(191,106113677795424),(192,563017030610419767),(193,633902377806084753234494709938),(195,7626953571580080311196115892887558),(198,108313909174418),(199,29017319088586640263872516),(200,125906699182228),(201,1720444882952609847),(202,4320623719619147650707818693165152),(203,11806479192865823236121),(206,4990005135052663660285314892718183),(207,13134568226422339739683),(211,13134644785965663854597),(214,1031441426146468003),(218,1031448572972048517),(222,163424709428498568361369796612),(223,959372835448758429),(225,139100502671384),(226,4427185225866103737881091623014773809173823522),(227,10847144907794660253730),(228,10847144912193109418018),(229,1053962173867958469),(231,92919941062758),(233,96218610196582),(234,100616656707686),(236,96218475946086),(237,100616522457190),(238,100617059360870),(239,819750800968704162),(240,783718705347706983),(241,819750800968704103),(242,819750800901554279),(244,968391031363125350),(247,9445872497405590020289),(249,100066363891861),(250,9408839397670125191322),(253,8560118013149324796040),(254,520002968946109279594234920345324480872503),(255,70126146975196649444515973),(258,77378373758839614271201376),(259,7121285486749557244006),(263,9076856545638803193958),(266,1603336998385950761),(267,1657385142991691813),(268,9408947483510218170464),(272,1860056468783751209),(273,1657393389329055785),(274,106115691405456),(275,10920972448372451778596),(279,125908377215078),(281,75564985015906321871282337),(282,567509084023480361),(283,1711436585126076507),(284,1108003719122174131),(285,100067035119783),(287,1026926279431553061),(288,9445881521099733590183),(290,17181605913),(291,229256563752989),(293,117108324352147),(294,1441220604597821487),(296,14227677208),(297,69825901027369),(298,1441187618913443887),(300,90673421238055629412868113),(302,1441187619047448593),(305,76473782318449445920235689),(307,113945870563035884049211398),(308,3006801),(311,12886352040),(312,454909745544110086),(313,61151911480014601473173887797296496686),(314,77378373754336014710923415),(317,14499438109751106387972),(318,124826092412243085223190547),(319,11585127269531161944099),(320,119988322832710093093519364),(328,1058450378654703779),(329,210015244214319),(330,1022603459001754441068917350501),(331,63144820480361631993182179440556482566),(332,945881095376874730880709836847),(333,75566091829558493723254940),(334,120960574963859),(335,100616656683156),(343,262472305979671137239366647836),(344,13909417045911195656257),(347,9408708772937214533728),(348,1031441425005617300),(350,25233899621),(353,69219194495690680512733286),(355,1031445275242733716),(357,9445602264933595570345),(360,1126035161941205139),(361,1053962173263609884),(362,13422469144),(369,9334908288592877338794),(372,9408974501257543163929),(373,9408979006509391077472),(374,995415928602173542),(375,869295895366516764),(378,990908478737612841),(383,9445881521099197046880),(393,968384432145981542),(397,64986884076261718724255888),(407,9445840957363046514871),(410,10884146518071693852718),(411,130306423800013),(412,563017030879207484),(413,9445881504055088848992),(415,633902378211769004919182737511),(417,531460494117494825),(424,7416460417374965014630),(428,14361993240),(431,162734499242022),(432,75564985015906321535680656),(435,7859258841285528985747),(436,8154280603887161753628),(437,71637525808820345906708582),(438,8412584585258840055836),(440,11275149336),(441,139099093745796),(442,117111747002517),(444,500913923183326172729699139582135044915206),(449,9224389968582357172326),(456,117661167222812),(464,13208400242012188368963),(465,1603340847951945795),(466,108312768168068),(467,109412279795844),(468,116009349562500),(469,124805442584708),(471,128654740119714),(477,628949711360366354539018993813),(480,208915598680093),(482,77682818922113507938435136),(483,70428378556213192811683972),(484,13909331477518141374532),(486,15680304479186604277819),(487,179226167279687),(488,118210990497894),(489,14362935495),(490,15302557796),(491,495453140393926697),(493,963875878273024025),(495,9445881489759692726368),(496,531480287810060329),(497,436890949927436297),(502,9076703413905355251875),(504,7221156853301689525040369902600293),(505,14228652096),(506,14228717640),(507,122608030015634),(508,9445732875370438467680),(511,77076880250261747688251488),(512,3991994021096221496395933605232067700171751454),(514,4612235516962534817847),(515,76170481051454408871673953),(518,92369782382724),(520,120407396073604),(521,129203489095812),(522,9335011878529454473312),(523,1053963273715228876),(526,6913040420),(530,881503981245039526145455161380),(531,517282369375199241873000070440770232131590),(532,1441220604597706784),(534,126035128849273411609108509),(535,64382089057492231896121372),(536,427415756497255400472092983257965246070788),(540,15385147564608570531881),(542,207266331197469),(543,7821991499936500817961),(544,574462515688375871042698674200),(545,128657491853377),(546,1062975420436652134),(547,128657491853504),(548,138003474981021),(549,1062977070777532518),(550,1071982617677865062),(551,68727664861244),(553,519972560543174244632928595670747008188422),(554,477892007957054150972377727004),(557,1107991623957405862),(558,14227791956),(559,12396644407632368042000),(560,114912724066400),(561,9335083931727191007334),(562,114912455172192),(563,114912656949392),(565,135800155848732),(566,63475829640344755090502728764543991870),(572,9224371956933029175443),(573,1126017018992451753),(577,1693483217632657526),(578,532378599203199508167630536852),(588,1031448572971753574),(592,122060220711062),(594,139103926173900),(595,1062975417483559014),(596,120960574963845),(601,69827377823836),(603,1022603460071742158537467846711),(606,13909849404121283477566),(616,15301681255),(617,101709120864280),(618,1004424227301081185),(619,9076784490795289329812),(628,103908144267292),(631,1711436583984922653),(633,1031430429822132308),(635,16040419495),(637,9076870068534930620518),(641,121510733455456),(642,139103053766752),(643,842263295909134360),(646,1148536116775272544),(647,121510330736736),(648,139103053717600),(649,121510330343520),(650,139103053652064),(651,828708514817081368),(652,139103053258848),(654,11879645343),(656,77380661285716290946056288),(657,4612154443371538513961),(658,8154442781860312612961),(659,9298154428527721807969),(660,9298154428528259072029),(663,7933005281335363051622),(665,140754468700347),(666,12913153249393756520478),(667,122610245099616),(668,140202699612256),(669,140202699579488),(670,122609976205408),(671,140202699120736),(674,117112082866309),(675,1144036915529629793),(676,1144036915530088606),(677,141304291885153),(680,7859159753296627073052),(681,12986944727088527310875),(682,25234210844),(683,141302211256416),(684,122610378874976),(685,117112149655684),(686,141302210764896),(687,141302076940384),(688,141302076547168),(689,1153043565163184224),(690,999920077515260000),(691,1153043565162791008),(692,9445732885816805687392),(693,141304157175905),(694,1153042464845856864),(699,4686036001857164771369),(704,9076870068534930358374),(706,74357608821868127157780643),(707,14020552418997270446140),(711,1445712661769125924),(714,9335115463521987952736),(716,77379443800607426518491232),(719,2576029446791558767948389159059460),(721,4612149944718908162107),(727,1071984267951915110),(728,9076870065234516426854),(729,128108474212454),(730,131407277514854),(732,1031442526463664276),(734,16577388646),(735,128106594902118),(737,128108473950310),(738,16577650790),(739,17114783846),(740,131407411535974),(741,1472702368930988038),(742,140203773485158),(749,140203772993638),(753,13134644785966536532036),(759,109958209544216),(761,1031442525658071142),(762,1031441426146426982),(765,9335178518314817650784),(766,4353900011494989856800),(770,563009334029017143),(771,4612235513111291174948),(777,1148547113166618726),(780,125359560679527),(781,77078097627279823683764368),(784,9224480048271284691107),(787,563007133395148841),(789,1071984266945257574),(793,9445732885813583937617),(795,9224425999028509573298),(796,124804368728166),(802,1139541013222342803),(809,13503584176538450182190),(810,1062975419631042662),(811,1062975419899781222),(812,7933045818129988624486),(813,968384433085374566),(814,37783285749461706376445981),(815,139654017663150),(816,9408979025749167284320),(817,1126020867551830118),(820,69218936178212807294337126),(823,572025879065509947),(824,3080295),(832,8781695136259517259878),(833,1062977070777794662),(834,12013568058),(835,15532708014095745040434),(853,14093884496544365551703),(855,15301640277),(856,8781695138458540515430),(857,9445881521096176820326),(861,63475342877371665387029117773519175782),(866,206725233737769),(869,9371977404479702188158),(870,15237978948629875376183),(872,75566313294082264026914918),(882,9408979006509391880288),(885,27649703991),(888,8191322758109136601190),(890,125909316288644),(892,15301640279),(893,119697676230353639034028061),(894,1783450743219552262),(896,1612349146651205702),(897,77380661263198292808966240),(906,828752495685091352),(909,9445872501804575981670),(910,581897711858115769205664219282),(920,1153061708313116862),(921,117661971939353),(923,141304359002208),(925,141304358510688),(926,141304224292960),(930,1720444884026351671),(931,63475221155677851123268181240914559078),(932,572025879535616048),(933,9335178530960543547488),(934,65968943141580608564037695745023950854),(935,74357719574409954863661158),(937,139101174423700),(938,15385147564608570335261),(939,1841997538375368710),(940,15906668763),(941,131403519107230),(942,572025879401398337),(944,3252489),(945,237708971094869580593655521284),(947,208915598639133),(951,1711489362825265260),(952,125906363687060),(953,8744815141316982169778),(954,120960977641620),(955,262470492258837264976979705860),(956,609136625364764877852272533606),(957,3416349),(958,1153060608197492924),(959,3481969),(964,3252519),(965,990906277969002591),(966,1153061708111528038),(969,3449129),(970,3547433),(971,3416365),(972,8449559148646389416082),(973,37783433354932895166529548),(974,3547437),(976,1328587180855132166),(977,77078245480484180512456806),(978,206716105695273),(979,1603340847884836932),(980,3383611),(981,1769972933713297474),(983,14362271847),(984,973128469113632278444939690020),(990,21542912104),(991,7708107968794513469805570184945670),(992,116556756066369),(999,140200686117008),(1000,1031441426146467942),(1002,14228717593),(1003,1950085029682266120),(1008,563014831385903164),(1010,900808995714924616),(1013,14228717652),(1016,756693807639068712),(1019,3514721),(1020,1026909785281298532),(1023,3449189),(1024,4320673225129173158221870147584060),(1026,8412706207741372891336),(1027,500916747792812261799893371812118893150214),(1028,9335160516012076843110),(1030,5071211524843159262822410688315495),(1031,963859390498111574),(1032,864780198695960640),(1034,8377244302933504330179503731466295),(1035,9335160502266637869158),(1037,13208400238713586335751),(1041,819744202422255670),(1042,89070240825368),(1045,1134996176338190460),(1046,27918254181),(1050,954852191243370580),(1053,9335011878531535175776),(1054,1139539912636768352),(1056,3416445),(1057,1031433178601300070),(1062,69825901404201),(1063,1130529414847176891),(1066,819748051988135990),(1070,855784546461098086),(1072,12885696576),(1074,7785372777002392952978),(1075,1396215947962236935),(1076,9076870068531105128550),(1078,124809335447654),(1080,1139539363417989144),(1081,1053962173800874068),(1083,14227767369),(1084,28253659177),(1085,140200551866512),(1087,8560194582589327155296),(1091,990909029164671124),(1093,139105066057786),(1094,9224403479381037998243),(1095,8560307181928007909478),(1096,14610114065644726198278),(1098,563003285909807129),(1105,1693493106256977945),(1107,9445723872017259429983),(1111,1139536613565079654),(1113,16040419431),(1121,1153060608600219836),(1123,106115691372688),(1124,999917328870736022),(1136,589386341418282894916238396016171080187928),(1139,108314177724548),(1142,37782916638933249178353690),(1144,64986884076261718724296848),(1151,999917329072070758),(1152,990909030104055940),(1155,1022603459961061694091452440631),(1161,75564985015906321535549584),(1163,968391031362732127),(1169,106114751733918),(1173,1112493574183149722),(1175,9408897949412814897330),(1176,9224480039473044013205),(1179,1126024165750923366),(1181,959382731456061588),(1184,1031441426146623636),(1185,120960574963874),(1187,208915598581789),(1189,1067470223769706644),(1191,8117526774615312072845),(1192,9445872513898264363104),(1193,108312969625746),(1196,1022603459961061694095210537015),(1197,9224480051571094864050),(1201,13422567448),(1202,9076667383459068895334),(1206,9445872493556493942880),(1208,519992335122039003631696772935862404956262),(1211,1031444725486919776),(1213,1693493106324774953),(1214,11437553330685313736729),(1216,572024230805037118),(1223,1139539363417817184),(1228,1126015367845797990),(1231,4612217502564025598012),(1233,9335110973117842399401),(1238,563014831386099772),(1239,572025880072478782),(1243,9445881521097653338208),(1246,571992890965041181),(1248,1031445275242807497),(1250,1753185),(1251,1697892797673349145),(1253,869295345141883030),(1254,74357350589988337096376502),(1256,4612235522460361752636),(1257,68726389776420),(1259,1153060609606910145),(1260,37782916828106973583433764),(1265,3547457),(1268,257511175429753319072771342344),(1270,954865381221605437),(1271,125355601207443),(1272,1638497),(1273,3383607),(1274,69825766891579),(1276,3383655),(1277,9445602264933595422816),(1278,3121473),(1279,1715907196317302816),(1280,4353886500696107647008),(1283,959370086669648029),(1285,572012684456394793),(1286,1108007568553976006),(1287,1753288),(1288,117110606332051),(1290,17047289982),(1292,1108007568553975958),(1294,11806208974137992650777),(1296,12215083159),(1298,3449209),(1300,3383679),(1303,1108003720128938134),(1304,1715907196182986784),(1313,1711436585864306748),(1314,122606016749714),(1318,1157564200911634496),(1322,109964048203801),(1323,106115422945444),(1325,1139516820946305172),(1328,1148539965200285846),(1329,125906699354275),(1330,13423263798),(1331,103366442426531),(1332,3416421),(1340,8560320698775009566884),(1342,1053962173263970376),(1344,1711436584052031547),(1345,4353900011494855540768),(1347,1711436586065633340),(1348,1711437685778587708),(1353,25502392379),(1356,905332937783697448),(1361,38388006945223344514359351),(1362,7121289990347640266801),(1367,1711436584656273473),(1368,9224480048271284650147),(1369,5071189253408354293524805956468892),(1371,120960709206164),(1372,1139528917520195732),(1379,117660629598233),(1380,25234841718),(1381,129757943210147),(1382,138542827675672),(1384,175926222757913),(1389,1396185707433091094),(1395,1135000025904070780),(1396,1711437685778645052),(1397,12214607926),(1399,10469777436),(1400,25233973352),(1402,1153060609606779073),(1406,8560320698775009304709),(1407,11806488200064943972400),(1408,10469695516),(1409,10469679132),(1411,1139531116543770772),(1412,1031445275242807501),(1415,121506639339669),(1419,990909029500076180),(1424,68723839295543),(1425,1053968221517553861),(1433,9076653869361651851427),(1434,17046683733),(1438,14362869824),(1439,195719982784553),(1444,17047142519),(1446,968375087236694163),(1448,1441187618846335024),(1449,1031430430157848745),(1452,1153060606855192764),(1454,61146678563863869729240144123164606480),(1455,25233784887),(1460,17046683745),(1461,16980598910),(1462,37782916828102027123327024),(1463,37783433354957086570020912),(1464,1657439569086054448),(1465,9261121310098747441318),(1469,1053962173263855674),(1470,1711436585125814331),(1472,1711436584656052283),(1474,135804451725508),(1476,32644797613767974040444964),(1478,869298093518258324),(1479,1053962173935091798),(1483,14093884498194169839678),(1485,16040419490),(1488,25233899561),(1490,572025879132938300),(1494,117660226895897),(1496,1044956623343788230),(1500,14362787959),(1505,1711437685778513980),(1507,1144019321196298385),(1509,572025879401398364),(1511,25233973289),(1513,69827377799228),(1514,7932955736791659724959),(1515,1753173),(1518,8080529691580627828893),(1519,9076766462650938220691),(1524,100616656552069),(1529,1612358492500041766),(1533,117658617004164),(1535,11806479192864413949977),(1541,138003474981012),(1543,1396185707433091110),(1545,117108861214744),(1547,1657380194719703105),(1555,70125077064033227263738005),(1557,531481934996930592),(1560,1108003168359620771),(1561,1720444884832018494),(1563,4685936901222000189488),(1570,74356833941526190629372053),(1572,13134568226422340206633),(1573,1441187618913329184),(1574,563017027657588777),(1576,1153060609606779037),(1577,11806488200064876650521),(1578,1139539913710731452),(1579,314473646569911892749278756912),(1583,175926223028256),(1584,1720444884832018526),(1585,1720497661725851751),(1586,7121289990348714803263),(1587,1720444883556638779),(1588,1053962173263708200),(1589,14093884494344268292155),(1592,1720444884563222575),(1594,14093884494344469569567),(1599,1603340298196131881),(1601,10847144907794861588519),(1602,89070979162196),(1603,864794493823778964),(1604,106115490046100),(1605,139100905013276),(1606,141295767789633),(1613,1135035763589218428),(1615,106115490046116),(1621,9372085528807870210174),(1622,140200686051494),(1625,138552693194777),(1626,16913170556),(1627,1062975419295498403),(1631,11274985512),(1632,14228455464),(1633,1130529415317070011),(1634,8117522257819062239356),(1636,38388006945228844958187568),(1644,25301065787),(1645,117659958427673),(1650,208915598770235),(1651,15302459497),(1655,7379427294546869420060),(1656,1896084169378045988),(1657,4612235514761900949545),(1659,37783433363966486458794044),(1660,4612235514213554421796),(1662,37783433336941040001056809),(1663,37783433363966486458630192),(1664,38388006954238243303292976),(1667,1130538761300140230),(1670,1657394488773746753),(1675,1058448727910678691),(1677,138003005153428),(1684,37782990615083270971883568),(1685,15704875175),(1689,14056968488198980911154),(1690,5071142201107727433211534411808914),(1693,1031430430157774996),(1694,120960574709908),(1699,1139536612759584937),(1702,77378373745326615426236561),(1703,139101174309027),(1704,1153060607526346940),(1707,139102919499924),(1708,117659018788889),(1710,120960709206212),(1712,9076766473646994014357),(1713,125357748953229),(1714,1441220604597878832),(1715,13134969048988400803941),(1717,1612358492500041798),(1718,1031445275377049801),(1719,37783433323418694569132080),(1722,208915598762044),(1723,990909030103941189),(1726,135803981824148),(1730,1139539913710534820),(1734,25233776681),(1737,14362673192),(1743,572025879401398332),(1748,619044377030187124733630783666),(1749,128106528039079),(1751,70125113998062017867710609),(1752,138552827412505),(1753,11437553315291882373142),(1756,1603350193733672996),(1757,77378373745328265700499632),(1763,116561118134321),(1765,139100973129882),(1766,38388006954236044078710832),(1769,208915733127233),(1775,64383048427811054055399572),(1786,1053967671761666148),(1788,13577938670708035747905),(1791,1878069772278399068),(1792,128657491853336),(1794,881479806750528351035410128994),(1795,117110539223197),(1796,1031441426750709908),(1802,37783433323407697774977036),(1804,14094172729670303137886),(1808,9335106465120168362038),(1809,103366643875988),(1810,66498447197149730050310276),(1811,1711436585864364092),(1812,1153060609606656188),(1817,1396170314471628838),(1818,906210194015870844047968247847),(1822,1333091880732508196),(1823,140204578537635),(1824,7859042644311810392092),(1826,25233760311),(1833,59380540940324),(1834,76170185795474934163742844),(1835,999917329072046263),(1836,69827377823804),(1837,31435797845050211751428104),(1843,117110941868189),(1848,1711437685778513949),(1851,1441256888481579056),(1858,238048629997628),(1859,37783433336941040001097769),(1860,1736801),(1866,69827377463337),(1869,1441187619047702569),(1870,1441187617638187037),(1872,117661972045908),(1873,1711436583045398557),(1874,1135008819244875816),(1877,9076816018191502762162),(1879,837769594772398143),(1881,125905155538984),(1882,1139545960823275707),(1884,122060220588179),(1887,1441187619047546909),(1888,117110539059357),(1894,76170185777452288376840253),(1896,115762506486913437879214140),(1897,206714964467753),(1898,9076856556085707235506),(1900,9335178527111715979421),(1902,92919806705688),(1903,1126004373065261226),(1904,103366375317652),(1907,11437373172956323569689),(1912,1603340847884836905),(1914,851272692442398748),(1915,13577375652584423727169),(1918,4686036001307274739760),(1922,1657385142992019521),(1929,9335183030162460082276),(1930,68916593709524452335140924),(1931,116556755902488),(1932,1031427680707518597),(1933,1657393389731905584),(1935,13134568226422340206597),(1937,141304291393633),(1940,37783433354935644885319712),(1948,138554371817693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2459422 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155400d85d30561 0x1b4468801111ae 0x11cc0864011917e 0x1b6076848f0037) (w 0x2c0c46580c31c81 0x9de1438ab08463 0x11ac03c85b30b01 0x13a2158c1bb0382)) (q (w 0x20c4420836f1526 0x225a15fc0110aaa 0x232c11788c5098e 0x8c46be43299606) (w 0x44c1c8829b077a 0x5c4370834d136e 0x19b432688d70e76 0xa140b288b904b6))) (q (q (w 0x18c467288bd0bae 0x21040088b031196 0x155441b877f1062 0x5c615f832915de) (w 0xc7c3a98a630461 0x45a118c01105ae 0x4414dc4c30e7a 0x22ea15fcb031196)) (q (w 0x22e400e82318462 0x2c0c46589a3088a 0x31c31d861d0c8e 0xca62be817111aa) (w 0x18ec19482bf1189 0xafe0b888d5018e 0x2354063863b0535 0x2c0c465801102e2)))) (q (q (q (w 0x7ac15882308537 0x22e42eb819b04b6 0xef44d184451b0a 0xafc30b829b118a) (w 0x155441c87950c76 0x5c446a8b031196 0x35b426188c48463 0xc542fd8b01119a)) (q (w 0x8c403e80c70022 0x5c446a8b031196 0x115436888ba8537 0x1ce446b829b117a) (w 0xb4c23880110efa 0x31c03e870d0c7a 0x232c118817111aa 0xde2158c8b91606))) (q (q (w 0x48e2eb864d0246 0xac412d85ed100d 0x31d463884c90246 0x18f446b82d30d42) (w 0x1df438687390c3e 0x44460885f0bf6 0x1dfc4178a29144a 0x1f40638555106e)) (q (w 0x235458188cb0462 0x322c14d88bd02e2 0x441b7817111aa 0x232c16e855080fb) (w 0x3112091c0111606 0x32242d888c507a2 0x11642b782d70506 0x6ec45d846b0c8e))))) (q (q (q (q (w 0x213407281551892 0x22e41af81471416 0x1e54008885f0246 0x1dfc4188a691072) (w 0x2c0c2f08555106e 0x48e03e88d10c5a 0xbec18f8ae911a9 0x2104008862d0246)) (q (w 0x1f446885551062 0x32b40dd835e8247 0x155441c87950022 0x48c46b807d11a2) (w 0x48c13888ba8247 0xdb416e842e8247 0x232c03e801106de 0x48c45c40119606))) (q (q (w 0x2c0c03e88d10022 0xc1c540401190be 0x2694773892480fb 0xcd40e44123916a) (w 0xd7c1138c7f033e 0x20e4418879514d2 0x28520a3c62d034a 0x51c35f84c1001a)) (q (w 0x21e472988210cda 0x18b40d285e9121e 0x2024655400d84b6 0x269c141866308de) (w 0x1afc36286a516d6 0x20842de866d028e 0x3443c8e53133a 0x17a4487862d04b6)))) (q (q (q (w 0x15c41e4400d834a 0x11f4138800c82e3 0x3603a88f51126 0x340cfcb351339) (w 0x5f4008400d936a 0x89e0b180108393 0x32ac118c4c11339 0x31c18f8af51186)) (q (w 0x25dc221429b801a 0x45c31e863b142a 0x24fc260899d098a 0x22dc00680c70536) (w 0x12e46b689a68537 0x13044ce8511142a 0xa6c45b800d1e46 0xac4262873c8563))) (q (q (w 0x109a14dc8b70536 0xac6214824d04ae 0x22dc00880c90461 0x131c4e089748463) (w 0x144c096802b0ab6 0x5f41188191033e 0x445b4800d063a 0x23c49f402b916e)) (q (w 0x22dc03a88f512c2 0xac5a4829b1376 0x3459a84f28057 0x24fc2608266833f) (w 0x224c45b802b033e 0xa6c4dd897b12c2 0xae008807511ea 0x295c5318a110d95)))))) (q (q (q (q (q (w 0x2a4c4ce89270622 0x210400682d7166a 0x1d447a897b1062 0x38d2006c29b1376) (w 0x1d3440980d30382 0x13bc37d866d0f56 0x18c412d8ea31aea 0x344878b49061e)) (q (w 0x258444988b70bda 0x20e43ca882f13e6 0x20dc3bf88311082 0x23d414d89bb12f6) (w 0x22da006c02b00ea 0xac006893f17fe 0x26ec4bd883913c6 0x3603a88f50536))) (q (q (w 0x582015c5130021 0x1e42de86d115fa 0x1d642185c303aa 0x3a8c14b83310f7d) (w 0x1edc42280d384aa 0x2040eb861a82c3 0x21044a3419f8d6e 0x3bd402e81248383)) (q (w 0xc7446e832111e6 0x17665f88e90022 0x144c377854d13fd 0x3b4438c848d09ce) (w 0x17400686a1065a 0x23a406482fb08de 0xc8447986c9197e 0x4418e88dd1dea)))) (q (q (q (w 0x18d42f089d080bb 0x238c16388ef024b 0x1a9425884b50a26 0x23cc364805d11d6) (w 0x4477a83210192 0x17665f88e905f6 0x17408786e90645 0x23aa0ebc2e106de)) (q (w 0x1a8c3528b6b0cc6 0x17842fe42318d42 0x270400688ef065a 0x131c0b188e30dca) (w 0x17417d846f1132 0x75c47985110462 0x22620ebccbf11d2 0x75c6c942318972))) (q (q (w 0x956262889883af 0x43c19141d783ae 0xa5e263889884cf 0x47c117429b91c6) (w 0x218c46f85e111de 0x143447542bf91d2 0x1afc25c800d1532 0x131415f89c715e2)) (q (w 0x32fc47482fb1132 0x236c18c88f300ba 0x8ba0ebc29b03ae 0x32fc47482fb0672) (w 0xc4446d86310d92 0x75c46e831f11e6 0xf64353865c857f 0xafc477805d11be))))) (q (q (q (q (w 0xc7c47988d905f6 0x364a02ec1d711ba 0x1a8470c42bf88de 0x840ed800d08b6) (w 0x23fc32d852b0fe2 0x862de823111d6 0xd040e282610df9 0x19bc149864d1992)) (q (w 0x20fc51489f90c62 0xa4e2eb86a31526 0x1cec0448703033d 0x218c0c28293001a) (w 0x22647582ad07b2 0x1af4044819d0fe1 0x8c444c88eb098a 0xa0c15f85450042))) (q (q (w 0x23a417d805d05ae 0x2a4c41f8a29197e 0xc7c479831111b6 0x8614d81d711ba) (w 0x240a02ec0c90021 0x23aa044c8f90002 0x88440341218242 0x6762898492830b)) (q (w 0x265a0cfc4c111d1 0x3aa0ebc9390f82 0x5160a281f3156e 0x35e4c980d71205) (w 0x26820f9c4c10e65 0x88635f84b90bc2 0x10020afc73b02bd 0xe8431784cb027e)))) (q (q (q (w 0x19346cf8c611786 0x175c35186c31302 0x21043b789c08463 0xf8434688311342) (w 0x23ac19f8ba10c62 0xd3414283df0622 0x1cec35184b90982 0x19c2149ca0f098a)) (q (w 0x12e4149891d19b2 0x30c71f83a68527 0x72c6ae848f0a1e 0x57c2a282190dba) (w 0x11bc35a850d0082 0x131439d80050526 0xcbc1dd42938982 0x11bc6b0828305ae))) (q (q (w 0xa6e06180cb074e 0x4fc22f83fb0a69 0x318461987df0fda 0x20fc4fc8a29038a) (w 0x33dc3768261049e 0x1b0c318830f1992 0x399c00882ad0c9a 0x64455b8120838b)) (q (w 0x4428980c9037e 0x210411882fb061e 0x20c44fc8a2914d2 0xa1c3748671105e) (w 0x48625c84c7098a 0x23f4411846f0a89 0x139c25942bf920a 0x250c34d886485a7))))))) (q (q (q (q (q (q (w 0xc5616e8a1105a6 0x23ac23782d31285 0x66c04a890885a7 0x250c154894109ce) (w 0xafc23782890186 0xb4c129890511fa 0x210411882fb062a 0x20bc41889f91452)) (q (w 0x12e426384c50ce2 0x127a118c1210bae 0x105c35e829b0aae 0x10441d3855b17f6) (w 0x284406583750826 0x172a15fc2d71912 0x318461983cf027e 0x15e44fc8a290b4e))) (q (q (w 0x984127883f0006 0x15dc66486ed038a 0x193415f82fb0c62 0x1a8c37487110d86) (w 0x9040f040038bae 0x1adc65682b70d82 0xc006873b0526 0x12e426384c50506)) (q (w 0x24740af89148007 0x26845878e08827f 0x283c47583e11286 0xcfc4db853f0d1a) (w 0xf41ef83110226 0x1b2409f834d050a 0x3439d82930d82 0x130426280030462)))) (q (q (q (w 0xe35184b9098e 0x44c522818b140d 0xd3401e831100be 0xa4c36086c9027e) (w 0xa1c090800d0e76 0x131c26280030026 0x143c00b40038972 0x82452b85210676)) (q (w 0xd3439d82910316 0x203a02fc31100be 0x2912089c0c30196 0x143c5c7818313de) (w 0x250458b833b032a 0x17c0898e230552 0xa1401e83df0622 0x7cc507834d0e76))) (q (q (w 0x12e41a686e1136e 0x268201ec4c50e76 0xc1c0018125045e 0x11945dc83ff0022) (w 0x13143e7835506a6 0x24743648a0f03e6 0x1e3202fc4b9007a 0x1cec0f981218006)) (q (w 0x12e400789a5098a 0x1a4c00186b2827f 0x283c29081f30916 0x3c4d284c50e76) (w 0x4fc0e5400f8972 0x3e0078a0f03e6 0x139414e80c9020d 0x1b7c29c84710eea))))) (q (q (q (q (w 0x1cec290807b001e 0x7cc507803d098a 0x2e3c09089a4801f 0x3c281850f0a22) (w 0x12e40f984c50e76 0x148428889a4801f 0x12e4007835500be 0x283c0f984c50e76)) (q (w 0x118420b8872801f 0x143c002403d8ac6 0x1b7424f803d002a 0x13040af82190d26) (w 0x3c29d86b50e76 0x173417f405f898a 0x176c398407b8dba 0x27c2b387cf023a))) (q (q (w 0x143c53e41078e76 0x10403d81070a06 0x14ec02f87d50a1a 0x131c262873b001e) (w 0x1a0c059818c801f 0x25bc512895b0906 0xbec5e18125108a 0x17e36186a10732)) (q (w 0xc9438b824710a1 0x6423380a100be 0x182c2e485b5023a 0x10435086470c2a) (w 0x442818a7d09ce 0x14444b986c30a26 0x2454142838280bf 0xe0c3ea407b860e)))) (q (q (q (w 0xb1407340b3812e 0x289456440e782a2 0x1f416488450b02 0x2cc3718915178e) (w 0x1a840a8808101ce 0x3404b85c5098e 0x73c2c24107801e 0x27ec14d82a10243)) (q (w 0x228c47182dd1bbe 0x245403e8845144a 0x11bc26286950dc6 0x131c4b985c50faa) (w 0xcf4483413f801e 0x24dc48a8a6502a3 0x2f0c41f80b3050a 0x1f54237813f00f6))) (q (q (w 0x342638973012e 0x173c2c040b3801e 0x289447e8af10592 0x1f441f8845096e) (w 0x128a09fc5c50d42 0x17143ea846f020e 0xd2409f8914820f 0x128c02f80b3020e)) (q (w 0x1714237800f001a 0x44288897309ce 0x140c53e80970a26 0x10426384c50faa) (w 0x1ec371891480bf 0x1ee04b8bc300fa 0x238c49182dd0735 0x289438c88a3064a)))))) (q (q (q (q (q (w 0x1ec41f88451452 0x17c295853d0ab2 0x29f44b980110d86 0x139c28185110a26) (w 0x3435084c7098a 0x17e02087d5001e 0x6bc5658dab0b09 0x183c40284a91202)) (q (w 0x1042e2846f0d2a 0x1043ea86630faa 0x119c2b1410780be 0x41c53e8537013e) (w 0x17e02f84c7098a 0x1a442c081d906e9 0x17fa083c11d1a36 0x57e1a483110596))) (q (q (w 0xaf43148a250221 0x57c0838ce70c8e 0x3435086e90dce 0x25bc2058409001e) (w 0x143c2b6811d098e 0x25ca083c4c50faa 0xf0c215810703de 0x131402f850f0916)) (q (w 0x17143ea846f098e 0x1b04187812480bf 0x41e4b9800d0d42 0x238a088c50f1611) (w 0x23f445182d7004e 0x20fc42284b7144a 0x171466189151526 0x25bc4b9800d0d42)))) (q (q (q (w 0x3c02f873d020e 0x57e26287d5098e 0x23f4451844d11c5 0x20fc42284b7144a) (w 0x1b8c30a807b122a 0x57c273850314fa 0x11bc083896f0222 0x3c00686a10faa)) (q (w 0x131402f873d12e6 0x144c2244107898e 0x60e3ea84c502bf 0x358450685571815) (w 0x13140af8011020e 0x41e34487d508de 0x1854008813f0165 0x139c2898973122a))) (q (q (w 0x14dc063884f1646 0x28344e68c0b091e 0x41c02f8d61145e 0x1f5423784c7098a) (w 0x3c00686890d22 0x54441f807c80bf 0x213c2738973122a 0x44605848f018e)) (q (w 0x1040c18d61139a 0x11bc2638a6500be 0x3c00686890faa 0x1f66738af080bf) (w 0x324008830d0249 0x25bc28786c3156e 0x1a843ea846f0222 0x1314507853b001a))))) (q (q (q (q (w 0x31ac04d89148167 0xcdc35f882f1452 0x143c059897319ce 0x14ac3ea846f0222) (w 0x283c29d800d0d42 0x7bc24540b3898a 0x11bc262850f0e7a 0xc6a083c7d5141e)) (q (w 0xc3c4b9412585b6 0x1e9c331413f8022 0x6ac16e8a570dce 0x1ffc51288a311c6) (w 0x4fc31a8a89108a 0x2adc24580c9075a 0x3408389731286 0x143c2058409001e))) (q (q (w 0x11bc262811112de 0x32083c7d5141e 0x1314088896f17a6 0xc3450787d508de) (w 0x4fe083892d0022 0xa1c315885d0bfd 0x159438f8721028a 0x198c245842b0ac6)) (q (w 0x4fc28680411286 0x232426281110a1e 0x11bc083892d0166 0x2ada09fca0f0faa) (w 0x143c09f81518192 0x4fe3ea8a0f098a 0x10440b89f51229 0x51400686bd141a)))) (q (q (q (w 0xdcc2b185650e6e 0x12a424580ab0856 0x232409f8973156e 0x25bc083892d0166) (w 0x11bc262850f0222 0x1baa059ca0f0faa 0x353c49683330d9a 0x175c006825311c6)) (q (w 0x31c288866305d6 0x1444402846f1286 0x13143ea8a0f0166 0xdcc29b8478820f) (w 0x1af4473888d1b52 0x122c063810711fa 0x14444028ab70952 0x283c3ea846f098a))) (q (q (w 0x11bc4a141078166 0x309a09fca0f0faa 0x238c2e782d9039a 0x41c4b988a315e2) (w 0x6bc55b8cd90e22 0x4fc310884f122a 0x122c05988050d7a 0x25cc3ea8a0f08de)) (q (w 0x1044cc415f820e 0x57c006850d1c7e 0x1f5423784c5027e 0x198a09fc0b3141e) (w 0x28840fa8a7d0dba 0x14ec2868a610082 0x283c3ea846f098a 0x198a0afc13f0166)))))))) (q (q (q (q (q (q (q (w 0x41c4b9805f0006 0x17e3ea8a0f027e 0x17f430f85cf1595 0xccc0b1830d1e52) (w 0x250c008805f125a 0x343618151100a 0x4fc53286a702be 0x2cc50787d508de)) (q (w 0x65a02fc10712e6 0xc341998bc313fa 0x10407387a2827f 0x143453086dd125e) (w 0x57e23786b50a76 0x314c48a828b1da9 0x212c47e89e30d7a 0x57c0068bc3027e))) (q (q (w 0x1f209fc30d08de 0xc345e18845144a 0x29f42898011027e 0x17c27380b30a06) (w 0x1f54507810712e6 0x39c34e407d898a 0x1b7402080970f46 0x1ad429d850d14c2)) (q (w 0x283c237807d001a 0x17c059850314fa 0x245203ec4c50faa 0x24dc1428a6512b2) (w 0x283c237807b107e 0x2cc2818a7d09ce 0x1f5402f85130022 0x3c00686a1098a)))) (q (q (q (w 0x41c4b9807d125a 0x273204bc6950d32 0x283c04b80410506 0xc3ea40978faa) (w 0x41c4b9807d125a 0xeec0d5812081cf 0x228c47182dd1bbe 0x1ec1078845144a)) (q (w 0x25cc507846f01ce 0x140c53e84e7020e 0x17c28980110166 0x3c00684c50faa) (w 0x1ee04b807d125a 0x283c03d80030b89 0x25cc03e892d0faa 0x39c4008407b820e))) (q (q (w 0x167400185c2812f 0xb740d982b90912 0x211451288a311c6 0x139c0838973012e) (w 0x24b4007800d0a26 0x29f403d857d00fa 0x13143ea805f0a06 0x169406c400f8166)) (q (w 0xa643a28193092a 0xcf456d8c0f0276 0x1a5c36780ba80bf 0x142c008407b8d1a) (w 0x25e1458eaa80fb 0x2ce23886d9126d 0x2ee4d08917132d 0x29e206cce670021))))) (q (q (q (q (w 0x42073c57f035e 0x140c2464107825a 0x1be44d0412188e2 0x57e0648ab9027f) (w 0x34d400b8693129d 0x3fc3fc818b0522 0xe2409681270052 0x381c76080c9071e)) (q (w 0x13144584029850a 0x324262819c8307 0xfdc0bd8060831b 0x4b40938d63086a) (w 0xc4262851302fa 0x6fc4f788b1031a 0x4b617080c9140e 0xefc4b784c71161))) (q (q (w 0x4b414482870ff2 0x6c45c6417b863a 0x1a6c0bd848e831b 0x4b618e80c9025a) (w 0x2e820bdc1830a25 0xa43194195944a 0x40408182230a92 0x544093892101fe)) (q (w 0x5f4064831d025a 0x1bc41b89390efe 0x60c0af89b315e2 0x17b4006888912aa) (w 0x222c628402982f6 0x1cf42b4852b0326 0x12ec006851902fa 0x75c4cb867508a2)))) (q (q (q (w 0x1414559406f801a 0x40e25689a08193 0x248460781bb06d6 0x2f3c41789f31566) (w 0x265c08781e704a6 0x190438585050bf6 0x4b639e87091c52 0x4b400682ff0205)) (q (w 0x1c2471486410c16 0x40e2fd89970e7a 0x3c421881a3043d 0x20bc41c87a90f3a) (w 0x192c5e7833d04f2 0x165430f825b18ae 0x222c6fa833d0832 0x40c5b586d70db2))) (q (q (w 0x17b4353888912aa 0x96c014806e81e3 0x20dc3bf8a290c3e 0x2d7c41787110022) (w 0x211415840298bda 0x1a9c0ca406f8f6e 0x58404780908207 0x93419885ed0446)) (q (w 0x1edc4108c4b06ee 0x1a9c44489550206 0x23e4d9830b04ae 0x26cc047819500dd) (w 0x1be353888912aa 0x14cc71480c90e11 0xc6436d86610e6e 0x1444331813e811f)))))) (q (q (q (q (q (w 0x23c006825303ae 0x60c1b781e70db6 0xd0c490406f80de 0xa2037c6a700de) (w 0x1c3c3608b6b01e2 0x24e418f873d15ea 0xc7c155402980de 0x23e34a8b7280df)) (q (w 0x1bb2048c53b0019 0x1ef474d40c99a66 0xcb435085ed13da 0x171406b40f19236) (w 0x1ecc4f9881515b6 0x113412f808906ee 0x319c32385c300f2 0xcb436786a10e2e))) (q (q (w 0x3a1442c408986de 0x23a478a832d0112 0x3c5c170832d01e2 0x1464712408985fa) (w 0x1b6c76c8c850202 0x4e00980090632 0x4bc1ad81bd1205 0x16402180a30102)) (q (w 0x86c0f881eb00ae 0x1ed43db87970f26 0xc94100820b1d7e 0x1b6c4a48dcb05ee) (w 0x10e18482850632 0x35e0f3836f05bd 0x35c35e81f30171 0x66c02180b51d6a)))) (q (q (q (w 0xc642f682a91c46 0x22448d82851336 0xb7a05ac0a504ca 0x66c0f980df1d72) (w 0x2d405680b90086 0x15842af857d00c6 0x1c344c785150aae 0x1b6c13781050c8a)) (q (w 0x99418c85ed03ce 0x4c00880a50012 0x141b787111e46 0x4e4cd80891236) (w 0x83441a81b7005d 0x263c28285190e3a 0x3da017c2850632 0x1384161877f0152))) (q (q (w 0x28746e581f30f72 0x2e43f582df047a 0x17b40f3800b0422 0x315404d863d10e6) (w 0x441848319005e 0x143888f230026 0xdbc4cd80891236 0x29600980cd0087)) (q (w 0xa8c53181b70109 0x2940c880848153 0xa1400980a90086 0x266c044891b0632) (w 0xb8c19289bc8087 0xc6414280110086 0x10e4cd80891236 0x7cc1608475012d))))) (q (q (q (q (w 0x2142bf80b905be 0x2a40218f1917ba 0x26c62a863d10e6 0xa147918013005e) (w 0x1c441b780050632 0x266c0f380891236 0x106c20f85908027 0x25e64680048087)) (q (w 0x4e009843f132d 0x36142cd8009078d 0x145437f802f0afa 0x260d98005131e) (w 0xc9419982631205 0xc6400988e90db6 0xbe4cd80891236 0x266c0278e7717b9))) (q (q (w 0x9ea027c0891236 0x2961598e331e3e 0x1e240528139038d 0x1944481816b1122) (w 0x36c3368ef705b2 0x444f98a690efe 0xc244178831106e 0x18b40b38a010d7e)) (q (w 0x1a844a4887d0bc2 0x304017836f1b8e 0x246c18c801311d2 0x89a052c99b0112) (w 0xa146e3837d009e 0x18f422380c1005e 0x25c0048c550136 0x265c1b7801311d2)))) (q (q (q (w 0x22448d8319014a 0x1e40fe40099336 0x19c42e787d503e6 0x28a451286a10d7e) (w 0x243d987b713e6 0x6cc06f82d91206 0xbc06080a5132e 0x4c47480891236)) (q (w 0x1d0400240099336 0x24374871106de 0x1ed44208a428013 0x1cda009ca1d1506) (w 0x3a1c002899b1d12 0x51c5d086770cf2 0x9c41eb81a51ca6 0x1784004800d10fa))) (q (q (w 0xe2017c9970c5a 0xe6004800d1d12 0x34027c2e91155 0xbc47480390012) (w 0x113471e88e8805f 0x278c3ca8b511206 0x2df46e3819b1096 0x160430f859d0376)) (q (w 0x25a42d986570772 0x246c03c85c710ee 0x266c36e86df10e6 0x1438f802f018e) (w 0x24006836f0dc2 0x22619080108073 0x17cc04bc1db1069 0x117449b899308ee))))))) (q (q (q (q (q (q (w 0x27cc51281871206 0x21f4549883f108a 0x1fac24c80391292 0x26e48d802f00f2) (w 0x20d4439847504ed 0x171c1e882d10c26 0x29603c84990b66 0x266c45787371d42)) (q (w 0xbc004800d0136 0x26e00287eb0072 0x34ac11d863b00cd 0xbdc391835d0b02) (w 0xc64052813d1b96 0xa1434e85b3115e 0x13c033c0790b8e 0xe43f580050136))) (q (q (w 0x13e004800d005e 0x29612b85ed0179 0x252443e804f11d2 0x1404d80671336) (w 0x3401780390fd6 0x42027c6a70012 0xb4404b4067862e 0x240c45587330be6)) (q (w 0x171c3f58499009e 0xbc03c8009001a 0x252408f402f8072 0x1cdc4cd802f10fa) (w 0x3a24004800d000a 0xbe51286708013 0x1a8c2ee82571505 0x13e43d800c8073)))) (q (q (q (w 0x2bd204bc4330c85 0xb3a04dc73d0db2 0xb5c141845b04ea 0x2b639b800c8153) (w 0x2d66e9825f1461 0x3205ec4df11fd 0x5d400840d78a72 0x37e1ba894a81b7)) (q (w 0x22078c0091265 0x62c1d740018002 0x3e263800e81ef 0x2f7a081c28310b9) (w 0x8a464141058d7a 0x4be349847a825b 0x59209cc0cb17d1 0x141404d413d8622))) (q (q (w 0x4fe2ad89008137 0xb2a034c2db00d1 0xb640fd41478622 0x57e1c5823282a3) (w 0xcba0b0c0790931 0x18941e6416585ae 0x5ae239836682cf 0xa720bac6c30e2d)) (q (w 0x1a3c11c417b88e6 0x61e34d879882fb 0x3920cac3010b45 0x17940aa40e58bca) (w 0x65e1cf877682ab 0x189a0cec31f08c5 0x17b430241a38bda 0x6fe3548980837b))))) (q (q (q (q (w 0xdaa0e2c47d0789 0x17642bb41cd8c76 0x76635684b683af 0x5220f0c28d12e1) (w 0x1b8400641498cca 0x7d635b800c83df 0x320fdc6b50019 0x1b7c00641fd8dba)) (q (w 0x8262e3800c8403 0x32105c7390019 0xd4c006420d86ba 0x8461a6800c841f) (w 0x3210cc5db0019 0xd94006421b8a82 0x89e1b1800c843f 0x32114c3550019))) (q (q (w 0x1734006423186ae 0x8e639d800c8467 0x3211dc53f0019 0x1cb4006423d8e62) (w 0x91e397800c8483 0x32126c72b0019 0x1c4432f400d8e6a 0x98e3888546849f)) (q (w 0x42137c7110a95 0x3fc00841018202 0x2fe05f801081ff 0x4213ac31d0021) (w 0x5e400842778a3e 0x316062801082f3 0x420b9c1730021 0x49c008427b8a32)))) (q (q (q (w 0x460948010824f 0x422085c10f0215 0x43c0314109821e 0x33608780cc80c7) (w 0x1492094c10f0a4d 0xcf4337410f821e 0x31405f88108517 0xa460a98262851b)) (q (w 0x19640a98d5704c5 0x54e23781e911fe 0x98e23783371009 0xa4e0f7820d0019) (w 0x1dd214cc20d0481 0xac246407d80fa 0x24d41e880228537 0x130425c85b301e2))) (q (q (w 0x1bc214ec89f001e 0x2862150c52b019e 0x3c12158c1fb0122 0xa4447f42b38bc2) (w 0xb406641e983d2 0x3361518a5b13de 0x91a148c4c11149 0x24da15bc1f5041e)) (q (w 0x7f46fa42b980f2 0x8a404042bf8402 0x9d41ce42c18462 0x7448642c38392) (w 0x99c15142c591e6 0x7600e8c688593 0xa62165c7d505a9 0x7ec506429983ea)))))) (q (q (q (q (q (w 0x7ec12642d38122 0x7ec24f42d58122 0x8040fe80150122 0x130400442e18d26) (w 0xb8e08081268013 0xc9419981031219 0xbae0b188b485d3 0x345a17ec5e11365)) (q (w 0xe945738123039e 0x11cc0e583bf121a 0x2adc2468493025e 0x22d40b6802b0242) (w 0xba42fe82eb00ba 0x1a8435f882f13e6 0xbfe03382a88243 0x243457383330246))) (q (q (w 0x1a6c097846f08e6 0x3434090430180ba 0x1a8435f88370efe 0xc5653380348243) (w 0xa6a18bc2fb1d9a 0xbac0b6805d0602 0x3a941998c5f116a 0x26cc0008121062e)) (q (w 0x278c41789f303ce 0x1a8417e86bf1072 0xddc68682e88243 0x278c0f38ea5062e) (w 0x1afc41b877f1072 0x358c083429b8d42 0x174180802b0922 0x55c45a816d02c6)))) (q (q (q (w 0xccc1bb837d05f6 0x278c090825f0536 0x1afc417883913e6 0xbf44d980010d42) (w 0xa6e23e8a0a8243 0xba602e802b156d 0x445a84c50535 0x48609088f31366)) (q (w 0x160214dc3090bf9 0x182c0c485b107d2 0x1054012874b0552 0x12e433189a08313) (w 0x144401280e105d7 0x248419686cf098a 0x3a743db8a250f4a 0xc64044802102c6))) (q (q (w 0x304350800105f6 0xbf65e788ee81c3 0x21b424981890395 0x12e44d041898a22) (w 0x19b432682ea8397 0x1d2c2f6861f04ca 0x3040008511004a 0x20dc3bf88ef01c2)) (q (w 0xbae06084c505fa 0xbb633182ed03d1 0x4c2180c4c50181 0x17464384930bc2) (w 0x278c5348ad106de 0xbac06088391062 0x3843a5861f0a22 0xc0415e8001004a))))) (q (q (q (q (w 0x38609086a105d6 0x4641f881631135 0x343412f862d15fe 0x20e44f180250612) (w 0x20dc3bf883114d2 0x4c635085e10d7e 0x34f4686868d0311 0x22402e807d091a)) (q (w 0x1afc41b877f0262 0x4c628886a10bc2 0x34f40c4c1ab0551 0x22402e82eb882a) (w 0x144417543018a22 0x58c350829a85d7 0xb6448483330182 0x4c4175803514ce))) (q (q (w 0x2e214dc0010602 0x30dc33189a10972 0xbec18c892104be 0x4c401285110536) (w 0x12e4060429b8002 0x9428886631342 0x4c414d84d10002 0x4c606084c50002)) (q (w 0x50a0c4c2870311 0x4c4070429b898a 0x3c06040e18242 0x17424640c181c2) (w 0xc445338e5481c3 0x4c63e88cb48243 0x6d623b81b50751 0x26cc479813112e5)))) (q (q (q (w 0x13ec16a83d28263 0x112c321823303fa 0x24f2175c0790412 0x48e0918925064e) (w 0x3a180c60b0c81 0xa1c04283178a8a 0xdbc26080f10512 0x12ec4cd43198d36)) (q (w 0x83c0fa82408637 0xc860fe8246863b 0xf52191c4e70acd 0xf44007432780ba) (w 0xca635086a305a6 0x23ba195c3191161 0x13dc166432d8bda 0x83414982f1065f))) (q (q (w 0x388a198c06703de 0x89c166433380ce 0x6c40d587f8844f 0xcde015817a866b) (w 0xcd445883d5098a 0x248459089b28673 0xce415480670112 0xcae19583271212)) (q (w 0xf5414f83370669 0x22c426283270656 0x1c2c26280ac8657 0x3045b5808904ee) (w 0xcde1ea88b11366 0x2adc4d086a50149 0x1abc19389551112 0xcdc19588ef07aa))))))))) (q (q (q (q (q (q (q (q (w 0x139c44a802a864f 0x22c41ea8337064e 0x7d410682ce864f 0x26cc18480b48657) (w 0x22c40b181830a22 0x47c47f4337864e 0x3c25c89a10122 0xcdc23e89551112)) (q (w 0x60c28889b31162 0xc240b180b4866f 0x2d645880c1064e 0xedc15f8d8d0cc5) (w 0x1be44d0846f0916 0x1edc51284c712de 0xcdc18488ef1896 0xc9c4588163016a))) (q (q (w 0x5440a28564857f 0xd41f483eb07ce 0xac416980911aba 0x12e426289a1156e) (w 0x22c405a8337001e 0x4205ac3d5057e 0x72405f856907ee 0x43e3ac810e8023)) (q (w 0x57a037c0cb00dd 0x36ec0b283970d12 0xbf41074145868e 0x54605a8939040a) (w 0x7d42de81d711dd 0x28940a880a913f6 0x24841828ce5108a 0x2d449c8631028a)))) (q (q (q (w 0x62c1b0892082a3 0x6e404e8631037a 0x27ec1ca839711de 0xb434480b51272) (w 0x27634782a3054a 0x2e5c0bf8b0f114d 0xd2c17b821108ca 0x24844b78a29044a)) (q (w 0x2e840de84c7105e 0x1a9c05a89390c62 0x79c0dc818b064a 0xa8c152802d0d12) (w 0x544484809d0d1e 0x2762608996805b 0xb447783351422 0x3532016c68f0546))) (q (q (w 0x32c5c6415f82fe 0x284453383350ff2 0x2d449c86af132e 0x32c14387f88317) (w 0x6e650882ab0546 0x1b0c49083051899 0x284514846c840b 0x12cc1ce882f09ce)) (q (w 0x8942f6817f1742 0x1a9c05a8939040a 0x24240c588ef064a 0x18c40de420582a2) (w 0x8141088921057f 0x2d449c818b11de 0x9020c5c1511212 0xc3c2028d9f0d82))))) (q (q (q (q (w 0x7243ad86310bda 0xe541cb88ef0a3a 0x2424016818b13f6 0xb605a893902a2) (w 0x2a610781f50151 0x2e82016c4c50059 0x231c35083f9097a 0x2d449c8325041e)) (q (w 0x1fe422781da82a3 0xbec0a882cd020a 0xb418889210d92 0x3c14180b51272) (w 0x265c23783170d7a 0x268426289090982 0xc29741058972 0x265c4d0810511de))) (q (q (w 0x242400784c10972 0xb4a082c0b51272 0x28a41e8899700be 0x3c26089f30f52) (w 0x12e44e8883f1342 0xbec318844f1526 0x9e435384c50d92 0xb41888921020a)) (q (w 0x41415f80b51272 0x24e401683111242 0xba44d0402d816a 0x131435784b9132e) (w 0x12e405d8aa280bf 0x6fc31886af001e 0x17c18386c9067a 0x2d449c84c50472)))) (q (q (q (w 0x17b44e8405f805a 0xcd4318830f11de 0x13044cb8a110372 0x17c49083110d4e) (w 0x24e401682390d86 0x17471140bb816a 0x244c07f8080820b 0x2ec082809c81ff)) (q (w 0x248405a89390622 0xcb202fc4c500be 0xd4408140bb8206 0x265c02e8c88820b) (w 0x2d449c82750982 0x3420a8c05f1212 0x23bc2f680d18c62 0x8e450881b9066a))) (q (q (w 0x2d449c802d098a 0xbec72c415182a2 0xb4262823902a2 0x2ea0c5c0b51272) (w 0x5441c2818b09a2 0x24e4016805f1212 0x72a016c09d016a 0x139c187805d156e)) (q (w 0x242431884b3080a 0x2d449c802d05ae 0x17e26089970d86 0x131405a89390472) (w 0x9040fd814e8177 0x6120a7c1ef047a 0x8dc0a781418282 0x72a0a8c66d0c8e)))))) (q (q (q (q (q (w 0x2ec02f81ef05aa 0x19b432381bd1242 0x2e8441b877f0c62 0x96c16b89090d4e) (w 0x24e401682dd11de 0x5040f74185816a 0x61411b815105e6 0x96c0de8921050a)) (q (w 0x20bc4aa88890c62 0x1dfc41888411072 0x24243538ba1106e 0xb416e88ef05ae) (w 0x2ee05d80b51272 0xbc412388b30411 0x24820a0c1ef047a 0x18c40de80bb0622))) (q (q (w 0xb7447782d71212 0x2ee05a8939005a 0xad406782b10139 0x23bc5d0882f13e6) (w 0x268426286a705ba 0x84449082790972 0xb5c48480bb064a 0x17c05a8939005a)) (q (w 0xb416e88ef0bda 0xb645880b51272 0x17e17d83110b0d 0x2ee13d81c91989) (w 0x131c4b7896d019a 0xb5c0a2828303ce 0x26cc18f81830e7a 0x22c405a8939005a)))) (q (q (q (w 0x22c4288809c82a3 0x61601689b30306 0x10ec0e48011020d 0x222c320830316b2) (w 0x1c2c299870f0dae 0x1cf418f81850052 0x26cc05a89390306 0x460a88909005a)) (q (w 0x38a434980df0139 0x1cf418f88b11a9e 0x24e401689b30306 0x4600888ef016a) (w 0x446fa883d0139 0x26cc0c188b10136 0x4605a8939005a 0x444eb85951e25))) (q (q (w 0xc7c0c1809b0e7a 0x2d449c802d1366 0xa606b82b68023 0x1ac2016c2110481) (w 0x223a04ec60d0c16 0x24407440b58d2e 0xb34047828f056e 0x5dc08e81d11396)) (q (w 0x83c11c82db03ea 0x278c470837e811f 0x5460b8867081d3 0x2da0b8c1ef0531) (w 0x95c07488031096 0x1c2a05bc30b034a 0x212074c27b0112 0x2e445a4085818a))))) (q (q (q (q (w 0xba4352893482ef 0x4426080f107c2 0x3bc0f84183913e 0x10e43da87910852) (w 0x95c2f481a5016e 0x2240568950816f 0xf820c2cb6b01df 0x3bc4d2818b8d4a)) (q (w 0xac02e82e91816 0x2dc0bb84c101e2 0x356205bc1830022 0x67c015805d156e) (w 0x25205bc0b71132 0xf82077c011047e 0x13040c5418388fa 0x54447f418b913e))) (q (q (w 0x35741d684c7125a 0x139c0c589350122 0x1304078862901de 0x3be00885e9113e) (w 0x12c032808d04e5 0x2e2025c75f1026 0x166413140658982 0x2b1c04882d31aba)) (q (w 0x3c408b85110172 0x24f45b580ad00ca 0xcbc17c406581de 0x7d40f78171041a) (w 0x117c134865281df 0x31fc10a8b3f0456 0x1ffc12c821d084a 0x2abc42588450f3a)))) (q (q (q (w 0x10b4291881f1e0a 0xc2412b81a509f2 0x13040bb862d0bca 0x19405b801101e2) (w 0xe7c43380d282a3 0x19fc4f989e31082 0x20bc41c88310fc2 0xab472286a7080a)) (q (w 0x34e31485e9061a 0x5c20c5c4391061 0x7f422141718c8e 0xca4482419f8402) (w 0x226c0b184b91506 0x34c13285e9061a 0x58c00940d38022 0x4e13285e9061a))) (q (q (w 0x34c00980e307c1 0x54405b801108fa 0x1ac3dc401380ca 0xdfc0238049008a) (w 0x179412b81a51cb6 0x54423e83090c5a 0x194009817702c6 0x3304009c011016e)) (q (w 0x278c5688898808b 0x237c03f8a431096 0x178423e830910c6 0x4400988dd016e) (w 0x844a84047808a 0x23cc5b580ad008a 0x52a009c013008e 0x89a022c2f30122))))))) (q (q (q (q (q (q (w 0x1304078404783a2 0x191c027800c8093 0x7bc22884650cd6 0x2b1a027c09103f6) (w 0xac44f805d156e 0x131c32e406587e6 0x24f418786a71252 0x23e444f8011016f)) (q (w 0x3c44f40d380ca 0x6e6305803c82a3 0x24416985991ab9 0x5462888151167a) (w 0x2da069c3f301a6 0x23e403280d3015a 0x11a05bc89f0022 0x87c5ea404783ea))) (q (q (w 0x174097848c81a7 0x52c19541cb8056 0xb640ac826701de 0x19405b80130506) (w 0x83459940ef87e6 0xb640ac881104ce 0x24475c81390506 0x7d400980ef0297)) (q (w 0x3be1f98065016e 0x4e4618817b1021 0x6e413141598a22 0x1d640ac809105aa) (w 0x3bc5b58511022e 0x7d400983f308fa 0x52c59e40ef816e 0x3bc05684c101e2)))) (q (q (q (w 0x227c05b81f500ca 0x56c5ae40658026 0xc942d5837b04ba 0x191c0a4800d0796) (w 0x1dfc2c58df90762 0x211c4fc89e30ffe 0x2db441f884b108a 0x18d412f85d10ece)) (q (w 0x13e400885710616 0x2de0f782c8801b 0x1f82077cbd701e1 0x1a9c18589ad0902) (w 0x52626081771136 0x68434382810fbd 0xec41d9847f08be 0x6545b6884519f2))) (q (q (w 0x22742738b810d92 0x228406d83310aca 0x12fc185863510b6 0xa0c26080e302ee) (w 0x36e12f85710ba6 0x14406d80b70019 0x20404184650132 0x3ae402380d31dba)) (q (w 0x524071828305b2 0xfd407781fb0122 0x4c0088177097e 0x2e403280f10982) (w 0x1fa006c0f10982 0x11f403286a70bc2 0x228445a8011001a 0xac070404790b6))))) (q (q (q (q (w 0xb6418a8ee08107 0xd42e988008133 0x1a740818b330ade 0x26413381ef041a) (w 0xb64141812f0106 0x226c0fa86350616 0x4c00888b5008e 0x1972023c00d00ca)) (q (w 0x3ea05bc7e1073e 0x35d453483a3055e 0x210437686c7155e 0x1f82069c30b0c6a) (w 0xac02e8493075a 0x194008830b0d4e 0x58c08c40db801a 0x4418580db01c3))) (q (q (w 0x36e3538065008e 0x6c42c8855b1aed 0x19c0c482a90336 0x20c44f98a690246) (w 0x18b42f08e45105e 0xac02e8ab700ba 0x36c18c80130022 0x19e0068065008e)) (q (w 0x1a9c033830901c1 0x19e03280470022 0x19c419281031771 0x1ed44188d650442) (w 0x442f0825f01a6 0x4c015805d156e 0x11c006847d00ca 0x97c5188e2681a7)))) (q (q (q (w 0x58c06dc6350232 0x11c00880d3061a 0x2c417c40d380ca 0x40c59986190756) (w 0x7bc106832b0d3a 0x4bc04c81cb04ce 0x243475281f50272 0x11c18c806701a6)) (q (w 0x34032801303ce 0x1dfc5b8856c808f 0x391408c883702ae 0x19e12f85e10d4e) (w 0x198c53483f11209 0xdfc03386a30f6a 0x2e40b184b90232 0xbec2f0818504be))) (q (q (w 0x144408b89510c3e 0x340238b6b015a 0x36008801300ca 0x221c34b87790551) (w 0x17fc1e98d630922 0xaa401880608027 0x34f4249846508c2 0x7bc76f40318ada)) (q (w 0x11cc08440478622 0x1a74179823b01ae 0xc440f78285048e 0x8cc12040618472) (w 0x2272032c20903fa 0x4431a8211037a 0x69c0254067801a 0x29a43d881f118fe)))))) (q (q (q (q (q (w 0x20c427688210f2a 0x2e8404a8cf11072 0x2e240d285e90c6a 0x12fc13a83990492) (w 0x18d435382391156 0x12e45081c9034a 0xc45c482090025 0xe6455b81070492)) (q (w 0x12c015827500ba 0x3411c81c900ce 0x440d28635055a 0x1427c80948027) (w 0x340c181a50472 0x226400980110d4e 0x9d41cb401382ee 0x1ac0488bd68063))) (q (q (w 0x16402b83e5047a 0x1e6c42381ed0c8e 0x2a4c0d1879119fe 0x22740dd87550d92) (w 0x59422d827505f6 0x18d411c825b0152 0x83c0fa81a50bd2 0x3400888991136)) (q (w 0x3a009c1770026 0x1304138404b87f2 0x844107886b11ee 0x694678884519ca) (w 0x8d447b40678c6a 0x181c17d84c10152 0x19c12086c103de 0x82467280e50c8e)))) (q (q (q (w 0x33c472988451042 0x340d286350472 0x3562033c0110026 0xa140a0406b8122) (w 0x8467288db0422 0x18d415e88311082 0x3411c86a700d6 0x84054406b8022)) (q (w 0x8e4033806b11b2 0xb02033c013001a 0x3a035c2390096 0x2446d8403d807a) (w 0x326a058c01300ce 0x91c08e820100e2 0xb1410480650432 0x8e4035823d0c8e))) (q (q (w 0xf4287899a80d7 0x8040fe8c9b0982 0x2c403582b7007b 0x3411c801300ce) (w 0x79400580628027 0x28c0fb85bf0a1e 0x74c3a7400b8ada 0x19e104886d0432)) (q (w 0x80c09680f50f41 0x4a035c2e505ce 0xb0a058c00d05ba 0x4c05882311246) (w 0x1102069c00d0472 0xf6423280510016 0x3ac1258a0f1dba 0x5fc4918359000a))))) (q (q (q (q (w 0x3863648bac8017 0x2c070840519b5 0x57c31a82fb0bc2 0x2c4069810b0017) (w 0x4411c809101ae 0x8c4114820f0422 0x2c600682c10026 0x19ac32382e10499)) (q (w 0x114437988470efe 0x27c038801909ce 0x136c2b3401983f6 0xb740bf800b0216) (w 0x8e42f080190022 0x8c410782110026 0x34160817f0452 0xc3c00886350162))) (q (q (w 0xb74018400b81a6 0x51a00cc2390392 0xc8c02f40318472 0x191c78d881f1082) (w 0x924491823b047a 0x3411c839b072e 0x442f0800b0026 0x11a43ff8e0480bf)) (q (w 0x1b2467280c9108a 0xc44d889d04f2 0x2f5c00280670ae2 0x15645dc86290bc2) (w 0x47418782390122 0x283c1ec80b680cf 0x1c02038c6a3061e 0x20fc4fc849f0796)))) (q (q (q (w 0x91c34986c1150e 0x191c10c807103f6 0x17c08e8067047a 0x6401882dd061e) (w 0x4c00682390022 0x23c02f400b8016 0x4c006800b05b6 0x269425c81768017)) (q (w 0x24402588b48027 0x2c11c82c10026 0xf41234013801a 0x12e44d281fb0122) (w 0x2c11c8013116a 0x1784008400b801a 0x1c2471483008027 0x6416a8bd68033))) (q (q (w 0x3411c8951000a 0x3418f800b16d6 0x36430800b8016 0x226c2f4818b16bd) (w 0x1afa018c00d0022 0xc42f480e30316 0x226445a800d0022 0xc4262800a8063)) (q (w 0xf625d82708063 0x29a025c0bf0109 0x198c482405f83ea 0x3c411a80a706d2) (w 0x394c10484bb0962 0x6945b586e90c5a 0xc601880110016 0x38a4384810f0e15)))))))) (q (q (q (q (q (w 0x13ac2a9811480cf 0xf8c0cb8057011a 0x1fdc00f842518fe 0x163c3bd879714d2) (w 0x3a744f487b50f76 0xc242f484c30976 0x95c0d2803102d2 0x13140058011113e)) (q (w 0x2c26288990016 0x22740b7889a8063 0x228402e8507053e 0x226a02bc47d10b6) (w 0xc34379407181c6 0x18dc248408589ea 0x15a046cb07110e 0x276408c819b02da))) (q (q (w 0x226a047c30b0d4e 0xc2c16c80db02da 0x7545a689c4813f 0x66c76e86c919f2) (w 0x131402b889d1136 0x174047809f0666 0x1784316830b1d12 0xc4005800d01aa)) (q (w 0x17458b40578022 0x23c00788a4811f 0x391441b877f182e 0x17404c818915d6) (w 0x2c0448e8904ee 0x3400880570062 0x226c353811880af 0x5c4133405f80be)))) (q (q (q (w 0x226c3bf80990566 0x2140398e89108e 0x216c02f856b116a 0xc431684c51142) (w 0x4402b830902d2 0xa1c1d240318016 0x36018800c80af 0x104a018c2770e15)) (q (w 0x3a2202fc0bf018a 0x82c5b58af504ee 0x19c26280fc80e7 0xc7c105800b00e6) (w 0x20b2039cb6b001a 0x1a8c0398ef114d2 0x82c5b589d70c3e 0x2e32039c00d0022))) (q (q (w 0x22ac02e8a111dba 0xdbc44c84d30976 0x34262808584ea 0x13d44d6408f8016) (w 0x2c04780d5061e 0x266351801100e6 0x2640d289d301a9 0x1ce005801100e6)) (q (w 0x88a016c1ef0059 0x21e404a88210a9e 0x1204ac5e9034a 0x73204cc2770976) (w 0x32c0c6809f83be 0x19c1c182870826 0x8a426a82d10132 0x1904120824d0462))))) (q (q (q (w 0x10dc38d80a90032 0x2dac4eb8af5063e 0x824006800b0416 0x1ac15d409980e6) (w 0x2ec4094406b84f2 0xf44237821b1286 0x3a2445688ff0626 0x27c42df84b1098a)) (q (w 0x26404780730016 0xc2047c00b04aa 0xc7c033403196d6 0x19e006800b16d6) (w 0x13541c18287013d 0x90412682310452 0x6457a80a90c82 0x275c18f871b1c52))) (w 0x824006800b16d6 0x6604781e700e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14228119617),(1,959372831891447833),(2,17181605972),(3,9334921799391490941024),(4,14227611673),(5,15301853280),(6,15302393982),(7,1638425),(8,1867876),(9,1867881),(10,128657491853511),(11,128657491853475),(12,1153060608130326654),(13,125908377297061),(14,70730204146698634427949111),(16,12684951592),(17,8560320691627378655400),(18,1139548708729856096),(19,74357387415906546045231206),(20,77380476813767555505176672),(21,121510329843740),(22,9445840982102460817534),(23,3448935),(24,9445872493555621019676),(26,117108861214785),(28,463906499773931552),(29,56628808704041),(30,454916892369690630),(31,8707894644217726034088),(32,13423403111),(33,13134550210373220933668),(34,5071154579601352135327015408484448),(35,869299194237894782),(36,14228652057),(37,89070441603100),(39,7464459111534497937755207514259552),(41,1031441426146541737),(42,70125077064033227263737988),(43,108313909018756),(45,9445872513899808006240),(46,14295408668),(47,129203489120284),(48,4990032375778489109653475654631453),(49,112159649464349),(50,1153050709974827110),(51,9445872501803568840733),(52,1031430429822230630),(53,234991013185143973934279498391940976430590197139374086),(54,8449568160244697587860),(55,9335011874132884488325),(56,7986397208),(58,9224403478279714316390),(59,14362927207),(60,15369789542),(61,8377157636851232390965923869581367),(62,120410818641948),(63,37783285762979102328365062),(64,11678236816),(65,117112082006044),(66,869248057081036824),(68,16980090908),(69,1657384043479703561),(70,626473226376195468948147830932),(71,15301853224),(72,122609975935072),(73,139104731275288),(74,68726255525929),(75,138554371817669),(77,139102919336032),(78,8744815164408538407014),(82,37783285672897214108999686),(83,139104731193368),(84,1153027620096893054),(86,141304223744096),(89,9335070435223637778534),(90,8560257640133083578470),(91,4612217498713587154973),(92,16979329048),(93,626461740068122968795093139484),(94,9261251931532384870502),(95,10000424988),(96,125352849408065),(98,10000310300),(99,16980599013),(102,5132014194461976480229703684522013),(104,69827377823773),(106,16912449633),(108,117110941868060),(110,1814694741419613348008145838254556868258111653805836861444),(111,1067470223769706658),(113,12281896984),(115,1044961021927170211),(116,1153060609605763100),(118,106115154346132),(120,14228652116),(123,128654740119717),(127,619028357250304586020564369436),(128,102814740275228),(129,104465886945382),(130,905329640255856742),(134,125908242702482),(136,1031441426750742624),(137,963887429118500950),(139,9445872513899808071776),(141,1657394488840855599),(142,106114550341728),(143,4612149935372925149190),(144,623986162221011624301329293436),(146,7932969247040450404496),(147,8117414157133414563868),(149,8449626716386238996644),(151,117112149827753),(152,9297717515585212448808),(153,574473397570472579474946146468),(154,517290348698315642435612811503910598705176),(155,9224480051020600803506),(156,117110270664837),(157,945881095376874730880709836831),(158,125907034923177),(159,120960574570628),(161,12885942296),(162,9445602263834016809143),(163,1153027620231143593),(166,94905362875760140031025178),(167,77380033961302096868261985),(168,77380587467209846416998464),(169,626462647500425004406549561441),(170,202316918161449),(174,1031415035249967128),(176,125907571351654),(178,1153056757490606263),(179,1914099667802275899),(181,959376684142108819),(185,106113677910044),(186,14093884498194169970750),(187,8322285592),(188,106113677795356),(190,118210789032115),(191,106113677795424),(192,563017030610419767),(195,1031440325762252946),(198,869298093518127237),(199,29017319088586640263872516),(200,125906699182228),(201,1720444882952609847),(206,1139536612759625830),(207,138002400526401),(214,1031441426146468003),(218,69219342069648768820912290),(222,563009331009085481),(223,69827176489022),(224,229256563695645),(225,139100502671384),(226,9482765981703309074496),(227,10847144907794660253730),(228,106113677393948),(231,92919941062758),(233,96218610196582),(234,100616656707686),(235,572025879065493545),(236,124829523934538837711609911),(237,100616522457190),(238,100617059360870),(240,63475626845952026810442286191566831718),(241,819750800968704103),(244,65894390228326215200850017),(247,16845856894),(249,14363033625),(250,16577388670),(253,16577650814),(254,16846250110),(255,70126146975196649444515973),(256,16846119038),(259,7121285486749557244006),(260,16576921702),(261,141304224292990),(262,105015911309438),(263,106115691372670),(264,106115691405438),(267,1657385142991691813),(274,106115691405456),(276,106115691307134),(279,125908377215078),(281,131407411134566),(282,567509084023480361),(284,141300197212256),(288,9445859000902036734078),(290,17181605913),(295,131407344418943),(296,14227677208),(297,69825901027369),(298,11275083816),(311,141304156643425),(312,454909745544110086),(314,12953559068),(315,139103053717532),(318,124826092412243085223190547),(319,11585127269531161944099),(325,572025879065485367),(326,864780198896730140),(328,13422469192),(329,9076870063034755113086),(330,1022603459001754441068917350501),(331,11274887208),(333,12885942369),(334,1031429879059234880),(336,7933045818124619472919),(348,1126025815018365030),(352,106115691053182),(354,9297978760649094578279),(355,1031445275242733716),(357,14228717653),(361,968391031161602144),(369,66497856896837420582068252),(372,118211794960412),(373,42540407606810824912630437877121859680),(374,75565796785243248598499425),(375,869295895366516764),(378,990908478737612841),(383,842270997860220956),(393,968384432145981542),(396,12013019161),(397,138552693194849),(398,9445858996500970266750),(400,9445840980455139557502),(428,14361993240),(440,11275149336),(449,9224389968582357172326),(465,1603340847951945795),(466,108312768168068),(467,109412279795844),(480,208915598680093),(487,179226167279687),(488,118210990497894),(489,14362935495),(493,963875878273024025),(496,531480287810060329),(502,9076703413905355251875),(508,9445732875370438467680),(514,4612235516962534817847),(515,76170481051454408871673953),(518,92369782382724),(521,129203489095812),(523,1053963273715228876),(526,6913040420),(542,207266331197469),(546,1062975420436652134),(547,128657491853504),(553,519972560543174244632928595670747008188422),(557,1107991623957405862),(559,12396644407632368042000),(560,114912724066400),(562,114912455172192),(578,532378599203199508167630536852),(592,122060220711062),(594,139103926173900),(595,1062975417483559014),(601,69827377823836),(619,9076784490795289329812),(628,103908144267292),(637,9076870068534930620518),(643,842263295909134360),(647,121510330736736),(648,139103053717600),(651,828708514817081368),(660,9298154428528259072029),(670,122609976205408),(674,117112082866309),(685,117112149655684),(686,141302210764896),(690,999920077515260000),(694,1153042464845856864),(706,74357608821868127157780643),(719,2576029446791558767948389159059460),(727,1071984267951915110),(729,128108474212454),(732,1031442526463664276),(734,16577388646),(735,128106594902118),(737,128108473950310),(738,16577650790),(753,13134644785966536532036),(759,109958209544216),(761,1031442525658071142),(762,1031441426146426982),(796,124804368728166),(810,1062975419631042662),(811,1062975419899781222),(812,7933045818129988624486),(813,968384433085374566),(817,1126020867551830118),(820,69218936178212807294337126),(824,3080295),(832,8781695136259517259878),(834,12013568058),(853,14093884496544365551703),(856,8781695138458540515430),(861,63475342877371665387029117773519175782),(890,125909316288644),(906,828752495685091352),(926,141304224292960),(931,63475221155677851123268181240914559078),(932,572025879535616048),(933,9335178530960543547488),(937,139101174423700),(938,15385147564608570335261),(939,1841997538375368710),(942,572025879401398337),(944,3252489),(945,237708971094869580593655521284),(952,125906363687060),(953,8744815141316982169778),(956,609136625364764877852272533606),(959,3481969),(964,3252519),(965,990906277969002591),(970,3547433),(980,3383611),(981,1769972933713297474),(983,14362271847),(1002,14228717593),(1003,1950085029682266120),(1010,900808995714924616),(1016,756693807639068712),(1023,3449189),(1024,4320673225129173158221870147584060),(1030,5071211524843159262822410688315495),(1031,963859390498111574),(1037,13208400238713586335751),(1041,819744202422255670),(1042,89070240825368),(1045,1134996176338190460),(1050,954852191243370580),(1053,9335011878531535175776),(1056,3416445),(1062,69825901404201),(1066,819748051988135990),(1072,12885696576),(1076,9076870068531105128550),(1080,1139539363417989144),(1084,28253659177),(1087,8560194582589327155296),(1095,8560307181928007909478),(1111,1139536613565079654),(1121,1153060608600219836),(1123,106115691372688),(1124,999917328870736022),(1142,37782916638933249178353690),(1144,64986884076261718724296848),(1169,106114751733918),(1173,1112493574183149722),(1176,9224480039473044013205),(1181,959382731456061588),(1184,1031441426146623636),(1185,120960574963874),(1193,108312969625746),(1197,9224480051571094864050),(1201,13422567448),(1202,9076667383459068895334),(1211,1031444725486919776),(1214,11437553330685313736729),(1231,4612217502564025598012),(1233,9335110973117842399401),(1239,572025880072478782),(1248,1031445275242807497),(1250,1753185),(1256,4612235522460361752636),(1265,3547457),(1272,1638497),(1273,3383607),(1276,3383655),(1286,1108007568553976006),(1287,1753288),(1288,117110606332051),(1296,12215083159),(1298,3449209),(1300,3383679),(1318,1157564200911634496),(1322,109964048203801),(1323,106115422945444),(1329,125906699354275),(1330,13423263798),(1331,103366442426531),(1332,3416421),(1345,4353900011494855540768),(1347,1711436586065633340),(1353,25502392379),(1361,38388006945223344514359351),(1362,7121289990347640266801),(1379,117660629598233),(1382,138542827675672),(1389,1396185707433091094),(1396,1711437685778645052),(1400,25233973352),(1402,1153060609606779073),(1406,8560320698775009304709),(1419,990909029500076180),(1449,1031430430157848745),(1455,25233784887),(1463,37783433354957086570020912),(1469,1053962173263855674),(1474,135804451725508),(1483,14093884498194169839678),(1485,16040419490),(1488,25233899561),(1490,572025879132938300),(1505,1711437685778513980),(1509,572025879401398364),(1511,25233973289),(1515,1753173),(1529,1612358492500041766),(1543,1396185707433091110),(1545,117108861214744),(1557,531481934996930592),(1561,1720444884832018494),(1563,4685936901222000189488),(1570,74356833941526190629372053),(1578,1139539913710731452),(1584,1720444884832018526),(1585,1720497661725851751),(1586,7121289990348714803263),(1588,1053962173263708200),(1603,864794493823778964),(1604,106115490046100),(1615,106115490046116),(1625,138552693194777),(1626,16913170556),(1627,1062975419295498403),(1631,11274985512),(1632,14228455464),(1655,7379427294546869420060),(1657,4612235514761900949545),(1659,37783433363966486458794044),(1660,4612235514213554421796),(1662,37783433336941040001056809),(1664,38388006954238243303292976),(1667,1130538761300140230),(1684,37782990615083270971883568),(1693,1031430430157774996),(1699,1139536612759584937),(1703,139101174309027),(1704,1153060607526346940),(1710,120960709206212),(1715,13134969048988400803941),(1717,1612358492500041798),(1718,1031445275377049801),(1719,37783433323418694569132080),(1730,1139539913710534820),(1734,25233776681),(1751,70125113998062017867710609),(1752,138552827412505),(1753,11437553315291882373142),(1756,1603350193733672996),(1766,38388006954236044078710832),(1791,1878069772278399068),(1792,128657491853336),(1802,37783433323407697774977036),(1808,9335106465120168362038),(1809,103366643875988),(1812,1153060609606656188),(1835,999917329072046263),(1860,1736801),(1866,69827377463337),(1879,837769594772398143),(1881,125905155538984),(1897,206714964467753),(1902,92919806705688),(1918,4686036001307274739760),(1933,1657393389731905584),(1948,138554371817693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2459422 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc2039ce890015 0x8d4644890d0416 0x9d4039847d00ba 0xc6047800d0022) (w 0xc6c006820b00cd 0x62018c0310016 0xc406a800d0416 0x4404780950016)) (q (w 0x1a9c038400b8016 0x2b6c03d82a0801b 0x28a44f9833d0326 0x388a00cc82f07a2) (w 0xc616e83110242 0x17140f483d109ad 0x19e00588a5115a 0x2744478243049d))) (q (q (w 0x85c57440718d62 0x1fec40e883f1b72 0x1744005864d0c5a 0xb5c06640738022) (w 0x167a03dc31f0506 0x9f40d081a904c2 0x15c467c8efd1866 0x44543883f1452)) (q (w 0x23e00586ad0d86 0x1c5c29586470d01 0x63a04ac6c3172e 0x33dc2c581a904c2) (w 0x15c42e88cf91dfa 0x21143ff862d0c9a 0x2c3618011150e 0x27618f883a8133)))) (q (q (q (w 0x28443f280cb0319 0x27e4b9831f1a9e 0x59a058c41d0021 0x32600580110ae6) (w 0x1d8a01ec03d0021 0x1644021808b003e 0x1e54534815503e2 0x21e441c88311042)) (q (w 0x18b41388ed30982 0x96c00881a50026 0x2c0608860803f 0x22e26280928087) (w 0x22a058c0b10b8a 0x2c40cd82a30d1e 0x203a045c2dd063e 0x264c0898a11031a))) (q (q (w 0x353c16e84bb0116 0x954021831f0962 0x1bc411404381aa 0xc7c4818a1110aa) (w 0x1f5a037c2dd1a9e 0xf441c8033006e 0xce12d80111da6 0x241425d81531205)) (q (w 0x44005884d11fa 0x70a01bc0330962 0x2c4268037098a 0x137c17640378022) (w 0x142de8a0d03d2 0x24344d284bb07a2 0xcc01b897304de 0x44021884d0962))))) (q (q (q (q (w 0x13040bb40338016 0x198a01ec033006f 0x945638d5d1ace 0x29a401e80f10a22) (w 0x18b40bb86bf1062 0xcc00986a10022 0x2c060893d125a 0x238c16e809e804b)) (q (w 0x1cf401e80051076 0x10e0128033063e 0x1afc0df80191349 0x1b3c19e81770972) (w 0xf44cd8031124a 0x1a8402188f312e6 0x94019800b0026 0x5dc260806e8033))) (q (q (w 0x64019831f000e 0x143c0314007804a 0x119402889430146 0x4941f6817f04da) (w 0x12e404189a50d7a 0x13044cd8139025e 0x25cc486828302ee 0x640128033000e)) (q (w 0x1ec0a280ba800f 0x236404e873d05ae 0x1c47188f30042 0x1e01980250032) (w 0x5dc00cc4c107c1 0x1a840088033000e 0x9626180078016 0x27cc4be81d91269)))) (q (q (q (w 0x4c08d80108063 0x131c0bb40338016 0x22d2003c007004a 0xa6c0054025898e) (w 0x10e18780b6807b 0x2c028c0490285 0x10e02182e880c7 0x18c3ae84b9126a)) (q (w 0x1a84008862d0286 0xf400580070026 0xf42638142807b 0x9bc002403d8016) (w 0x5d2037c6e90976 0x4c3508dcd154a 0x1b0c543883f1452 0x1ee008800b000e))) (q (q (w 0x20fc04782951135 0x216c4508bd7150e 0x1c36180110982 0x14f4340408b8016) (w 0x1ec1c986471246 0x1a842df8095064a 0x1b0c543883f1452 0x1ee00580070022)) (q (w 0x15740e980b5093d 0xc440a3807b023a 0x226c192833d113a 0x4142e283d1012a) (w 0x2f5c514808b0b7e 0x44543883f0982 0x2c00386c30d42 0x12046ff407b85ba)))))) (q (q (q (q (q (w 0x92478d8d29103e 0x28a461983250726 0x18b4326857100e6 0x1c36180130022) (w 0x341c07f408b8016 0x9b4491826b0a7a 0xe4c43f8224811f 0x17141e88285011e)) (q (w 0xb742608bd7113a 0x72404585bf0392 0x1ec17d830f060a 0x1bc16582dd000e) (w 0x23a03dc00b000e 0x12841c98a211256 0xf2c2958325050a 0x30cc0e4891b052a))) (q (q (w 0xc140f98d6b18c2 0x27e451482fb061e 0x1bc36180730132 0xb740058011000e) (w 0x3192045c07b1156 0x17141e88095011e 0x7242df86a103e6 0x246c41782851452)) (q (w 0xbec187830515e2 0x22c0828903080a 0xb7403d89691156 0x4c003806f0d86) (w 0x330400580110c5a 0xc3c042407b807a 0x1d5c1308d01098a 0xf3c11685310f9a)))) (q (q (q (w 0x206c3558c611866 0x27e45148d6b17e6 0x18b4326857100e6 0x1b0c00986a10022) (w 0x1ce01e800b000e 0x229403383131825 0x1cc26289c50962 0xc28b406780f6)) (q (w 0x1c04c830f060a 0x24ec041407388fa 0x115c3d5408380ba 0x71c130878716de) (w 0x3e424a8db300d6 0x25413f88ed115a 0x2a8c19e82790192 0x28a43d489f30d42))) (q (q (w 0x21143ff83a3107e 0x1dfc019862d0026 0x1c3618a87108e 0x21642d80110016) (w 0x6ac1888c131c45 0x226c0428715113a 0xdbc45285bf020a 0xb74033808300e6)) (q (w 0x2002042c07b007a 0x11bc32c87470ade 0x12e42028105120a 0x20fc5148085001e) (w 0x1a84008862d150e 0x2c00386c30026 0x1ec16e806700e6 0x1c041830f007a))))) (q (q (q (q (w 0x19c01e82dd00f6 0x12e402188ea80cf 0x1c3508011098a 0x19c44c807b0016) (w 0x35bc130806a8087 0x232407c8453019e 0x9e429588ed0276 0xf643508aa3067a)) (q (w 0x28a43d489f30086 0x21143ff83a3107e 0x1dfc019862d0026 0x1c3618a87108e) (w 0x178a019c0110016 0x442b88d6b07ba 0x20fc4fc80070016 0x942033c8450ffe))) (q (q (w 0x84a035c043098e 0x209431c81990b0a 0x40c09c81d5069e 0x295c0198a650506) (w 0x3b7423785c50e2a 0x2a1c0338a0f10b6 0x131c0b58083061e 0x1c36180110986)) (q (w 0x10c1ec836f0016 0xa5c035803d05ba 0x1e2406e40338086 0x194422f87df0ec2) (w 0x108404380590aea 0x33cc67e8d010f22 0xc3c3aa84051c2a 0x1c36180130c5a)))) (q (q (q (w 0xcc426825b034a 0x2e9201ec0110016 0x4400580070026 0xaac4a983ee8027) (w 0x23c4062804d0142 0x76c0ee8393104a 0xb5c32d8207068e 0xf4400f82851136)) (q (w 0x2134452885b113a 0x9d400983050066 0x1c03780630392 0x12fc01e800b0022) (w 0x1bc00c88ab17ae 0x1c00586a10022 0x2f417640078066 0x13144e288a503d2))) (q (q (w 0x2c019884d0986 0x11f41f080070022 0x4400586a1000e 0xc448840078066) (w 0x32c58b400b91f2 0x11943c54011827e 0x4e1928225172e 0x6617782dd11b1)) (q (w 0x5e446389650101 0x1a00fc5bd02e6 0x8bc00340318b12 0x18201ec00f0067) (w 0x6c34e40438422 0x1c14281ef0552 0x18c41878ae88037 0x16cc0738668809b))))))) (q (q (q (q (q (q (w 0x1860cf838280b3 0x13ec1e182330c85 0x170c0d984a70b3a 0x18e003820900f2) (w 0x18202cc059000d 0x16742fa83d30786 0x1e42e181b300c6 0x17d44b14061800e)) (q (w 0x258a031c0070366 0x12c4456806300b2 0x209414482a680b3 0xb7402a81cf1826) (w 0x1e42e18afd0366 0x4040ae4055800e 0x2272031c0070a0e 0x49c0798063029a))) (q (q (w 0x17401581c90322 0x1c361847d04ea 0x20c43d48841009a 0x22642f88b5f105e) (w 0x16411788a500aa 0x16601e80071136 0x1c0d985f500a9 0x1741e0804280ab)) (q (w 0x227442083110036 0x18c45d081bd1062 0x226c00680551132 0x6e003820900f2) (w 0x6a021c631133d 0x15a00dc03d00b2 0x6cc030859d0512 0x1c03c85c315fa)))) (q (q (q (w 0x154052889880ab 0x50c44f885b001a 0x22d401e801b08fa 0x804014400d807a) (w 0x2844759401b8472 0x8464f80070042 0x17e4003402985ae 0x15e1de800680ab)) (q (w 0x1a02cc1b3000d 0x166c00340618b42 0x19e2cb800680c7 0x1a035c63d000d) (w 0x6dc003406f835e 0x1ee2ce800680e7 0x1a040c63b000d 0x256c003408396a6))) (q (q (w 0x21e62a8006810b 0x1a045cd47000d 0x7fc003408f9a76 0x2665318006812b) (w 0x1a04fcd6d000d 0x250400340a19b0a 0x29675980068147 0x1a058c133000d)) (q (w 0x14c00340238046 0x2d665b800680a7 0x1a05bc771000d 0x195c00340bb821a) (w 0x3062f98006817b 0x1a064c2c7000d 0x16cc00340cd8cd2 0x34e32a8006819f))))) (q (q (q (q (w 0x1a03cc079000d 0x170c00340d7894e 0x1a6034800681b7 0x1a06ec8af000d) (w 0x25dc00340e18256 0x31e063800681cb 0x1a01fc03f000d 0x111400340eb9186)) (q (w 0x3ce0d6800681df 0x1a07ac187000d 0x9c00340f982c2 0x3ee4e08006804f) (w 0x1a07ec9a3000d 0x1b400340ff8b72 0x4060ce800680db 0x1a03ac075000d))) (q (q (w 0x39c0034103827a 0x416088800681cf 0x1a083c2eb000d 0xae40034109853a) (w 0xc601881308217 0x1a086c1b5000d 0x34406c40078dea 0x3403480290bda)) (q (w 0x37c0fe86428053 0x3bc07c855b0216 0x283c24280ec80d3 0x76c16b800f1826) (w 0x1a42de820f08b6 0xa4107845b03b6 0x22d2014c00d0b7a 0xa40198069801e)))) (q (q (q (w 0x37c30786428053 0x39c07c855b0216 0x3c019c0ef019e 0x17bc03f889e81cf) (w 0x39c071889910b6 0xb64013407f88fa 0xcc03f80278b7a 0x1fc019806880ff)) (q (w 0x3fa006c00d0052 0x27144f8846f0cb2 0xce374800c8053 0xce019803d1141) (w 0x39406e8081082d 0xf6007851101de 0x1a600680290172 0xcc4ae80290079))) (q (q (w 0x42a014c0691142 0xa40638075007e 0xa0c05981368067 0x1e4019806b0102) (w 0x2282019c5bd018e 0xcc014800d01ce 0x204223400d8052 0x34a019c06b0053)) (q (w 0x1e406783d10ef2 0x33c038403d8b8a 0x16406b403f80f2 0x1c60068e8880d3) (w 0x26414480950749 0x1d616e8083011e 0x1bc119809700f5 0x1e406686b1007a)))))) (q (q (q (q (q (w 0x1e435d403d819e 0xf44086849e80ff 0x20610480790122 0x1d204ac2c100c9) (w 0x27cc607409784ea 0x2a4c0fc883f0376 0xb7403a891b071a 0x16407880050206)) (q (w 0x1a401f8bd680eb 0x1d425f82910167 0x16403c80db00f6 0x2cc47e4075801a) (w 0x3403a8903097e 0x79c25f803080eb 0xc603a800d1336 0x191c0f986b1001d))) (q (q (w 0x22ac03c825b1e36 0x2e8441b877f0bda 0x1a1203ac6a1001a 0x33c3ea40b3818a) (w 0x3447488ab00ea 0x1dcc00980b080eb 0x9d40e4800d050a 0x190c17a807900c6)) (q (w 0x1e4031807b0866 0x4e0e486a1001a 0xe9c05f82e305e9 0x1cc0f581bb0b5e) (w 0x191c009819b00de 0x1e543bf84e71e36 0x20e441b8bcb1452 0x2e842f6825b105e)))) (q (q (q (w 0x1a840068631197e 0x4e13a81c900ea 0x4c067800d0595 0xfc069401380ea) (w 0x12fc256892d126a 0x1d4009800d0002 0x24d201fc0710062 0x12fc256892d019a)) (q (w 0x4c01f806f0002 0xc4038800d00ea 0xfe74a88e88027 0x2894260837115e1) (w 0xfc27c8bc3108a 0x340188013061e 0x3401b899a8027 0x190a009c0710026))) (q (q (w 0xb740838daf012a 0x16403d84330472 0xc603480db00f2 0x21a4165808117ad) (w 0x10cc10486430466 0x36c03c805900f6 0x3401880f100d2 0x2f5a018c0710026)) (q (w 0x8e4002803d807a 0x8e400282cb001a 0xf40784063801a 0x1c4009803100c6) (w 0x12c146403d801a 0xa9403986848097 0x12e04c804b190e 0x18c078803d0595))))) (q (q (q (q (w 0x3403880130062 0x31c035805a8027 0xc7c07584a48063 0xf604d873d0062) (w 0x3c202dc0c701d1 0x4c374803d006e 0x20d2009c071001a 0x2fc06288250982)) (q (w 0xb5c13a82a50132 0x311201bc283001a 0x9c05b82d90182 0x9e14185bd03aa) (w 0x4c006803700a1 0x101c02382f4806f 0x17c11c80f7014a 0x2641c98073017e))) (q (q (w 0x83c64f8c890152 0x3416b8275003e 0x4c0138108803f 0x21043bf8134807b) (w 0x20e4418883713c6 0x130407188a11742 0x330465a80f1007a 0x4c0138037003e)) (q (w 0x1fc475401f801a 0x1fc464484af015e 0x3e401380211132 0x33c36185bd03c2) (w 0x28a43508bcf05ae 0x2f0c4228a25107e 0x34013803f09f2 0xc3c01f82cb061e)))) (q (q (q (w 0x3465a8027001a 0x9c00680010212 0x1fc40558c888003 0x1cc64f40378042) (w 0xb2a010c021006e 0xbd42948f39017a 0x474002816500ca 0x84038801b0472)) (q (w 0x116c16781dd03b6 0x16f400682d7041e 0x600080270506 0xc3c26080e3133d) (w 0x17b407884f90c62 0x400680271982 0x3465a8013003e 0x16f426080a68003))) (q (q (w 0x4080800d01e2 0x2fc15240018026 0x11cc07a400d8512 0x17413a80a28027) (w 0x1a6403d401b9d12 0x15402c80970106 0xac02e80c8803f 0x330413a801e8043)) (q (w 0x34052401f8042 0x7c13a82d7193e 0xb40fd8358803f 0x8e400284c1113a) (w 0x2a4c33686470c9a 0x20c441b88410efe 0x845d0863104b6 0x400f85dd0d46)))))))) (q (q (q (q (q (q (w 0x6e00d8021196a 0x363200fc05901c1 0x13d42628899087a 0x3fc0618007003e) (w 0x6c000846f0a8a 0x2032003c0d51d12 0x9e00081f503de 0x1a4434c8931054d)) (q (w 0x164079801f0d16 0x1e00389c48057 0xbc41798b9b029d 0xa1418881ef0422) (w 0x541608320805b 0xb4c04881fb07f2 0x11bc08280e50472 0x42eb84b2806f))) (q (q (w 0x1c04f84e7006e 0xae16e802a807b 0x401580031131 0x6c18781d68007) (w 0x78a001c0010006 0x66418e82410452 0xfe00086110c16 0x11e1f7840d0ad9)) (q (w 0xfc0238461002d 0x11cc05d80cb016a 0x4434b869b0d26 0x15c07d8b850192) (w 0x4611c802b01ca 0x4418784e70085 0xac01185cf0006 0x6c01e87af00ee)))) (q (q (q (w 0x342001c001000e 0x6c008c0010bae 0x6e0e0801a8047 0x1400d88310ce1) (w 0x8c00080070472 0xbc41040038006 0x1bc05a861f0cda 0x96c06580c31056)) (q (w 0x19342eb82c500da 0xc02b802b11e6 0xc45a8cb30002 0x22d401b8db0800b) (w 0x32cc00380050006 0x3882001c003116a 0x428d8509003a 0x21c0358e00800b))) (q (q (w 0x104a003c0c70e1a 0x1406180a100de 0x11bc04f80ff0a8a 0x432689c500ae) (w 0x2642628c12800b 0xac00282d70ea6 0x167448003063e 0x5c01d802d16f5)) (q (w 0xac6a88e2118d2 0x31c71480a915ea 0xc18f820b01d6 0x160028e890002) (w 0x1cf4122809d0005 0xe00180050172 0x1600782cb1155 0x1200bca2918c5))))) (q (q (q (q (w 0x40208a0f05a6 0x299c0068cee8037 0x9d400182dd011e 0x76001800e801b) (w 0x36001800d11c5 0xa5c04780b30105 0x400682750516 0xc3c0c0400d8032)) (q (w 0x299400085d70d86 0x2992006c00d0006 0x4006800304a6 0x25ac0be808a801b) (w 0xc020897311c6 0x131c04940198002 0x22c14b40238d1e 0x12c400c80250046))) (q (q (w 0x660008253001a 0xc00c800f02ed 0x360018a65001a 0x6c00cc00313e1) (w 0x12006c00d0006 0x8e006800301b2 0x1441f80171cad 0xc020804d141e)) (q (w 0x401186c3001a 0xe00180190036 0xc00c801d02ed 0xbfa006c29b0007) (w 0x17405b800b050a 0xbfa005c00300b2 0x2c417401780ba 0x1242628af10042)))) (q (q (q (w 0xc00085d70286 0x26bc61b89248017 0xaa475782fb0112 0x97c02e8017016e) (w 0x16400580090632 0xc00081430d52 0x175c32687488017 0x19c24840198002)) (q (w 0x9dc154870d0026 0x12404480c700ba 0x23e41418019127a 0xc46e825b04a6) (w 0x8400740138002 0x2c0098009001a 0x1d2a005c0030286 0xc0638117038a))) (q (q (w 0xcc0728a54801b 0x13140248003001a 0x2c0a18011127a 0x175c615400d8006) (w 0x2c00681630612 0xc00086a90286 0x3614280168017 0x16a008c00310c1)) (q (w 0x340244013949a 0x20c44208a931222 0x164009893d0d7e 0x175c351889f0016) (w 0x3600180010022 0x8341498045004d 0xa140f782df03ea 0x2444274804b0c8e)))))) (q (q (q (q (w 0x1dfc12d8a931e36 0x2e8441888371082 0x3446e8013127a 0x442eb86a30016) (w 0x542006c0010006 0x4e001800b149a 0x10449682d307b5 0x2b1a00bc0010006)) (q (w 0x267c2738017013e 0x4c49e830f0c62 0x175c351889f0016 0x4001800d0022) (w 0x36001889f0092 0x4602b805500c1 0x34009c47d023d 0x4262885b1142))) (q (q (w 0x22403e8006802f 0x131400b88b504ee 0x21c4046400780ba 0x3f434b803501be) (w 0x15c00f80f30022 0x258c02c80c7001a 0x462628017116a 0xc2400880391131)) (q (w 0x340038169098a 0x8400d40078002 0x47a008c0070016 0x3c029886311be) (w 0x58c18c847d0072 0x400680110612 0x540cf80848023 0x7ec23782d3020a)))) (q (q (q (w 0x45a00ac00d0016 0x31c05680310052 0x12e40728015134a 0x2c18c8011001e) (w 0x3e0018007001a 0x5dc42d88a10025 0x4006800f000e 0x1594027889c800f)) (q (w 0x55c27386c90efe 0x2a0c4cf89d1106e 0x175c12f86310ce2 0x2f5c04880050d46) (w 0x2b340bb800b01e2 0x1c0048e890172 0x18001001a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h22 h28 h44 h56 h58 h60 h64 h76 h90 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,(R u37 Z1880 37),Z2700⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3923,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1254 57),(R u44 Z2128 44),(R u57 Z2926 57)⟩,⟨⟨Z631,Z4040,Z631,Z631⟩,Z1504,Z2355,Z3199⟩,⟨⟨(R Z805 u76 76),Z4119,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1634,(R u121 Z2525 121),Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u37 Z1909 37),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z370 71),(R Z3946 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1331 90),(R Z2218 u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z694,Z4059,Z694,Z694⟩,(R u90 Z1545 90),Z2375,Z3241⟩,⟨⟨(R u22 Z871 22),Z4141,(R u22 Z871 22),(R u22 Z871 22)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),(R u37 (R u7 Z1962 7) 37),(R (R Z2802 u86 86) u120 120)⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,Z1374,(R u60 (R u44 Z2239 44) 60),Z3105⟩,⟨⟨Z728,Z4080,Z728,Z728⟩,Z1569,Z2420,(R (R Z3312 u120 120) u124 124)⟩,⟨Z926,Z1754,Z2639,Z3632⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3898,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u56 (R u22 Z1198 22) 56),Z2048,(R u56 Z2862 56)⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,Z1447,(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨Z768,Z4101,Z768,Z768⟩,Z1595,Z2477,Z3353⟩,⟨Z966,Z1831,(R u60 (R u56 Z2658 56) 60),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,(R u101 Z1891 101),Z2722⟩,⟨⟨(R u7 Z339 7),Z3927,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2161,(R u121 Z2935 121)⟩,⟨⟨(R Z647 u69 69),Z4044,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u22 Z1514 22),Z2361,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z840 65),Z4123,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1639,Z2541,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1141 7),Z1931,(R u56 Z2764 56)⟩,⟨⟨Z410,(R Z3950 u76 76),Z410,Z410⟩,(R (R u90 Z1339 90) u122 122),Z2222,(R u57 Z3010 57)⟩,⟨⟨Z702,Z4065,Z702,Z702⟩,Z1555,Z2380,Z3257⟩,⟨⟨(R u22 Z883 22),Z4147,(R u22 Z883 22),(R u22 Z883 22)⟩,(R u101 (R u65 Z1703 65) 101),Z2616,Z3589⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,Z1182,(R u101 (R u71 Z1988 71) 101),(R u56 Z2807 56)⟩,⟨⟨(R u90 Z485 90),Z3970,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1384,Z2276,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z740 71),Z4085,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1581,Z2434,Z3318⟩,⟨Z943,Z1761,Z2644,Z3644⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3906,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u56 Z1202 56),Z2064,(R u56 Z2872 56)⟩,⟨⟨(R Z541 u76 76),Z3990,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1475,Z2332,Z3158⟩,⟨⟨Z774,Z4105,Z774,Z774⟩,Z1603,Z2485,Z3385⟩,⟨Z977,Z1847,(R u60 Z2662 60),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1072 u69 69) u86 86),(R u101 Z1898 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z343 7),Z3936,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1279 121),(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z656,Z4050,Z656,Z656⟩,(R u90 Z1527 90),Z2367,Z3211⟩,⟨⟨(R u65 Z849 65),Z4131,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1652,(R Z2567 u58 58),Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1149 7),(R u101 Z1936 101),(R u56 (R u22 Z2768 22) 56)⟩,⟨⟨(R u65 Z424 65),(R Z3954 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1362 u28 28),(R u60 (R u44 Z2229 44) 60),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z707 7),Z4069,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1559,Z2392,Z3261⟩,⟨⟨(R u90 Z904 90),Z4153,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1729,Z2623,Z3613⟩⟩,⟨⟨⟨Z186,Z3882,Z186,Z186⟩,Z1187,Z2011,(R u56 Z2815 56)⟩,⟨⟨Z494,Z3974,Z494,Z494⟩,Z1391,(R u37 Z2285 37),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z748 71),Z4089,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1585,Z2450,Z3324⟩,⟨Z948,Z1799,(R u56 Z2648 56),Z3663⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3910,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1231 u86 86) u120 120),(R u121 Z2096 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z567 u28 28),Z3994,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1495,Z2341,(R Z3183 u58 58)⟩,⟨⟨Z780,Z4109,Z780,Z780⟩,Z1608,(R u57 Z2490 57),Z3401⟩,⟨(R Z996 u28 28),Z1867,(R u60 Z2667 60),Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1094 22),Z1905,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z366 71),(R Z3940 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1322 90),Z2196,(R u121 Z2943 121)⟩,⟨⟨Z681,Z4055,Z681,Z681⟩,(R u90 Z1533 90),Z2371,(R Z3234 u64 64)⟩,⟨⟨Z859,Z4135,Z859,Z859⟩,Z1656,(R Z2588 u122 122),Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u101 Z1940 101),(R u22 Z2773 22)⟩,⟨⟨Z440,Z3960,Z440,Z440⟩,(R Z1366 u28 28),(R u60 (R u44 Z2233 44) 60),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z716 7),Z4073,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1564,Z2411,Z3294⟩,⟨⟨(R Z913 u86 86),Z4161,(R Z913 u86 86),(R Z913 u86 86)⟩,Z1750,Z2630,Z3617⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3886,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u22 Z1194 22),(R u56 Z2028 56),Z2850⟩,⟨⟨Z509,Z3982,Z509,Z509⟩,(R u90 Z1422 90),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨Z759,Z4093,Z759,Z759⟩,Z1590,Z2465,Z3335⟩,⟨Z956,Z1818,(R u56 Z2654 56),Z3670⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3919,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1248 57),(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,Z1499,Z2348,Z3188⟩,⟨⟨Z798,Z4115,Z798,Z798⟩,(R (R Z1629 u28 28) u64 64),(R u57 Z2503 57),Z3449⟩,⟨Z1018,(R u37 Z1873 37),Z2689,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3783,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u22 Z1025 22),(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37)⟩,⟨⟨Z334,Z3924,Z334,Z334⟩,(R u121 (R u90 Z1265 90) 121),(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z635,Z4041,Z635,Z635⟩,(R u22 Z1508 22),Z2356,Z3200⟩,⟨⟨(R Z806 u76 76),Z4120,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1635,(R u121 Z2529 121),Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1135 7),(R u37 Z1910 37),(R u56 Z2755 56)⟩,⟨⟨Z386,(R Z3947 u76 76),Z386,Z386⟩,(R (R u90 Z1336 90) u122 122),(R Z2219 u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z699,Z4060,Z699,Z699⟩,(R Z1550 u86 86),Z2376,Z3246⟩,⟨⟨(R u22 Z876 22),Z4142,(R u22 Z876 22),(R u22 Z876 22)⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3575⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),(R (R Z2803 u86 86) u120 120)⟩,⟨⟨(R u90 Z476 90),Z3967,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1375,(R u60 (R u44 Z2240 44) 60),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z733 71),Z4082,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1571,Z2427,(R (R Z3315 u120 120) u124 124)⟩,⟨Z935,Z1755,Z2641,Z3633⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z3899,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1199,Z2050,(R u56 Z2863 56)⟩,⟨⟨Z535,Z3987,Z535,Z535⟩,Z1461,(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨⟨Z770,Z4102,Z770,Z770⟩,Z1597,(R Z2482 u108 108),Z3359⟩,⟨Z968,(R u44 Z1833 44),(R u56 Z2659 56),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1064,(R u101 Z1892 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z340 7),Z3928,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1274 121),(R (R Z2164 u108 108) u122 122),(R u121 Z2936 121)⟩,⟨⟨(R Z649 u69 69),Z4045,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u22 Z1515 22),Z2362,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z843 65),Z4128,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1646,(R Z2562 u58 58),Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1145 7),(R u101 Z1932 101),(R u56 Z2765 56)⟩,⟨⟨(R u65 Z415 65),(R Z3951 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u90 Z1340 90) u122 122),(R u44 Z2225 44),(R u57 Z3011 57)⟩,⟨⟨Z703,Z4066,Z703,Z703⟩,Z1556,Z2382,Z3258⟩,⟨⟨(R u90 Z892 90),Z4148,(R u90 Z892 90),(R u90 Z892 90)⟩,(R u101 (R u65 Z1704 65) 101),Z2618,Z3591⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,(R u22 Z1183 22),(R u101 (R u71 Z1997 71) 101),(R u56 Z2808 56)⟩,⟨⟨(R u90 Z486 90),Z3971,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1388,(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z742 71),Z4086,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1582,Z2435,Z3319⟩,⟨Z944,Z1765,Z2645,Z3645⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3907,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1213,(R u57 Z2074 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z544 u76 76),Z3991,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1477,Z2333,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z775,Z4106,Z775,Z775⟩,Z1604,(R Z2486 u108 108),Z3386⟩,⟨(R Z992 u28 28),Z1848,(R u60 (R u56 Z2664 56) 60),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1073 u69 69) u86 86),(R u101 Z1899 101),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z344 7),Z3937,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1280 121),(R (R Z2169 u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨Z675,Z4052,Z675,Z675⟩,Z1529,Z2368,Z3225⟩,⟨⟨(R u65 Z853 65),Z4132,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1653,Z2577,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1158 71),(R u101 Z1937 101),(R u56 (R u22 Z2769 22) 56)⟩,⟨⟨(R u65 Z427 65),(R Z3955 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1363 u28 28),(R u44 Z2230 44),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z710 7),Z4070,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1560,Z2398,Z3262⟩,⟨⟨(R u90 Z905 90),Z4156,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1732,Z2624,Z3614⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3883,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u56 Z1189 56),(R u56 Z2023 56),Z2832⟩,⟨⟨Z496,Z3975,Z496,Z496⟩,Z1392,(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z749 71),Z4090,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1586,(R Z2459 u64 64),Z3326⟩,⟨Z950,Z1813,(R u60 Z2649 60),Z3665⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3914,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1232 u86 86) u120 120),(R u121 Z2100 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z599,Z3997,Z599,Z599⟩,Z1496,Z2343,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z787,Z4112,Z787,Z787⟩,Z1614,(R u57 Z2493 57),Z3427⟩,⟨Z997,(R Z1868 u108 108),Z2676,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R u22 Z1097 22),(R u37 Z1906 37),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z367 71),(R Z3943 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1325 90),Z2207,(R u121 Z2944 121)⟩,⟨⟨Z683,Z4056,Z683,Z683⟩,Z1536,Z2372,(R Z3235 u64 64)⟩,⟨⟨Z864,Z4138,Z864,Z864⟩,Z1657,(R Z2589 u122 122),Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),(R u101 Z1941 101),Z2784⟩,⟨⟨Z444,Z3963,Z444,Z444⟩,Z1367,(R u60 (R u44 Z2235 44) 60),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z720 7),Z4074,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1565,Z2414,Z3300⟩,⟨⟨Z917,Z4167,Z917,Z917⟩,Z1751,Z2632,Z3618⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z3895 u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,(R u56 (R u22 Z1195 22) 56),(R u56 Z2030 56),(R Z2853 u120 120)⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,Z1425,(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨Z761,Z4094,Z761,Z761⟩,Z1591,Z2470,Z3339⟩,⟨Z958,Z1819,(R u60 Z2655 60),Z3677⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3920,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1250 57),Z2112,(R u57 Z2922 57)⟩,⟨⟨(R Z621 u5 5),Z4037,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1500,Z2349,Z3192⟩,⟨⟨Z799,Z4116,Z799,Z799⟩,(R Z1630 u64 64),(R u121 Z2516 121),Z3452⟩,⟨Z1020,(R u37 Z1875 37),(R (R Z2695 u120 120) u124 124),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1028 22),(R u101 Z1889 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z337 7),Z3925,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2150,(R u57 Z2928 57)⟩,⟨⟨Z644,Z4042,Z644,Z644⟩,(R u22 Z1509 22),Z2358,Z3204⟩,⟨⟨Z811,Z4121,Z811,Z811⟩,Z1636,(R u121 Z2532 121),Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1137 7),(R u37 Z1912 37),(R u56 (R u22 Z2757 22) 56)⟩,⟨⟨Z387,(R Z3948 u76 76),Z387,Z387⟩,(R (R u90 Z1337 90) u122 122),(R Z2220 u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z700,Z4063,Z700,Z700⟩,Z1553,Z2377,Z3247⟩,⟨⟨(R u22 Z877 22),Z4145,(R u22 Z877 22),(R u22 Z877 22)⟩,(R u101 (R u65 Z1692 65) 101),Z2601,Z3577⟩⟩,⟨⟨⟨Z155,Z3876,Z155,Z155⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),(R (R Z2805 u86 86) u120 120)⟩,⟨⟨(R u90 Z483 90),Z3968,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1379,(R u60 (R u44 Z2242 44) 60),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z736 71),Z4083,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1572,Z2430,(R (R Z3316 u120 120) u124 124)⟩,⟨Z938,Z1758,Z2642,Z3635⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3900,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u56 Z1200 56),Z2055,(R u56 Z2865 56)⟩,⟨⟨Z538,Z3988,Z538,Z538⟩,Z1469,Z2325,(R u121 Z3150 121)⟩,⟨⟨Z771,Z4103,Z771,Z771⟩,Z1598,(R Z2483 u108 108),Z3382⟩,⟨Z969,(R u44 Z1836 44),(R u56 Z2660 56),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1067,(R u101 Z1895 101),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z341 7),Z3929,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1276 121),(R (R Z2166 u108 108) u122 122),(R u121 Z2937 121)⟩,⟨⟨(R Z651 u69 69),Z4048,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1516,Z2365,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z845 65),Z4129,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1647,(R Z2563 u58 58),Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1146 7),(R u101 Z1933 101),(R u56 (R u22 Z2766 22) 56)⟩,⟨⟨(R u65 Z418 65),(R Z3952 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1341,(R u60 (R u44 Z2226 44) 60),(R u57 Z3012 57)⟩,⟨⟨Z704,Z4067,Z704,Z704⟩,Z1557,Z2385,Z3259⟩,⟨⟨Z894,Z4151,Z894,Z894⟩,Z1712,Z2619,Z3593⟩⟩,⟨⟨⟨Z180,Z3880,Z180,Z180⟩,(R u22 Z1184 22),(R u101 (R u71 Z1999 71) 101),(R u56 Z2811 56)⟩,⟨⟨(R Z488 u76 76),Z3972,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1389,(R u37 Z2281 37),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z745 71),Z4087,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1583,(R u44 Z2442 44),Z3321⟩,⟨Z945,Z1773,Z2646,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3908,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1225,(R u57 Z2083 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u44 Z553 44),Z3992,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1485,Z2335,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z777,Z4107,Z777,Z777⟩,Z1605,(R Z2487 u108 108),Z3388⟩,⟨Z993,(R Z1865 u108 108),(R u60 (R u56 Z2665 56) 60),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1080 22),(R u101 Z1901 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z362 71),Z3938,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 Z1319 90),(R u44 Z2177 44),(R u121 Z2941 121)⟩,⟨⟨Z676,Z4053,Z676,Z676⟩,Z1530,Z2369,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z854 65),Z4133,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1654,Z2580,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),(R u101 Z1938 101),(R u22 Z2771 22)⟩,⟨⟨(R u65 Z431 65),(R Z3958 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1364 u28 28),(R u60 (R u44 Z2231 44) 60),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z713 7),Z4071,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1562,Z2404,Z3263⟩,⟨⟨Z906,Z4157,Z906,Z906⟩,Z1734,Z2626,Z3615⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3884,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u56 Z1191 56),(R u56 Z2025 56),Z2843⟩,⟨⟨Z499,Z3978,Z499,Z499⟩,Z1393,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z751 71),Z4091,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1588,Z2463,Z3327⟩,⟨Z952,Z1814,Z2651,Z3666⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3916,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1234 u86 86) u120 120),(R u121 Z2102 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z602,Z3998,Z602,Z602⟩,Z1497,Z2345,Z3186⟩,⟨⟨Z788,Z4113,Z788,Z788⟩,(R Z1627 u28 28),(R u57 Z2497 57),Z3428⟩,⟨Z999,(R Z1869 u108 108),Z2677,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1098 22),(R u37 Z1907 37),Z2748⟩,⟨⟨(R u71 Z368 71),(R Z3944 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1326 90),Z2211,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z685,Z4057,Z685,Z685⟩,(R u90 Z1538 90),Z2373,(R Z3236 u64 64)⟩,⟨⟨(R u22 Z865 22),Z4139,(R u22 Z865 22),(R u22 Z865 22)⟩,Z1658,(R Z2591 u122 122),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z1957,Z2796⟩,⟨⟨Z453,Z3964,Z453,Z453⟩,Z1372,(R u44 Z2236 44),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z723 7),Z4077,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1566,Z2415,Z3306⟩,⟨Z919,Z1752,Z2633,Z3619⟩⟩,⟨⟨⟨Z288,(R Z3896 u76 76),Z288,Z288⟩,(R u22 Z1196 22),(R u56 Z2031 56),(R Z2855 u120 120)⟩,⟨⟨Z515,Z3984,Z515,Z515⟩,(R u90 Z1431 90),(R u101 Z2313 101),(R u121 Z3142 121)⟩,⟨⟨Z764,Z4099,Z764,Z764⟩,Z1592,Z2471,Z3341⟩,⟨Z961,(R u44 Z1820 44),(R u60 Z2656 60),Z3689⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3921,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1251 57),Z2117,(R u57 Z2923 57)⟩,⟨⟨Z626,Z4038,Z626,Z626⟩,(R u22 Z1502 22),Z2351,Z3193⟩,⟨⟨Z800,Z4117,Z800,Z800⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2519 121),Z3458⟩,⟨Z1021,(R u37 Z1876 37),(R (R Z2698 u120 120) u124 124),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z1032 22),(R u101 Z1890 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z338 7),Z3926,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2152,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z646 u69 69),Z4043,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1510,Z2359,(R Z3205 u122 122)⟩,⟨⟨(R u1 Z823 1),Z4122,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1638,Z2537,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),(R u37 Z1913 37),(R u22 Z2762 22)⟩,⟨⟨(R u1 Z398 1),(R Z3949 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u90 Z1338 90) u122 122),(R Z2221 u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z701,Z4064,Z701,Z701⟩,Z1554,Z2379,Z3252⟩,⟨⟨Z880,Z4146,Z880,Z880⟩,(R u101 (R u65 Z1698 65) 101),Z2615,Z3579⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,Z1177,(R u37 (R u7 Z1974 7) 37),Z2806⟩,⟨⟨Z484,Z3969,Z484,Z484⟩,Z1381,(R u60 (R u44 Z2243 44) 60),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z739 71),Z4084,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1580,Z2432,Z3317⟩,⟨Z940,Z1760,Z2643,Z3639⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3905,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u56 Z1201 56),(R Z2060 u120 120),(R u56 Z2866 56)⟩,⟨⟨(R Z540 u76 76),Z3989,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1470,Z2329,Z3155⟩,⟨⟨Z772,Z4104,Z772,Z772⟩,Z1600,(R Z2484 u108 108),Z3384⟩,⟨Z970,Z1845,(R u60 Z2661 60),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1070 u69 69) u86 86),(R u101 Z1896 101),(R u101 Z2734 101)⟩,⟨⟨(R u7 Z342 7),Z3930,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1277 121),(R (R Z2167 u108 108) u122 122),(R u121 Z2938 121)⟩,⟨⟨Z652,Z4049,Z652,Z652⟩,(R u22 Z1520 22),Z2366,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z847 65),Z4130,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1651,(R Z2565 u58 58),Z3508⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1148 7),(R u101 Z1934 101),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z422 65),(R Z3953 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1352,(R u44 Z2227 44),(R u57 Z3014 57)⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,Z1558,Z2388,Z3260⟩,⟨⟨(R u90 Z899 90),Z4152,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1726,Z2621,Z3596⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,(R u56 (R u22 Z1186 22) 56),(R u101 (R u71 Z2000 71) 101),(R u56 Z2813 56)⟩,⟨⟨Z493,Z3973,Z493,Z493⟩,Z1390,(R u37 Z2284 37),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z746 71),Z4088,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1584,(R u44 Z2446 44),Z3322⟩,⟨Z947,Z1787,Z2647,Z3661⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3909,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1230 u86 86) u120 120),(R u121 Z2093 121),(R u56 Z2882 56)⟩,⟨⟨(R u44 Z564 44),Z3993,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1494,Z2339,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z778,Z4108,Z778,Z778⟩,Z1606,Z2488,Z3390⟩,⟨(R Z995 u28 28),(R Z1866 u108 108),(R u56 Z2666 56),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1087 22),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z365 71),(R Z3939 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1320 90),(R u44 Z2179 44),(R u121 Z2942 121)⟩,⟨⟨Z678,Z4054,Z678,Z678⟩,(R u90 Z1532 90),Z2370,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z856 65),Z4134,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1655,Z2586,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R u101 Z1939 101),(R u22 Z2772 22)⟩,⟨⟨Z436,(R Z3959 u76 76),Z436,Z436⟩,(R Z1365 u28 28),(R u44 Z2232 44),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z714 7),Z4072,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1563,Z2409,Z3293⟩,⟨⟨(R u90 Z910 90),Z4160,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1749,Z2627,Z3616⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3885,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u22 Z1193 22),(R u56 Z2027 56),Z2845⟩,⟨⟨Z503,Z3979,Z503,Z503⟩,(R u90 Z1421 90),(R u101 Z2307 101),(R u121 Z3136 121)⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,Z1589,Z2464,Z3328⟩,⟨Z954,Z1817,(R u60 (R u56 Z2652 56) 60),Z3668⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3918,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨⟨Z605,Z4034,Z605,Z605⟩,Z1498,Z2346,Z3187⟩,⟨⟨Z794,Z4114,Z794,Z794⟩,(R (R Z1628 u28 28) u64 64),(R u57 Z2499 57),Z3439⟩,⟨Z1017,(R Z1870 u108 108),Z2683,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1102 22),(R u37 Z1908 37),Z2753⟩,⟨⟨(R u71 Z369 71),(R Z3945 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u90 Z1328 90),(R Z2217 u108 108),Z2999⟩,⟨⟨Z688,Z4058,Z688,Z688⟩,(R u90 Z1539 90),Z2374,Z3239⟩,⟨⟨Z868,Z4140,Z868,Z868⟩,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z1958,(R (R Z2801 u86 86) u120 120)⟩,⟨⟨(R u90 Z472 90),Z3965,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1373,(R u60 (R u44 Z2237 44) 60),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4078,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1568,Z2418,(R (R Z3311 u120 120) u124 124)⟩,⟨Z922,Z1753,Z2636,Z3620⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z3897,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R u56 (R u22 Z1197 22) 56),Z2033,(R Z2856 u120 120)⟩,⟨⟨Z519,Z3985,Z519,Z519⟩,(R (R Z1445 u76 76) u124 124),(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨⟨Z765,Z4100,Z765,Z765⟩,Z1594,Z2475,Z3352⟩,⟨Z964,(R u44 Z1829 44),Z2657,Z3691⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3922,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1253 57),(R u44 Z2119 44),(R u57 Z2925 57)⟩,⟨⟨Z628,Z4039,Z628,Z628⟩,Z1503,Z2354,Z3198⟩,⟨⟨Z804,Z4118,Z804,Z804⟩,(R (R Z1632 u28 28) u64 64),(R u121 Z2523 121),Z3463⟩,⟨Z1022,(R u37 Z1879 37),(R (R Z2699 u120 120) u124 124),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
