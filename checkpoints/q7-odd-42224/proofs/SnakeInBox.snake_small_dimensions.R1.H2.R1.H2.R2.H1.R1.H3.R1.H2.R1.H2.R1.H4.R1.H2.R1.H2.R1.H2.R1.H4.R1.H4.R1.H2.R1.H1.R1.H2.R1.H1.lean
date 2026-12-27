import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (lf 774711505958748292) (lf 44535120453641) (lf 68726792233005)) (node (node (lf 1433745) (lf 131951865233436) (lf 1433745) (lf 1433745)) (lf 8707709976289488486540) (lf 679955) (lf 679987)) (node (lf 31338296188949) (lf 3422855189) (lf 53332555702301) (lf 17248821441)) (node (lf 14966579351) (lf 35738356244511) (lf 59930162520101) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 89464347826477860678582308) (lf 8560262142083443753096) (lf 139104127590573)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 120960574849172) (lf 140753059381432)) (node (lf 10404368998033204142098) (lf 12953526425) (lf 123709890928797) (lf 3514795)) (node (lf 53330676293649) (lf 35738356228129) (lf 1612349146718289958) (lf 3522875))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034107016) (lf 14027432077) (lf 1974385)) (node (node (lf 1677893651) (lf 125356808634426) (lf 1677893651) (lf 1677893651)) (lf 62126769446957) (lf 53332287234073) (lf 114852675792886373586534460)) (node (lf 88521223397517) (lf 35738222026797) (lf 6510338079) (lf 3457297)) (node (lf 123708011454609) (lf 9445602264933595545776) (lf 132506789388457) (lf 3457353))) (node (node (node (lf 900812294652559497) (lf 92369177608216) (lf 900812294652559497) (lf 900812294652559497)) (lf 1053937981860438178) (lf 12396644407632368042000) (lf 132506789224625)) (node (node (lf 117108257235077) (lf 138552693194836) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 104576584825608357357961242) (lf 8658067553)) (node (lf 2214846491) (lf 106115557187741) (lf 141302345490641) (lf 3326235)) (node (lf 3020234789) (lf 117111747322053) (lf 16040943787) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (lf 1026915284316102788) (lf 99135164195684672269221896) (lf 139104396091627)) (node (node (lf 2214731785) (lf 102265856147496) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 102762974726248130400632900) (lf 1024117)) (node (lf 84628054252200188107194376) (lf 11363716799950966112292) (lf 68725718556701) (lf 3187075)) (node (lf 35736342749213) (lf 4228341807) (lf 107598678076773038304280612) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 1925339) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 138550008840236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 1540279456575832086) (lf 8389615675)) (node (lf 102814874558611) (lf 94905178124558541550665770) (lf 139103053717709) (lf 3211529)) (node (lf 106113677910173) (lf 70922862469153) (lf 7584161893) (lf 3375425))) (node (node (node (lf 9740205152083120300036) (lf 3441021) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 58827831877675) (lf 15906611405) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 123158187999296) (lf 46731190542357) (lf 46731190542357)) (lf 62125695639569) (lf 14564368585) (lf 140754468700348)) (node (lf 121506572230805) (lf 8389107771) (lf 14967062686) (lf 3211543)) (node (lf 1335331) (lf 9445602263833815416992) (lf 16175145161) (lf 3244363))) (node (node (node (lf 24740957888517) (lf 125354526933016) (lf 24740957888517) (lf 24740957888517)) (lf 90671650296583557193433100) (lf 132505178579089) (lf 9445818464107209818288)) (node (node (lf 954848893111279748) (lf 131956697071716) (lf 954848893111279748) (lf 954848893111279748)) (lf 132504104607913) (lf 122060556427418) (lf 8657838145)) (node (lf 2080595991) (lf 139100906021021) (lf 9445746397716005191888) (lf 3178785)) (node (lf 55528088969221) (lf 125907571875973) (lf 68727060930667) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (lf 1324083581899038754) (lf 99135754527527676485861384) (lf 139104127639725)) (node (node (lf 5436088337) (lf 123156577386536) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 102762974726246480931749908) (lf 2105577)) (node (lf 7969714099905612644488) (lf 11363716799950965997588) (lf 123709890978005) (lf 3260675)) (node (lf 35736342732825) (lf 106115691405471) (lf 107598678076773038304034852) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 7315529805) (lf 7584210991)) (node (node (lf 1812127763) (lf 1736788) (lf 1812127763) (lf 1812127763)) (lf 62125695688749) (lf 5973385289) (lf 8255266875)) (node (lf 981886983952621714) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3195149)) (node (lf 88521223381137) (lf 96718788228421268019740704) (lf 7584161833) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 53331750395977) (lf 111225898279995991998988336)) (node (node (lf 5704491029) (lf 116561655005256) (lf 5704491029) (lf 5704491029)) (lf 97318524526761) (lf 15101272217) (lf 7449862207)) (node (lf 121506840682637) (lf 8389140541) (lf 106390194929471084095537232) (lf 3408153)) (node (lf 11208532131) (lf 55531042054213) (lf 1080992018976014504) (lf 3178833))) (node (node (node (lf 86321394720901) (lf 94568469331996) (lf 86321394720901) (lf 86321394720901)) (lf 103915728511147) (lf 132506252353681) (lf 958563)) (node (lf 2080579607) (lf 8855234388183685070992) (lf 53332555816989) (lf 70926084087873)) (node (lf 10805829787) (lf 139100905906333) (lf 9445746397715736690848) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 954875284611965060) (lf 68727060930661) (lf 3318163)))) (node (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 128107132035209) (lf 139104396091597)) (node (node (lf 10805715085) (lf 1409068) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 120960776315076) (lf 1908921)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 121510733455517) (lf 3350935)) (node (lf 53330676293661) (lf 35738356260921) (lf 127558718357668) (lf 3522869))) (node (node (node (lf 40133852209157) (lf 3506547) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123428) (lf 7315628109) (lf 132507192090799)) (node (node (lf 10403111059) (lf 2064508) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 5973286937) (lf 114852675792889672658419772)) (node (lf 85837127663781805736280084) (lf 103366643761306) (lf 6510338139) (lf 3244303)) (node (lf 123708011454621) (lf 141300197744801) (lf 57731139051561) (lf 3227973))) (node (node (node (lf 756688309946753156) (lf 3473791) (lf 756688309946753156) (lf 756688309946753156)) (lf 129205167038635) (lf 62128917192777) (lf 141303419363537)) (node (node (lf 117108257235091) (lf 138551887888456) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607919) (lf 6376104027) (lf 1720445433782452286)) (node (lf 8117414157133615939724) (lf 8389107757) (lf 106390194929471083827036192) (lf 3522841)) (node (lf 1351717) (lf 55531042021381) (lf 7449960491) (lf 3424597))) (node (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 130304812916909) (lf 696403) (lf 1007699)) (node (lf 1253401) (lf 417811) (lf 53332555767885) (lf 141304224686273)) (node (lf 10671579287) (lf 1135011022429847708) (lf 6778806307) (lf 3424553)) (node (lf 95119098552453) (lf 1646665) (lf 68727060930605) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 1026915284316102818) (lf 44535120437257) (lf 110016382146554406048989228)) (node (node (lf 1433759) (lf 138548935098396) (lf 1433759) (lf 1433759)) (lf 8707709974640019669132) (lf 1744981) (lf 13651140117477859147826)) (node (lf 84628054252200188107210772) (lf 3825508373) (lf 68725987057693) (lf 141303419248833)) (node (lf 14966841503) (lf 4362592315) (lf 55531981545509) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 89464347826474012186542088) (lf 181426532859980) (lf 130307497500845)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 990910679573102740) (lf 1024123)) (node (lf 10404369013426501148690) (lf 12416524441) (lf 139103322218701) (lf 3547567)) (node (lf 87045020344130017658339344) (lf 35738356162593) (lf 1612345847780524070) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 14832738501) (lf 62129856946257)) (node (node (lf 1946329107) (lf 131953878499386) (lf 1946329107) (lf 1946329107)) (lf 62125695672337) (lf 123709622493385) (lf 141304224522429)) (node (lf 121506840682651) (lf 35738222026781) (lf 778331) (lf 3490067)) (node (lf 7084274890716363292816) (lf 9445602264933595545760) (lf 15638241481) (lf 3490121))) (node (node (node (lf 1155085) (lf 1245208) (lf 1155085) (lf 1155085)) (lf 1053944579064422562) (lf 12396716465226405969936) (lf 141303419117745)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607917) (lf 14967087323) (lf 8658067521)) (node (lf 2214846487) (lf 139101174472891) (lf 141302345474257) (lf 3391773)) (node (lf 55528357437477) (lf 125907840344261) (lf 130857723322538) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 99135754491495030974873608) (lf 132507057873069)) (node (node (lf 3288473609) (lf 105564391079976) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 102762089264516544363790356) (lf 7852564565)) (node (lf 101715631349909) (lf 11363716799950966112276) (lf 68725718491165) (lf 3195139)) (node (lf 35736342749209) (lf 4228341791) (lf 107598382910851810972958756) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 15705260236) (lf 7584211051)) (node (node (lf 1543675923) (lf 1523770) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 1540282755513368598) (lf 1007723)) (node (lf 120409073885339) (lf 94905178124558541550665754) (lf 121510330736797) (lf 3227913)) (node (lf 106113677910169) (lf 96718788228421268288241712) (lf 7047258185) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (lf 10994520702001000833058) (lf 14832738445) (lf 62129722499121)) (node (node (lf 1677893637) (lf 125357211287616) (lf 1677893637) (lf 1677893637)) (lf 62126769446929) (lf 14564368537) (lf 1153060608667254972)) (node (lf 121506572230797) (lf 68723570860077) (lf 1843297) (lf 3227927)) (node (lf 2617548835) (lf 1613893) (lf 16175145129) (lf 3260747))) (node (node (node (lf 42334217805837) (lf 131951596797976) (lf 42334217805837) (lf 42334217805837)) (lf 90673421238059478307651620) (lf 132506252353737) (lf 9445818464106941382832)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 1810525) (lf 70926889525345)) (node (lf 6375596059) (lf 106115557073053) (lf 8302034753247350751392) (lf 3211553)) (node (lf 3020201989) (lf 125908377247941) (lf 62129722712109) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 11275657378) (lf 119311039013061) (lf 139104396091621)) (node (node (lf 5436219409) (lf 125355600674856) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 102762974726248130400518164) (lf 2105561)) (node (lf 7969822190145161576596) (lf 1515577) (lf 139103322218715) (lf 3285391)) (node (lf 53328528777241) (lf 105565935485086) (lf 130307497435301) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168319113) (lf 6241755205) (lf 909419)) (node (node (lf 82814444134824463330082835) (lf 1835104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622121) (lf 5973385241) (lf 8255135803)) (node (lf 1286173) (lf 104466222637226) (lf 8265136760400524181660) (lf 3244301)) (node (lf 106113677893785) (lf 96718788228420168508112928) (lf 7047028777) (lf 3522881))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 62127843418185) (lf 111225898279995991730552880)) (node (node (lf 5704425477) (lf 123158724870216) (lf 5704425477) (lf 5704425477)) (lf 106114751783085) (lf 14564270233) (lf 1720445434587889758)) (node (lf 121506572181645) (lf 68723839311917) (lf 106389051217826615441096736) (lf 3424537)) (node (lf 11476967587) (lf 46734143692805) (lf 1925227) (lf 3342673))) (node (node (node (lf 95118293082253) (lf 1277980) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292621) (lf 1008921229187940496) (lf 958547)) (node (lf 1252017190694215698) (lf 8855301943827497320592) (lf 68725718605909) (lf 17249050865)) (node (lf 10805829783) (lf 864795044787617948) (lf 9445746396616225063072) (lf 3309863)) (node (lf 95119098552483) (lf 1026932878649892996) (lf 62129722662989) (lf 3375457)))) (node (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 1044953874766045380) (lf 139104396091565)) (node (node (lf 14026940557) (lf 102266124582956) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 990910679573102740) (lf 17248886969)) (node (lf 1269787) (lf 35737953443865) (lf 139103053766813) (lf 3416479)) (node (lf 35736342700049) (lf 35738356260913) (lf 129757741613220) (lf 3359035))) (node (node (node (lf 40134925950981) (lf 3252619) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 14027432133) (lf 16108085482)) (node (node (lf 84672462880915) (lf 109963645616186) (lf 84672462880915) (lf 84672462880915)) (lf 26941055115281) (lf 53332287332425) (lf 114852675792889672658288700)) (node (lf 85837127663781805736280076) (lf 104466155389082) (lf 6510338139) (lf 3260687)) (node (lf 106113677861009) (lf 106115557171377) (lf 62129453998121) (lf 3342661))) (node (node (node (lf 900803498022609028) (lf 3506559) (lf 900803498022609028) (lf 900803498022609028)) (lf 102816082649251) (lf 53331750363153) (lf 141303419347153)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 6241869907) (lf 1720442135247568958)) (node (lf 8117414155484147122316) (lf 8389107741) (lf 106390194929469984315408416) (lf 3195163)) (node (lf 2751766563) (lf 11953868503918762827780) (lf 109412288176133265261609002) (lf 3473749))) (node (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739076749) (lf 6107603027) (lf 1007667)) (node (lf 18143619768341) (lf 3959840803) (lf 68725987057749) (lf 141304224555201)) (node (lf 12819095707) (lf 1135012671898615964) (lf 876643) (lf 3457321)) (node (lf 125905692598437) (lf 44535120453701) (lf 62129722466349) (lf 3490145))))) (node (node (node (node (node (lf 141839281831940) (lf 3424613) (lf 141839281831940) (lf 141839281831940)) (lf 1026913085091496068) (lf 57729796874249) (lf 110016824881924623630434348)) (node (node (lf 11678236816) (lf 94569274638376) (lf 11678236816) (lf 11678236816)) (lf 8707709976289488437388) (lf 46734814781461) (lf 8389566565)) (node (lf 84628054252196339615170568) (lf 4093943829) (lf 68725718556749) (lf 1157563658807279808)) (node (lf 8191210140627843104918) (lf 4362592303) (lf 57731139018789) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (lf 89464347826477860678582280) (lf 1794253) (lf 139104127393965)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 1540282755513466950) (lf 8389615723)) (node (lf 102815008792731) (lf 105565532782744) (lf 123709890863261) (lf 3383707)) (node (lf 87046200935750735069642768) (lf 70922862583841) (lf 1612349146718060582) (lf 3326271))) (node (node (node (lf 9740061028098951421956) (lf 3391869) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 32438747504683) (lf 15906480325) (lf 62129856946225)) (node (node (lf 5704425491) (lf 109964048269376) (lf 5704425491) (lf 5704425491)) (lf 35737416572945) (lf 15101272277) (lf 140754468831452)) (node (lf 86322065875085) (lf 4094124077) (lf 778271) (lf 3522835)) (node (lf 8264866511433774596240) (lf 9445602264933595480224) (lf 15638241449) (lf 3539273))) (node (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 12396716473473078755344) (lf 9445818464107210014928)) (node (node (lf 954848893111279762) (lf 131956428636256) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030833297) (lf 14832853147) (lf 8657969249)) (node (lf 4228128799) (lf 103916399599773) (lf 123709622460577) (lf 3490077)) (node (lf 2751766533) (lf 125908377215173) (lf 1941613) (lf 3424599)))) (node (node (node (node (lf 10872832132) (lf 3359079) (lf 10872832132) (lf 10872832132)) (lf 2751782947) (lf 99135754527523827993837576) (lf 139104127639781)) (node (node (lf 5435957257) (lf 109962437656616) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 102762974726248130400632852) (lf 958565)) (node (lf 101715094446217) (lf 11363716797751540088852) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 53330676293663) (lf 11732417495893935505438) (lf 107598678058756990325784612) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 5436448837) (lf 7584211051)) (node (node (lf 1812111379) (lf 1572928) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 1777753) (lf 1007707)) (node (lf 120409073901723) (lf 94905178115550791936065562) (lf 139103053717661) (lf 3293449)) (node (lf 123705863954585) (lf 96718788228421268288241696) (lf 7047258153) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 15906480269) (lf 111225898279995991999184976)) (node (node (lf 5704458261) (lf 131954281152576) (lf 5704458261) (lf 5704458261)) (lf 91880723694654925561987088) (lf 15101272265) (lf 139104060407996)) (node (lf 103914654638229) (lf 4362575917) (lf 53332690051153) (lf 3277079)) (node (lf 2885984291) (lf 46734412161093) (lf 132506789159081) (lf 3293515))) (node (node (node (lf 9887797112474236461060) (lf 138548666662936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238059478307602444) (lf 123709085524113) (lf 9445818463007429755056)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607889) (lf 53332555817045) (lf 70926889525313)) (node (lf 4228112407) (lf 139101174472877) (lf 9445746397716005191840) (lf 3178789)) (node (lf 6778363941) (lf 125907840311429) (lf 68726792478821) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 11678318759) (lf 119310502109321) (lf 132507057823949)) (node (node (lf 82209907429036952849055752) (lf 131952670539816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 121510599237829) (lf 2105529)) (node (lf 7969822186296669536392) (lf 4362543145) (lf 123709890977949) (lf 3293443)) (node (lf 35736342732817) (lf 105015844126878) (lf 129757943210180) (lf 3473717))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (lf 101716705222793) (lf 7315497029) (lf 7449960495)) (node (node (lf 10134659219) (lf 1867876) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 6510288969) (lf 2072701)) (node (lf 51129237069845) (lf 104466222637210) (lf 9298154428528259072156) (lf 3162383)) (node (lf 123705863938201) (lf 106115691389105) (lf 62129454227529) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431523) (lf 44535388905489) (lf 111225898279994892218925104)) (node (node (lf 83418980732527781374738436) (lf 125357748158536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 1008925627771322520) (lf 1720445434587889726)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 106390194929471084095537184) (lf 3473689)) (node (lf 11476983971) (lf 55530236715013) (lf 7449976939) (lf 3375445))) (node (node (node (lf 112710479126669) (lf 102265050841116) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125925) (lf 1080978823225868432) (lf 958515)) (node (lf 10201784466) (lf 483379) (lf 51133398294557) (lf 17249050849)) (node (lf 12819112095) (lf 1135012671898730668) (lf 827491) (lf 3375401)) (node (lf 125905424130211) (lf 1026937276964839556) (lf 62129722662957) (lf 3408225)))) (node (node (node (node (lf 2483200005) (lf 3441003) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 1044953874296242312) (lf 132507057627309)) (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 120960776315028) (lf 17248755897)) (node (lf 32437539397651) (lf 106115288604825) (lf 123709890928845) (lf 3449251)) (node (lf 53328528744465) (lf 35738356260897) (lf 1062977070777794724) (lf 3391803))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 14832771277) (lf 16108085422)) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 53332287332377) (lf 114852675792889672121417788)) (node (lf 85837127663781805736230924) (lf 1548349) (lf 794719) (lf 3293455)) (node (lf 123705863905425) (lf 141300197695649) (lf 16175145189) (lf 3408201))) (node (node (node (lf 900812294115631236) (lf 3539327) (lf 900812294115631236) (lf 900812294115631236)) (lf 129205167055019) (lf 62127843385361) (lf 141303419347121)) (node (node (lf 86321931657349) (lf 125358553464916) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 6241869851) (lf 2105473)) (node (lf 8117414157133615890572) (lf 68723570745373) (lf 123710025212065) (lf 3244315)) (node (lf 55528088969251) (lf 11953940561512800755716) (lf 16040960235) (lf 3490133))) (node (node (node (lf 148437157003280) (lf 123155772080156) (lf 148437157003280) (lf 148437157003280)) (lf 6936768500368374268044) (lf 5704933395) (lf 811091)) (node (lf 31337759301653) (lf 3959840787) (lf 53332555767837) (lf 17248952545)) (node (lf 14966579355) (lf 1564735) (lf 811043) (lf 3522857)) (node (lf 125905424130181) (lf 48933166964805) (lf 68726792429645) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 1026915284114751620) (lf 99135754527527676485877828) (lf 132507057873125)) (node (node (lf 2214731789) (lf 1376296) (lf 2214731789) (lf 2214731789)) (lf 3288719403) (lf 51132995510293) (lf 8389566549)) (node (lf 84628054252200188107210760) (lf 11363464596172407341076) (lf 51132995575837) (lf 3162371)) (node (lf 1318945) (lf 4362592287) (lf 107598678076773038304280644) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (lf 89464347826477860678565896) (lf 1925325) (lf 8855504637150434525356)) (node (node (lf 14027202705) (lf 131952938975276) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 1540282755513466902) (lf 8389615707)) (node (lf 120407194837147) (lf 1531963) (lf 139103322218653) (lf 3178761)) (node (lf 87046201075363972919820304) (lf 35738222010417) (lf 1908841) (lf 3350935))) (node (node (node (lf 9740205143287027277828) (lf 3416479) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 32438613270563) (lf 13758931085) (lf 62129856913457)) (node (node (lf 1946361877) (lf 116561118134336) (lf 1946361877) (lf 1946361877)) (lf 62126769446953) (lf 123709622493337) (lf 140754468831420)) (node (lf 103914386186389) (lf 4094124061) (lf 123710025195679) (lf 3178773)) (node (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 128108474212521) (lf 3195211))) (node (node (node (lf 42333143965709) (lf 116558433779736) (lf 42333143965709) (lf 42333143965709)) (lf 59926672416811) (lf 132506252353741) (lf 9445818464107210014896)) (node (node (lf 954846693886673028) (lf 138553498501216) (lf 954846693886673028) (lf 954846693886673028)) (lf 106114751733905) (lf 14967070875) (lf 8657969217)) (node (lf 6375612447) (lf 139100906021037) (lf 141302345375905) (lf 3522845)) (node (lf 6778331173) (lf 117111478853765) (lf 62129722712165) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 3154452519) (lf 99135754527527676485877768) (lf 130307900350637)) (node (node (lf 3288604689) (lf 116559507521576) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 102762974708232082422267924) (lf 958549)) (node (lf 101715631349897) (lf 11363716799950563344404) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 18143888220177) (lf 106115691405487) (lf 107598678076771388835266596) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 6241787981) (lf 925807)) (node (node (lf 3422724115) (lf 1638472) (lf 3422724115) (lf 3422724115)) (lf 35737416622125) (lf 6510288981) (lf 1007675)) (node (lf 120409073868947) (lf 105015911211163) (lf 139103053652125) (lf 3178765)) (node (lf 123708011454623) (lf 96718788228421268288176160) (lf 7584161865) (lf 3473729))) (node (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318601250) (lf 1712209) (lf 111225898279995991999184944)) (node (node (lf 1946329093) (lf 138551351017536) (lf 1946329093) (lf 1946329093)) (lf 91882494582086001678942224) (lf 123709622395033) (lf 8657952863)) (node (lf 121506840682645) (lf 4362575901) (lf 53332690018385) (lf 3375385)) (node (lf 2886000675) (lf 55530505183301) (lf 15638012073) (lf 3342667))) (node (node (node (lf 9887797121271134789636) (lf 92369446043676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318390292645) (lf 132505178546321) (lf 1007733)) (node (lf 1677910035) (lf 7084346957107568115856) (lf 68725987057755) (lf 70926889394241)) (node (lf 6375858207) (lf 139101174472861) (lf 9445746397716005126304) (lf 3211559)) (node (lf 6778298373) (lf 125908377182341) (lf 68726792478765) (lf 3277149)))) (node (node (node (node (lf 1409392645) (lf 3539303) (lf 1409392645) (lf 1409392645)) (lf 11678310562) (lf 119311039013001) (lf 132507057823917)) (node (node (lf 9731940489) (lf 138549740404776) (lf 9731940489) (lf 9731940489)) (lf 11879702699) (lf 121510330671253) (lf 1908953)) (node (lf 7969822190145161576584) (lf 4362543129) (lf 139103053766869) (lf 3326211)) (node (lf 53328528777233) (lf 1581121) (lf 129757943210148) (lf 3506485))) (node (node (node (lf 22541666164741) (lf 3473779) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 5167947789) (lf 909359)) (node (node (lf 10403094675) (lf 1966192) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 6510288921) (lf 114852675792889672658419804)) (node (lf 85835946946058649289785356) (lf 855787295844155546) (lf 1826911) (lf 3211535)) (node (lf 106113677893777) (lf 141300197744825) (lf 62129454227497) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 86321931657363) (lf 131954818023496) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 1794139) (lf 1720445434587758654)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 106390194929471084095471648) (lf 3490073)) (node (lf 93469629776035) (lf 55531042086981) (lf 7315742763) (lf 3391829))) (node (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (lf 103915728511141) (lf 1080987069898653840) (lf 1007715)) (node (lf 10604437650) (lf 417827) (lf 68725718605853) (lf 17249050817)) (node (lf 14966595743) (lf 1135012671898730652) (lf 7181475939) (lf 3408169)) (node (lf 125905692565667) (lf 598087) (lf 68727060930637) (lf 3440993)))) (node (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 57727112224777) (lf 1044953874766045320) (lf 139104127590605)) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 118761551593620) (lf 15638143161)) (node (lf 50031738724379) (lf 12953526441) (lf 139103322218709) (lf 3482023)) (node (lf 53330676293657) (lf 35738356228145) (lf 1612349146718289990) (lf 3440955))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123400) (lf 15906513101) (lf 16040935598)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 48933972287513) (lf 114852565098911132447113276)) (node (lf 88521223397525) (lf 4362575931) (lf 6510338079) (lf 3326223)) (node (lf 123708011454617) (lf 7121298999747529801888) (lf 132506789388489) (lf 3424585))) (node (node (node (lf 900812294652502148) (lf 85772107743256) (lf 900812294652502148) (lf 900812294652502148)) (lf 129205167022243) (lf 62128917192721) (lf 141303419314353)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 6376087579) (lf 8658067569)) (node (lf 1302559) (lf 106115557187757) (lf 123710025179345) (lf 3277083)) (node (lf 6778298403) (lf 11953940565911115702276) (lf 15906726059) (lf 3539285))) (node (node (node (lf 1302673) (lf 125354795368476) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 745555) (lf 811059)) (node (lf 31338296188951) (lf 4094058533) (lf 68725987057741) (lf 17248952513)) (node (lf 12819095703) (lf 35738356244527) (lf 1876069) (lf 3195179)) (node (lf 125905692565637) (lf 40136939708425) (lf 68726792429613) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15544c587e494ff18643624a7d85b60f0253dc80d0ee929e61858a779262123253ac5cb0de61a82539c5030d751f3e3e7842293cb19d44f2493583ce16dc11347918d1212f406684fb021224d43c84a71943a0eca537c3250d4129b60848937061529ae1b4833494d30bd419f830a94471a3c5114a678a5a1272532c45b081d26ae1a489aa94c71a1433d867f0d7e2986403858894bf11e425883d1091e267c2c34a5d89a6173c02b841c94b715ec2be88fa94b31a1c27d848c94af172452ac4cd0d41294e33c848c922b0d2448a4a17862e0c423ebc3d1142d1e463c887d714a30c34527c681091926663f0877b93321dea526c6870d7e292e4f3848c94931ae44aa8654866304941984a478b8a1662522c3f70b4526a617082d301090b36166878b8f1601f2403c9a9100d25de2608976948716f42cb47598d0a17c435c4753907a1d4a391c7230eb11cde39b807c948324dc0844a3f87ee28f62ba859e9477240c187471f8e3e1dea51cc463146f01f43e8883f0e69242648482268ef320f43bc4a35844e0ec4484c9090ef125de22c855a8f931f24211475582121dec4158754906315d423c848f12ee1f54429883094670f442da8590946312f40cf8102943f02e450f4a2f8aea17d42c44a2d8b1a19f42474a29897628a2515c3d1130d28a61e8848a944f12fc0218108944b0db437b86ca94470334247434186820eaa3e5c7ef0e27108c38987ca944301e41424a1f82f204c23abc7fd0ead287648487528e3b1e4c3ca871d0e3e212440386bf0cee16220dec3450379286e1b38259050506f617a8926835b06b40de4a198b4e285e2ba8586942b02041708395078d284e48883aa9423162433b86b8935b1a144d6495d8dde067c4ae86b8941f145c25044a38a3e131425147e18d1e0334188420990a61f82101c20300120822506c68906b20c22384c0910442089c148807d0e6a1c243b487d1034a010c23047a38e7620843d147478b8a07f411e40d5800a0354383883f0e8d282e0fe83ef0b31214642888530f1d2826070849e940f0bb416c8084940b18bc501c53d0db1280617a833f061127fe2ba858893fb1a8c35c49fb85ea0d2418789170d7127e641e884893ef11e425349f5881a023420349f3819a12fc1858681091d27c6357832893df19ec36b49ed8cee19ec2c689eb92060c224f4c2a7053a08fa4f3c8490fb320f43ec41c782e6071a134c35504d1279633d86ba937311ec27984908f8f18bc32647658f8e108a390c7210ec925fe4dc83b30cea25fa38dc71b0fae123a4f1c8ab068a2262392c7250f360caa4f0c2550671277e006825b066526861c789a093bb14f436b417182e2276e19a8339138305d44e049d985a202124ebc3690d91051e19981470675244e19185cf12f109a64898136849f09a413685d7049d275629386c893a714b44e8c36f0d91273e1a6833f113527364a48842939708fc0e88240939324c424749c781be21ca4e2c68f0d1223824e1c931061d27061508084937f25f41d949bd86da1b224ddc6210b2d1d8e423876293730ecc4be8310936f184c2cb41c38ad215cc0bb81c2936b111422186c4936713444b949b1883a107c1f184769227244c1d949af8d1a1a3c46e49ad8d4617fc35c49ab8d521aea0e3c567038d265613689950d7126a6415884a934f06fc2688116934b240c2c649a388f212424d0c3910109267e403882b0fb5267614d81750109266e0d5808493331c7c3ca499789a625c23b3c7230ecd2656425878790561e1a4c9c8251007211c401499183ea0032103c241047e0744103498f8c361b1a4c6c41f083a10ec1fa498b8e3a1fda4c4c62f0d461b524c3c479091d26161ad85090d7d1d6e420875a8f0b211c3c2495792ae1f5a4c1c3210d41260631086c692ff0c1c4bec8f30f5525ee1f285988eff21043bf45478a8e13a2489c9130ec525e626986a092ef11e4345868292eb11ac20f49738dea1a824b8c6f70d4125be1f2859492db11ac2b94805907a20124b5c8cb037e238a4b4c6d312cf25243f9496580fa108c39b88410f8d258e290849c92bf13144af49618a5a1b224afc51f0939257648883b292b71ec43fdc7fd0ff525662aa8845908a255e42387f492ab243c41249539292208a4a8c6d5127324e44284811907a20424a7c62103f625362e28596929720044a4c85310a1251e18d83b0928b204441e8856928714f42aa494183220eca49fc5370da524f642b893b907a1f9249cc8530f511e663918798926f1e4449ac8470ea124ce2f286b892631f743cb492f8a121aea0dec1bd010924b64188682925701f40248735107e1c9a39fc12506691c6603e87190e7d24a60398084924f0784184492580e602a2491c35903da0c22490c1d5042d247e2de891d8c2e165a48dc1e70611246617a86bf0616245e47b88488fbb1c843ee491585ea0c2a489c8470f5524463d5890f908e2112486c4710add242e400880d90a62032484c83d0f59241e002807d0e16210439b470f800a1c36387870c920b1624481c795120320ac40347b38e461eca47fc5170a5210aa47ec8470fad23ee00284230e1a20ec3e448f98a3e1b1247bc71d0f2523d635486b885d711c4175866a91e7211c3c8478b8e6a20fc3c5449386ca0cbc140448b891619cc24944f189e214e42aa48f187ca1262477c2c10755) (q (ReplayFast.packedGroup 6 0x230443a81e715ea273c44d87e10bea1e54479871f0f0e240440987ab04da286432a83ab086e1c221bfc5a7058e0334347831914d20cfc3cb879511e61f7440987ab07560dfc36285e50caa1d541fc84b308f2288c2168a3708c11d5632085d08037169c16380cd0632170c00d88bb00862c343648af5067a21d40c88a71144d006e2e182c7019a1a3c18c8a69067e1d543cb879511e6062c0cd81910eae1f7438f87870f560eac1bf86c50bca188400d48bf858e0884066868f063222fc579819f0316066c0c888ab058e0e5c066868f063229a419f87970f2a23cc3ab87dd0e3e1e1c3d583ab06fe1b2436285e510e60dc454e4af38eaa230436481e7067a25fa45fc2c7044203343478319117e067c0c5819b03222bcc4554b0d939e226c0f087e116131dec1134af586e21b22579c2c7072e0334347831914d20cfc3cb879511e61d5c3ee871f0f0e1eac1d5837f0d8a17943108a9d80360c944dfca551165006e25980cd0632006c02185bb020a089c0ed81e50e631c54077870e8037227c39b847903c209b43988a23003610dc03648bf8eaa2c2431086c48eab29a419f89be8443033434783190dee1bd4379822111862334472838314d20cfc0cf897d0759088637b88ad0dea03343478319058e2c0445f819f097a2c2454e8af308f203bc0788af504422c0c4604221833e0b1c18c81e70b6e1d5401b803d04422c1438a83b10c622c2e3d489490db1088640d870f041a088257ac19f067a0dc457a4b09939e226c583c1e112fd2c161c283870e291d5618c875512692c0e31086cc960329a419f88f30f560e0c1d54aff8aea16b42c44afd881a163440187bc95f71abc1c189dc95f3078c2c44af7833e064443e4af5876621d43d588fd15d52bce23c84bd1462129c578c2090e9d2bbe4c9864e95db1fec4164aeb897a032427e848c95d31abc4ee4ae78d5e2b52572c0c515c7034c47d4ae18da62b7e49e84a495bb13b427c87ce95b71abc1c18ad9875624e456a4ab98342076c0f28ab895af18b43b24ad58c5e1b52569c7bf104d28b62dc83d114592b4630b85bd0ccd2b3e37b86c8959b0db4565c61b0d952b2629d854112c92b1e01e819d02112ad602185bb044d28ce15d806504d927ee30c842a90a720ec423c33d0d91210623e848c907f230c30d86c4907b1eac479892690771a3c066830a907317d4519478388ae2592002c0050f0609321a0c2b9068120de4a486d4906b16642cb844507e120ce50e810885e301fc178482b83c6089a0bcc179017203da414c2b70bd22592410cab508552076094833490370bdc17c870e8a8f1db419a412d825a14442a342d386be0b4c17083309033224c2f888948663268419880848ffb139419c47f190de079c43f476d825e00320f8c7070e1e1db43e485fd03e11ed6305842a8e13059438447a78d5227ea38bc7a70e2d1e963d387a48ec31e9c3b044238fe2108a03ec7f100f900163f880048e5b1fc4396471190421c423b8c83b0ee11d2e41d874a8ecb21043b2470b90821c2a398c8410e611cd641f873481671ed4059477d8f6a1df23c4c7b50f111d1641e87448f7f20f43df4743908e1d0a39ec8470e791e76423879c8e731ff439c47e98ffa1fa23e1c7fd0f8502564158094902720ac41447ed9056204a3e0c82b0f811d06429874089c3214c2704683906e1a0a3e6c8390d051d1641a86828e8720cc34145db903a176a3a0c8190bb51cf640d85da89c31fb427044238f9a108a059c74501651ce63a180b2812b1d0404a407d8e7a01f239ac73500f91c5639c807c800b1c5400247118e22001238bc71700090fee25a83fa90631a2c4184a1580fe2852516c68b145927ce34789f295330b8454c4a5f8d16297a38ec6850e3928663468a1893db19bc4f649fb8d1227ea242c673090928ce3458a32940b1b9450249978642265a491c68512452a063448a8093571a244d549158d12245250dc6111435071e05281c693731a1c4dc49a78642269a52bc6fd14ad248614f8920958b18bc2ba85a09587294c35d473b8e7601f24fcc50913f12b0617c82f703ca1c3a55fc6d50c9e0ad4369864f02de0b243d1c7a307191c2e3858004957b179413f425784ae09fa55dc10d01511e863da87a0925b0cac4968308933b0cac496c78f0f37214c3cd40a381462672172c85312590b5617282d501092ae606289068ebb0954199470d800a1c343ae4a4f949e0c2a225c44908960a0255bc6bb122e0c42525ca4b0d752ad612c83329567079c4744ab185da11c43344aaf86b60d2443a4aad8a8a150c4b24aab890a12223b4c76900f90fee2a883fb0949068e03e81a30ed31cd441f8768955318a43334aa7810201fc1ca49f98d120d6c06889f8954b1a8c35d47a38f4601f239dc8210e752a8e21e8476924b0b8c0db89249543079c4524a9f89ca0cd254ec53d117d24962378924953701cc0aa4a9980fe070450a835f07912a5e35186d684430c343bd8220890b19f4242858c952b11e424647938d461e4a549c66b0cda11242ee842a9523110c21e841a951f0f2c20d4a8d86c221ca545c1ed03c2224a544c6bb0cf21222543c47909512a162df859493f30c2c3c9c79313f21aea541c1f304aa09f2540c2f506920c3a29cc47f0a7212924c5c6a30dc21b5a383c83f0e0e00123dcc83b0f711cae41d872a8fcb) (ReplayFast.packedGroup 6 0x2b5433b859e97a319243c186ab0da92ed63bc875302120c14113495b92b615624abc9570aa91cbe5da859480db1cd4397806c979f045c08c80b501ed2dfe1d88b7f0ca12d561c28631056e2d5436c4bc78d562f1a5e6c47909492f2e1c282b7076128be22f81a1059628bc2ac4bc98c5e2b5436c86ab15912f1e3568964978b12945e1c67d0b3d2f06070849f004a04525dfc51709392ef635686d28f07117c3c1483f819a20fa5ddc5bd0b2a10ec5dcc66d0cca0a7431f4aff83ce2bfa572c4ed09f22b925dbc5bd0c2616542cb89b5176b00c41f8421b8b5615d410d4bb387ee167a5d8c4590b76194a5d7c19901a20ecc5d6c97d06152eae28b86c8975323f42464947833e251a10dc7e30fce200c3e087ed0b1a103410d85a2974f167c40a88110fd2215c25287c78cf22d7a074c6e50f8d0396072800701d12e960db82e707912e8e27e8479091a12945d0c8fd0fc52e7e2c38ab5933e12223bdc77b15691ce6066873882ef05dc2a44b9d85ca1e3a5cdc32514a92e663098594972f184c3634b95888616725c9c51f0dea1b225c8c26b16bd2bb65768654971f1f043fc4b8d86360b1c55a4b8b96fe0eca5c4c1f7170f07fc006490992120eca4dbc5c1136d2e1645586a911712e0e0c683ac97030ebc32a8b7f90261eba419c0cb12fe0ecc009883296fb1a340f7830c96631ba45984b7b87a21a2c2ba84bf07ee297c4c387d50fb620343e0859f0c86101a4f9c8f311fa27ca39cc68b0632079c39c867f0cfa272418647398d16079c39c4b798a422dde06f849c96eb00bc1f94b738a3a119c2b94b7188fe120447d473181e21cc25b7c6d312a619325b6c9fd16d725543274b698b660fdc2068b67879616525b2c2e306d60f125b1caf90bfe2d86480884b0d712d7e29e86d296bb1ae44aa864c96b71a242f881e70d72245c18444bb8976122c45d83cd12c92d461a48b51122e26aa5a6c5950b2e00c41f8842708ce2d3257cc5ff15f12d662c3867d09111d8637e846b099a15ca090c3290656175c09087610f9d2d5e18d80c90322289a5a5c68708f613cc5a586ba94ab170c52a4b5592a6194a4b4c9690aa103ee259868709f61adc4218849109a08243ec87fb01f5261e2598986969f1a1c25e84fb169e1ada4a0c2c712812d4e2598a9481f713ec23c853d14b2129c07d855496a30c645914ad7897a296208fc11f15ad2d3e42487d909152d36336866505b218fa5a5c8490fb212225a4c2b912b90e0629b8a9682c30e041d6816106552d1e0b18104968b1f242bc870e85670acc1c283aa968715144b24b418efe1cda301c6030846207a3e5c2c503360eca286c7cb0a192cfe28285f70d6d2c3e58783dc83bb15e40ee4b3d8582221259dc19b0e292ce603b8032966f17641264a858bce2a142f98764966b25242b68b338a6e1b5a598c19f07592cbe1c182c7067e0eaa2b5c44f0ad52ca65958b2885770aec113418f807a063c0844b2d8c4a10aa595c61f08552ca64fd88e89627186c5894b27914e184c4524b259102184c43f4b2385ea20ea590c81b0f9107760ee8588963f0bdc17c8b1d83ca2c6e3878b049633117c3294aa18caa2a8422f873686870d0c58bc19907590d061c18340962b13b42aa4b138c4223a2588c7fb0ab12c3e01b801f044d2c0622b84f90aa110ce2468433091d138623d811f09ea2c042704b0d83160e041d64b0188f613642464af3819a29a256bc47b09da14ec27041a78ed2069a550c6550c9e115c56b4a9d8d5e0e2431886d4950b179c2c883d70ec9006e00d888694e304f42458063079600ca42cc8590fda167a51bc68f019a230619f88c094670e0c573401b803622e2517caed0ca5286631786d2939f02dc07348bf8ab2192436c45e78bce15dc2c448bb88f613b424648538c5a179c327437f87c62a12135c9530c9d088630686cc803722c44318221003609ac1bf47398b1a202c40487990fba0c343408a228e13010c457437f8e12033434783191132278c0f087e10f1e1e5c3ca879b0fba1e1c480837f115a22ac45b88b50d9221d41b788af10e6214c36285e5146616b42c485910cee15dc2bc83d70f920f6417a870f0e720474196485388f613d4575848d116612b44b6426b90c60c6434780cd0442006c45f88530eaa22ec3ca890104d61d542d3868f113228bc45a48bb93c60c42429c221117e214c15e889890a7214c0f0889890a709ac2e180cd0d1e0c6442988bb156a1ddc47988470621214e18c82f510a61e5438f8ab5115d09ae18c889903c20af413589e30fc21e5c3ca87dd0e3e24044098ab5115e1b2445682bd03c21a3c18c836f10e622d42db85f5126a19542c88589006a113c1e5867d08422bac49bc4cd116509ae3628899057a078418c85e50c3e1834364833d0fc21e5c3ca878704da09ac456836f10e610ac519806b00d2135c4558739819a0bd4123824504921f243e7870f0e3211f408e80ed0e7122fe11087098d920db4456401b80361c2243ac4bf145920fe3f08937144d1c2611088750572226445f8709107e0d3c066868f0632230653488f30f560e0c1d648bf83221c2636287090d9121d643a88aa91371c7c1134875819a1a3c18c8b008eab0784550470986e2186c44044378c261b121bfc6c50c2622da00dc221019a1a3c18c82c7117e169c00d8af3033e062c0cd819106fe))) (q (ReplayFast.packedGroup 6 0x1fcc3fa820911fa27dc07e8b52994b11141fa4c35918e0b0445048cf8be230d465048cd919a1bfc37b88ec919b233437988ce97d71bf438088cc95871a3c561830e928b2e844fb4415882a32bc4a281f903fa218c65288150dfe22dc37b86dd03b22faa657c863194a205437f88b70dee1b7420a81d903ea07cc5f5c8b9116a22641ac89ad10922014650494590c6329440a86ff116e1c0437b83170dba173c64688b9128a13245f5494590c6329440a86ff116e1c0445986dd195e22c425e8944995f218c65288150dfe22dc38088b3096e1a2432484eb0a0612740068cad81b621ca655c3bf0556310a647c5cf191d32a646386f711c1329e1508260994b0c4c2e782ad10c610540ec86a1099213346528ca7195222ac25688b311620d2427d8687019a1b845618a80995320541898361174a26841e04ca790e6173c18986a1099a22cc65284c911621a1c431847915d61f6442487df0f32032427d841503b20d6c18786e113c93296652841510c6173c18986a10992133415681d9117222c4459887308f2032440a8c9911561a3c17a834713862baa652c86306260ab445c88151947173c35084cd116614f4256836f19321b241e083c91156326c275837d030e1abc45b86e512cd323e1f2896f0836107421f80a1191d328634285f11939327e2a086d6993b15d42d4858899370f041e48aa702ea021415282a9047e105c3354b8d971a155264cc363078226841c78055108b08fc325c9cb042d192637586a30a7a192c5af86490c8a2112325c85510b6243c3fd86b70c96154220ac41510c5325e46486ff11c9324e46386ff11bd32462fc889897d722c445989458d462fb407d87d50c8a307240ac3171159105618b85cf055a0c4c1208239082a22b440a86ff116d205618986a1082e22dc408c66d0cd60a9c3e3c5dd0c7d10564568c930b9e0ab418982410472082c4a28415099213342cc89af116622d445880cd0c5e14f437287c7192203fc078880f102a204447e87fb10ae22ec45f855916be0a2c3558782928b173c18986a1185e25c436e89450b2e25ec2f288b311722fac458494586261a8436e8971116622e44a288b4992b18bc421880d19211f1e29e862f1922205440887e910ae1f1c2534c938b9e322c64649458c5e1a8c5af8945192315d42d485a0991f30bc37f8476991b12b443188ad185e12dc4594c8b862e218a644c5cf00ae0902483c05504810e8e0d083a3065207341438906990f1ba44ee4c85833e0c6c6314c83819600e4084454f9096204c42189490b5218bc074854f0da5320602e811698ff044c010811698fb1a8c31789fd16da210c1cf883698f7221c63cc315115931de01283f495871e5c47b87dd10922b0a63ac50916a51ce625f85b90e71239e47386df11c931ce11c809f047931c606880c710cd31be281895898db0d6c1a788ce94e71a8c5394c6b862e0eb2634c35118cf0b1c18a83aa974f0fdc25a853d174e19dc33e8ae098cb13f4439499d85ea1aa44ce8a0c95b71b9c56d4c63808613040844b338cf22ccc2744c6185420a940eb4c5f913231760f0888694f31a3c53c496d898625b262dca530d6d31660f382f901820c3262bc6a50bda1ae262ac4590aa12d162bb8b44982b29844d644f789ee30521edc7070f6e0f6a0b9c11902e60452629c49d093202f41e589a50621314609e84dd0245313e14682890b4131360ef81ef10361c2c061c0c30615312e184867f0b1931260ef870e988f079c2c84c458a5e18643664c43836e06a404246558116023432a4c41811a02242ac4c3f83960c2261ec6a50bde1ae261dc19f0dde0eca61cc02300b530de38081b9079130d640389fc870325241c04c338c662592618c939166120a616585f7105130be18f87010d4130b62908963037212642b980e308760fca615c2e30c2e16542cb866d03fe10ec1f84c2987961262613c3cb006a1072568c6ff15a1309626686fd08d6106c20f802500b2027404f87610ae2138c5494c23833e2774083872310b9259e36b89670aa9308642a88030b0d307e279896484d72b54317826a983b25245af4c1b82fe0e5260cc94915a927364e68ad4981b1a9c29c8c0d0d75305e0d980df0225305635386ba98271aec35c843909de1f22608c2c503420eca607c6fd0b7a1a825f0c62f17c1303648787e298171fb43ed4c09870e2ffa603c317018e06445208a16980b13ac24e4c03942e0c24600c0cb10352ffe39b87150e16206c060830a93ff17c40f389fe97fb19dc35b4a77819a29dc42788490f321f645274a77819a279435d883b0cf229da39cc3d10e712fee36f89fc93db0c540f3859113da2d824e4c9c906212fe623f85430c5e0fdc5704bf7870a0e1c4b24bf38bd22fca5fac2b7105225945f9c6a50d712fc6318862d12c92fbe1888ac106152fb623c80cd14b125664ac86ba97d71a8c07d4be99292262a5f3c3ad143a041a5f2c025006208f25f1c5c503f608e25d4c4590b5e03a22d2c20b0b492e365d487f4949317c42da8a48933326645c64ad3808211745ee8ad30ca52f8656a8bdf928a1692055c0ab01e52f762d783f7081d211635b88450aa12f6e3a580f2947b16a43178a3c958b16a45624a3f8c5e28fa5ecc5bd0b312f5e1a983aa97ab11642ac4bad975a2cc25d8c7ff0fee1ecc5da83b292a71b644a98bb097a7) (q (ReplayFast.packedGroup 6 0x112430588b908561a8c3fe85190a2a095445888b3001a1b8406b80fb10c52496171814f02a6002406e80e3005a008443188b1050a09f430b860b116a1bfc5b283c905420c7c131888713421ce449288ae9a17094413e4d098dfe0f02683c5df0665340e6818d0591720d244554d03867a340637c86c70df21864304842b0a361b22622c6c7188a33fe28d8cfd8c1210aa67dc11302fe281a67cc4c911e12d8e2ba8887113216b45b14be996622fa43d44c0386a21a246014c658d46315c4fe86bb0bfa13bc4b24c0186a21a14479890f142e0c246008c6499ef25446354cf580e60a02679c1e503b61c3a3b4c769034920ae2dc882a99e30d9419a4cd189fa034423c84af14f131f6268832319a1316609584e897eb1bb45fa49ed86a227b2569c2c915a52eee30a8bba975f1a3c5d749ff8d1227fa597c315165d2bfe3468afe95e71a3462c442d862e2bca1fdc4fb0d0e1b8435186bb108625245af84af041211e429e88490fb2122442687fb07f6277414a89f702da15542a88091085a1cd43e8862f08c52f463728bd097eb0b2c5fa4aa18dca2a825e4c6e517912d363818b4c98b71b7c63e454f8dca153a4e8c68713a12ed618c8bb493db1a244f648bf8dca22fa5d6c31717592b4e2dd8ad2975f0d3c5d74a858d162a12528c68f14a12e463728b9096db1a1c62d4999862e2662524c6851491254e372895294ef1a1c53b4833862e20ca5b1c68516c51ace36f8b6c89c31acc27049458dbe251207fc68501fd05c6343817093ff16c44ff4a2f8de228ba41fc319107d301e1a78c0697f31ab45fc4b7b8b5e2dea51bc317146d2cbe3738b2e99df086400d433186c20cc262cc31918b1233e36f88ce8d7b1a2435e4a3f8b5228fa5aac6e716a92f2e3738bca97db12f45f64c258b92309257cc68515f12d2e3538b4a967f1a1c59f47cb86361f2a579c68f15e5095e307825698af1a1462b44158b561052644c32319112b461718ad086ff18541bf4afb8dd22bea519c6e7146533b62638b78992f2fac64b4b2d8c222cb2593c60d16552c4e5898b26959b1be4566425783ee095a675c2a10552178a080c59911fa04024c7c6f3131d33a638c8adc99c70c8c67147d787a21b1c36485e509d62ad43eb4c0b9816123a673c1870225339625883f708f21a2c2ba85ab07a21634400880904121f0c3ee84a9081a123c0758035017a0452671c5990b2e11141f880090e8f012c3a38ce184820a6410b4cdf8606163266ec5cb0d412f06265800701c2012c1918bc102e603da66dc5c312f5336612c83388023004406a4cd788e619920e3c0570232107c0e3811499ab18443634cd3900e1afa668c5cb0dfa1a82667c07f00a203dc08b4ccd8a2214742154ccb8c1e165a664c97b04661072653c3f70972040c3a78751041223cc25486730615250664c88d48ceb12f434786ef09f60d4453b4547863625021c7c43b08e90c461c7833903a60982183c3070cea0c42097c12f0016001c2148547194e0ce25e1c5af07ee08244068bc30951241e1738906998f18343634cc58f321ffa661c5f5197e264c0744cc186de14bc3654cbf8d1a07b42fa8c9c94fb0db453e4caf81f2326c0358c99115d328e1e083c305ae310a64dc319110d32662d7862f0dca2e9a647c2090949323622d8558948b16ac2ba8a4498cb1a1462b8c12854f0a9c4084c39879e0f5447d4c2f87a21a2c2c64aa98a7a321c33c84a49023205443145658bca2aa2153c5cb00d60c4c37f82e90d42159415386670cd610fc239865781022042153c6570cda30e404082a7185d30e631f842708e6204605088448caf177432b863f10220204617c9e9187208e25c0c6670cd610fc05284728acb0ba42b28239047e008c02d808105d611c431f85dd0cd9159617488110aca11c41e382a5042e002402d89ca8f8f19b43e3866a8f9b1fa43e645db8c5609242ed4b6188f214240648a4c96b3109c6574aeb8fd22022544c6f1033e11645c04a3b8bea07b451d8c9c93a31afc42487d9100a2d62360c87306d70dac44c46bd86b207b418744158d161f5a0b8c8fd121e2a2209ec49f093a110c1f9411f847231cc17940ff8be22d8465040fd8d8219bc35e406b80d61abc45586a310c6173c189881511721bdc1b18c9905ce0b5c0b8406b90c610542e78c2f062e205464685cf062614f464788b108f203fc066868f11721bdc4b889d101fa1b9445b82e91932328c4558c9b10e60bd419e836d032613f457588990faa1f7c104811f05ca1e643b389f7061e04f407781eb00d6296a07ec31301fe22e437b853d13ba2d7c1be862f116e0ba465183c710e6061c07e49d188f2215447e848d09d627446324c8f8b9e0c4c26486a112e21b7437f88b9191e22dc45a85f1172103fe25b86e101fd2b0e25e82f5158532f62fc89fc9587033427d8ac2985f218c2e788b3185e20525c8c5a90c5e2e420b8c9a102e2021265dc3850c6e1b520b8c171078532e624480d307b932de2f28650996b10fc23b43f587ea11143364b8d833213f45c64cb3899a25ca321c4af09f61a1c29e86a310921fdc42b86b70aa2190c5af40ff8a7a03fa617c4cd185d32be2148532928b1a142f88b6c919f1a1446741018796261a07fc479195e040407f894514b103f627e80fc99630d4c4d64caf896e1a1c27d80fc94971a1c52540fd8aaa) (ReplayFast.packedGroup 6 0x1e9c27d84ef09fe0c842de85e511622594431896f158e130445742018dfe0f141748887017a17fc272879512022bfa093c6cb02a61864215807b024e0562031c2e9110e281c1568899005206f4189813111561bfc05e80fb0642218c62f820113c60c1c45a87970f2a1f743c3890100c6003407180271162056443a8127115e1d84459822d11721b2c0a989fa845b13ec68840638052226407d8007016e0564031807b04da11342ff822d117108062de825d001a080405b815900f6111c226859c84bb00b401780270b3a05643038615024e10aa098c9a10262268439f8a06837b00a444c80fb04ba22ac4d081bd077e0f0c0ac8337055a0ba416c86dd0df2197432f8063004e01ec44388b9084e111c351826103a6167445a8359092d097612e83b689cb0bd435e425d8d5e00a444c80fb055a0ba450388870dfe0f0c0bd818302b2018c013807b088e1134220822d0ade22e4459834b0dc2097424bc6850bfe078c4ca402981f6055c014849702f61bfc1e14497940e0ede37f83c8837b26840928a07077d00a607d8157005226840928a07026100a601480fb02ba113411688b9113222ac1a581bc845b1be466041bd91560c4c07d815d00521104226844700c6055c44c822d02f61bfc1e282ad05d2221c34481bd18be1e543c3826d0bfe097668788b4845b281c042802b02631bfc1e2402b876e0aa4334402981f6055c08d815d113201ec003802b0052281c37f83c507920df44d08313115604c468186af045a22e42148c5f133908b65cb8a0f116a26bc0f682f5125900a607d815d005600a40ab8063024a049c0bd8d0308561bfc4558899078a0f0c15682e90626221c0a988b918be0bd434489270f2a1e1c13685e50bfe166c45a41538c121b2a0a7c6d7052a1b4a07dc22d0dfe053c49280fb09d622c42148153092e09744318c9b1a3222cc25e84e511320d643708a7689cb054c68c88b3124a053c37f88b109d603ec24b825d10c610a444382e316ca139445586e116a113964d0807302aa124c272844908550e4608d872484bb0c8412e83c9078622cc50382e30722278c1fd44978852221c35a85a70b9216f445788b507a21ce4431832107920f0c50382e319f60e4444c84ad170a278c2ff89d088530c7c689425d864213443504153884e249435a84290a62053c37f8153116213ac24b8c3706420c7c34c8863184a221c12e85df915e1ce445a44978d4622c417482e3110e22642f088af0bbe12c42d985bd092d178652b83211849177e171889905d2221c45888af096216cc12e8497916a17fc1e889d084bb181c5a6422d8dfe053c492868909d614842958d0d1166054c12e86e10d462a94116884305d20b8c4a48b5f16c618a445a85bd0c0e25bc66b425d924a148445982ed0dc208b637f814f078a0df44928d0d02a6148445984eb045a210c4a482538d462772116c6891549054e1a48359115622641718b650c16096467a89a0829f1bfc4928c430352281c0dc88b30dc2050c0a881b70d121ad42758153084e10a4298825d11560bd44d583491086213c4a48799029e0df4574414f8c72109c1e08313061208b412985df029e317a116c1d90c720aac13e889918be07b411688b512f62e0212ec9a104ba0cda102c5c90b9622bc4438c9b18c5054e4928c430352281c0dc88b30dc206cc4318143030e13ac68688b1097a03340a985e5040a1d443fa855b089e125c33582a905460f0419b831311560d2453b4497819a17242e588af110e326c513420591fa243c5b64153924a343445881b310c606e445984bd188606a450386e1028605440db84eb02a60814131c6690cce1724239420585520a8c1e08281066e0c4c4f18a7682a7310c0d48a07124a10f433482a30896345a0a7c6690cce173423940fb8dfe03ec13188b91a2e10a421388b9040a03ec44c80bd09d6053c29880e301b6125c00681d304be2f644558d111169053e10285e10bbe03ec44c8359017a13ac2908ab11162053c189831f0642218c0a98c5f0fc1054e3448cfe829f03ec44c8359029e0f241e182e91342054c4554d179a1a22c468b88b31a331454292842a9a2f22641ac83fa9a2b23f45284d1385d20f224d1c2e9110d081607d820505d20b6417683311156278c0a9892584c622e20a9cc5f113202f427586891a222a040a988b50f2e17943ee89250b7a165445880bd09d60f2c4d14d0f8b7a1652102c0fb1132052405e84eb040a343c458852d092e343445c83391156344445a86070b3534461ac85ff03da054a687c0fb1132053c05e84eb0d1e098c45c83590dfe0f24189831f0642317c431830719ff1e5c3ee8b5284c71be46224205817a052407d8205029e1bfc67f8263079134362958519085533fe005802d0dfe0f2418f83210406039c492c5bd092e1652131c02d063e0802102c1d9113213ac2f2820511720d640a98339115508162248cfe82a71aa4344892481f7054c05e84eb05c603ec45582050bca186c30b88b9170a22d4342826304fa07641a489259502245c35f42638c3622e430b88b50d0a17940a7824309d60bd41a486bf0dfe210c5b2879b06fa0ca2102c0fb124a0b8c0a7815305020a140e986ff16ca0f24150831f04c608142f08ad081f72494171814f02a603ec140828504a2096412a82e30dfe0f2418f82050c7e2b4207dc5e50c36)))) (q (q (ReplayFast.packedGroup 6 0x95e0fb82570b2e0986311842a84bb22cc110c8af02bf326445b41499122057c446413f84aa03ec1b2825d044210ac3ae833906fa05ec2a4826104c60cb4136828103b218443058a83065a0a042f2814907960c44151852112c604fc2b686dd0e0222e434488b50b22201442489fd07cf0d4445642a386220a042f288b90d121a8c15188b50b2220041dec949076f2774459434b86a2233a196c14b028a1272131c29b04c50c4618885ad0b6223a2188c8930b522252151c6e111cd09b612a836518c209f4131c2d30725052624c8149093d09861f2826084bb095407d8365045a09740fb8c6104c20fac215860f06720a0c0bd892884c307dc24c859b0a56183c215425d845a09540048365027a092424c81490671092612a836500120fcc2228443088e0a04051829b05a60564122c17b072508b61b2875c845708ac2db85bb11a908ae47485b911ad08861f0852b093108161f380e3093d0806063819112fd07ae36384490d9106f60208a6482bf326444a41278d1223cc48789e50615033e067881a81f70d9409589e0812f0334246407184422cac366402b8c5e2bba014c029036e00ac4d088ab0d5e310c15482a107720df40dc88b30352281c07d80710bca1b2445c86e106921a2435c884312922772038c6af11661b2c3348667117216f42e485cb0dc20d2445a847316c601e4140402b805206e445980fb024e226456688b90dc203ec0148187036606e40d48a07005601c41de8097024e22640af81d9062622ac5668b8505ea22e4344830911ee21243cb87570f1e25244598863036e2b0c35c88b10bca06f43148b5e837b22cc33486670d3e17241028473017a10ec24d415f959a3412093c0fb005206e40d48a07005601c404b826503b20ef418988ab11660c7c10182f5068a16f40938b970cce22e45c28629141a1e3c3708c1c812f00a403883bd062600ac45581b901f60bd404b889913c60c7c4438c5f024e1b2c45c8a0d0f2a24040a98a431169054e2ff8afe824f22ac17a83bd062622cc2f286c911722e143448a0d11ee212437086b8812f00ac45582f500e203ec56688b9069203ec56688b90d1200a41de8313037206a450381b718860c7c4438097116a079c18487951202049c098c5e515fd049e13f8a210546098a04bcad10c2e0a8c13f406389f62d42015c02b06690186335843f0ccd00ae0148c430352281c0318899037222cc07d812b00c201c41de86cb11721a8c370831f06b2025c33385bd0055025e351863908562d8c5dd88b480e300a40d48a071a1101860148141025204ac09f8c430352281c03181b9116606cc0db818701f6341c21586150c32111445c86ff07820c4c18f8c5f0406018401989de80c3218c01a80610f2222c4264849a80c7094419b812b0282017e0318280805300a4038805f00520b8c07d89a100e60564249812b00c718743da405f81f600a456688b905c622ac5c2868905ea0d2402f815d02ae01cc08d80630dba0f141e4837d02f60c4c19580850f3e0aa447b830908522b44443807583ce22d2031c02905c6018c18983b680c703ec02f81570052057403988ab159a22e45c282e300c601c637f8b6480c7046c1a482f50d120df40bd832b010a1e7c3cd82a111ee210c18486b903b22af202fc02901f62b3445c88ab170a1a2417a8349017a017c189891500c601cc17186ff078a1e3c1be8079004e25242148321110e218c03888b30ec222bc03a88b107e21ce445a86171a1d01d63b084c50ada060c04282a915a230b2031c8f710921e3c3cd82e302b2046c195832d06fa090c5b282810dba24ca02fc02905c60eda015cb63116900a601480fb0056057403a815705da017c45c86f902a60f14215812b154d017e01480fb0056055c03f805f0e062434273854880bf1a8c01480fb0056057403a815705da226445986e10dfe10a41e283c9110e0df45538313064204ac431842b06b21a242e9807b10ba21540318799121e032c493881b182500ae01482ed076e1bfc68088b906261a8c44c80bd00520bb407d83c506fa2a9c0158159016e04ac197805f08d211c421588b30ba61b84031807b8d4601c637089dc80c71a241ac885d10aa1e6448783070616304c0f5881a80bf02f417680a900c6043401088b501ce00340388cf900bd01c60fa822b03ad00ae189802905da0f145538d0111721a2444c8359017a03ec03a8071028a025c04d8063116a01ec01585e50c0e27f4215884f025e1e64006831106720c1c0ea8c5f0b8208ea03dc2ed078a2a9c03f86e1116624342b98321098a039c097854880c70d6418981ed060e23dc42489ad0dc222cc2b9842906421d84262888710c622bc39c88b0805716f4336402981f61bfc01486c9117100a609888ab11320d2c03186af037a0ed41be802906261bfc05e80fb05ea24543c7879b0656046c0ac802700f6109c22684410cd200ac31f4063913200a40de8313026222ac37f80bd01f60f1415682e9140e221c031800b0012049c45c834b18be0c1c3ca871f02be08b406f896d10c622bc02185b3044d057e44c8029037a04c445586ff078a018c07d8a070012049c45c8b8505d2080445a8c5f02be056403d8447089a343a116c32101cd057e45980bd06260d2c18388f710921e5c3ab878f0f361a2417a8a0702be0ba4443811b065a092412286e1154a) (q (ReplayFast.packedGroup 6 0x275608c849f004a04f24e8c0dd167126ee0fd89ba933f0d9c363492d90de24b4442499d895e12d4468499380a6264a1d1c18d0745264e0d88118931b2dac35c496d921e2a924b0c511152522f647083491179189e313830892b7231c19f88bc92a3240c2c7446388c615421f5c3eb085525362f0830891130cfc444433189f61bac1984941882a267c486493391b6149c43d492d8a360512494c2c1122124960f089989223067c37883b2921b12fc3484553998a154a482c51f0f3d23be2d685ab1119239e0cf895b0759232654587551109222e482830887cf0f9c45c43ed8c4607fc1f6859c90eb31b4441835110ed20de36481eb0d8e08b4289842b0c2221c23dac02109351e9e1b48960805f1264017849c8f3f126424e89b516e90cc61988ad68f270284053823e8f0f1e4c184473f86922d6a393c5c90d411c96498830c8d3b23a434e88d68ddb16dc2c4469f8bca21240eb469d8e72237a34ccb131152185c47646958de62202349c8b9116214b4439442f8aaa10bc2ac4669870619a2348c3d1144519a619f83ac8cbf10544c9864c8cbb1bdc1b186c68c7b0d9c36646398ee22c12313c1df17fd18661a688ee8c2b06842f9c2cb0765142e27d8a7689cb0b042fc86b2892f0fdc25240fd8bee03f20adc07702b5121e2fb850b01f9033e0678306889701dc06e815c888f19e450c4443833e0b1c18c85bb00862ec45ea443f98822592198c9e70d6d0b763518823104a252448786d309b21aea16ac5f30f9d0a8e012805884bf2b043f0424583c20c1a10ac34f162d07d60d0871883af0d4424341d3867a0f220a5c1e713d62bfa08fc52f01f7146c21540a39172028c1b4822d0c82002c07d88c9113a047c1be8a0510aa200c65f814b119503ee18f86f701f5028e45c83970c82047c051814b83ea02a4630861f0c1a0e4c21581830a36316208fc00b06d20cd4199812b03a6075412f825b085607ac34a8691023d028e00586e7072e0da4116864100120df410a86cd0d9217943488693029612641e584450c4e097c19c8125072631840ec88b50c5e15d42d482450b1619bc051414b8bca1b9c1cb86410546075c0a542a3994a106c4c680a119690856320821506fa002c1cb8369045a14b4297851b135e10ac12f83390bc604942f2839318c2076445a82458dce18bc64e85a9100220144a488270db2193c160853d114508b637a89d4842b0aa431e41d78b5218bc0eb82c1186a227c20a8805104e228c22c80e883af16a43278825100604344508415113d05ee160810c82972504471410d8bea32fc2d48aee81f70d845d289a1194502a60fa894c80eb0d4c5eb89111359017e0b68102805700ac64e400b82f6109c122813f06ca002407d8255029609b4005805f05a60a0413e844b0c3a10fc0ec863b00ea0df44d081b702ba039c27286dd116e186445a40a3906e200203ac25506ca052c169827d03a205ec140843f089604fc004800b19560aac1988c430152057408680e680bf05ec122836501f609540a5826d00be08b403a80a303ae07cc16e8283024a125a0ebc05f110d01d612a8a830502222c30e81d680bf01d402f88b680eb0d9407d8255029609b403a813f06ca03ec12a814b04da26bc12282150502179445684431169085609f836501f609540a5826d135e09143ae8c7906fa028c45686ed06a231a43d588f3121e0c24183844713c905ee1b280fb04aa052c215875d067204940bd82810bc60b5414d863c82f70d940a5825501f60ce409282dd0eba0df4122826d02f60854151889311160b4c13e81d90d461b7c30a8ca085470d940a5825501f605ec13682a306ca076413e82d303ce232a151c21501f617941b2814b04aa1d741be8245027e09b4151461999421a8c30acc1910010a8e45a89af193a20044a486a30dbe2b5210ac0fb0856182c45b417b81f610ac305821506ca052c12a8339024a0b7444a83150546091413688e90bca04fc188817a890f1b8c4fe42a381f610ac30583650296095419c812505ba0854136832c842b03ec215860b06ca052c12a8339024a0b743ae826d048a08540ebc3970d6a075c0ec827a83af09540eb421586ca052c12a8339024a0b743ae82a303af075c630821485470d940a5825501f610ac19c812505ba09b43058311048a1bb41cb85e50eba0df40ec82a282f71b8c1a889af02f627b42f08307090e22c22f0c79511ee24044248a108b370d441fd456f8d46254463444e5878a0f2455d89a08927033427d84bd0d6e213c42487990fb22942221c4930885091607d8245165a22e2250c5b700562bfa24bc44902b1124e1be875c848b0d9412a814b05020b4c199829b048a0ce2234c0c50e1511363838726888f02f4275815c88870d442db86ed18ce1eac401890f1421052e1b2814b0eb90b7654182dd13b10d2e140827d0bca07642c4432d95662252151c6a315aa09ac42a82c710063284465427b9126225c44a834b111509b60fb8249050505ee344835101fa213c3cc830914c622d202fc25506ca0ccc19c817b029603ec16a805e84c7224416388e484c30f1434e83be84af190411585b51125092630782608297095407d836500f201cc21589a1067205ec1c98c61055209ec2f141458c2210aa09fc25501f60d9409f833306721314264869702f6098c12b824904ba017c0a581450941) (ReplayFast.packedGroup 6 0x2f424280350016122400683cb00ee00cc199836904b209d408f86cc809b079c5d28369031a22dc374804d113202bc4058cbe831b1bcc5ed415b8d161ba40ad88b909f627420adc68b0dd22f640f383a3113222ac1b8800b131e22dc16385b7031a013427586cd0c4a1844215812b02b6003406b881d0672055c1508392809b002c1b88555009a061c00680d702520ce40ab8259023d063637487f30ffe1fd44a487b310061b5c36c83b10d5a18c40d08a85031a1cda026c07701ba0dc44c788b70aaa15445418187089e22bc0ae804d023e04643088a1b133e00c434d842080e3254c038846991721a1c27d86a3070a0e1c37483e712b20684582873713f6076c0f28cf3103611a40fac47d14f101c65d2837d01f20da460e88b703ea13ac03887bb825629aa0fac4790d1e2e941be8369103a0e1c2bf81f50fe61ffc3fa820911fa27dc24680c501a602ac3a4870b0392076c00680af11321e363c68b0283eb11e41c283870dd22c042aa8a8303420e740fa8bc70f7628a442a8a1894531a3c47e8cb9149d254e3748953117213ec34389d1952e215448783e71549254e34786e917b222641b88621074622ac366898f09d6047c45b847904b20b1c2f186290db2254c42a88af11fa170c5b3848887471ba435786d7074621723c6c11f03fe01dc50d407d812601f45e8878d059d07a60f48bb082b703740ad4877809a2742046c08d0ab5140626588b3145212b4554887709a614f446288c707ee1402554ca2909a612b443981990dd222c445784fd0a7a15543f9820907ee2aca0fac18d03e928a626588b318f6221c45688b11452166e2cd88b8945322c423c853d09a622bc2568aa9070e0e145d28369185a22d41e885b90dd21a3c5148ab50eee1fd441286f3116e0b1c49a8853179a2a0a616c8af193222dc60ec6130de61b1a057c34d0d1e1ba43d9879913160c2418381a1015d2aa6269853d115e22c4374868f17b22264554815f931e057a41ec34d107a2b8a60cc6a3167e2fc21c9c17507252ad634786c70d9217942758ab5188d302e58d88a297af0ae45eb4bdb988a1b22554c369155222aa5ecc34d160d2aae310899e811f023c5554bcd808233a25d8c3d90b192e961c188aa81ab0bdc17c80d4974707b418349d187d207fc4e84a2b8d1628aa223c447094d05ee317817a971b015c5c2c3e50b8e10725b2c5cd16c92cae17a8b2a849f0c54127488b8d1a19ec33b888a970723ac3c0887e94cf037c5334b7583ce290a5b6c68d14012dae1d687a90f56252447989ef06112d96237841e95830b1c56d4789817a0c1a3c2c16d094d1e061a783150dd21a24539884f049f1ecc3cc8ac0802f1e044798785069e0c5415c81e1160e249c1c28b0505ee0194127400383c20ae434483150dd2262c0d087370efe000c42789fd187a26b42fc8ad68007000c3cc8789002e0c1a1d1c3150dd20e8a5b1c315069a07845718b1592fa0c1a1d1c38307452b061a78ac701872b0417c80c2958f0acc56183ad158e0eca574c42f09e2259200bc017049d2b5e3748ab905661a243518aa50d7213fc277860312ca06844c54067896a019a2dfc5bf12dd2aae049855880230ae40f08927044e0c1c17b82f900210e8e19f82f50f661e643d083a307592aa6374833f15f621743d987990cd20acc55c8aab1401288629d8b1493170d3456b476f944219a23a6c47907a2302c51f46838aea28fc3f686828a031a3c0688ba2832f1c2c3b7821082772524104898b16c62362033c1990a7a0fdc374806710ba216c3d987e90ff60eb455c84ab094a065c5744067833214f41fb86e916ca12ac29c84a5155219e42408387070a2d7c07986330e921d343ad87650e76048c2808067085e04ec3b387fe96cb066429e86e90fd608243d987f3075a2ae42788197085e0e144b28bc70c662d7a5b1c3f71551086e345821a969b15d41e88ab50b192ce60cc8c6e93f314244fc4b2b973a280258dc371131d086e1e8821a962f1a8c29e86e9154a2564606884d031a06843fd896508a215424f2c68f13c9293e34788f311fa293a583c2b907561ea43d5894911e627bc4934aef87560eb4162876895d312045ed8b04953704a454d808495cb184c2df859695c70d3415c83aa95bb06641aa8c6e95af0ae41d94ad189fa034454a424d968209320cbc19719192b1e1628b04958706240ca8714958333cc0674abd83c2249c61e830715770bdc17c8ae295730e1c5c14ab38a7a2f32067c0cf06110e8e5008a69075607941d14a2987a2200c47e81e714512aae55c8a68945b0d4444b4a298b1a28a451685770af22b92514c3d1100623f45558a28956306342aa493d8a7a2ba449e89f695071b9462a49c98d1e079c1e889c8941f1a3c5074a6587f6223a525c85d10aa1e644018c4a94870c545978a2192fa280249cc62d15b90d0e1a1893915f5284635185030d122562507c47913c902be05782f701a62c6a4a6c6891299282615c8b0693f3034435189f90d02292a4f5c1e113d527ee35183510dd213ec35d884f0f32210c4a48309060e02bc17b80d30e161c3c39b8b050a82262a1d1c0c5074527ae18a8a0112fa0d02498c931060d011620689f5008927960688b8c93c7144c215498186da26024f0c33d13021b1c364860d1132047c1ab887287df0fbc50449df94c21ae24cdc1bb1335))) (q (q (ReplayFast.packedGroup 6 0x12f4066831711e623f42ab82ff01da1a3c25e80cd1176067c18b807d0f5a1d4c04b84eb09f22c0c36688b50bca18442c5842b0a82012203ec0ed0d1e12f406688bb0dd2067c18b8bcb00fa13ac27c8b030d9a121445a86110a82087c21540498256012203ec19f062e2f2c37484bd019a1a3c03e848d09161ffc33c801f0e461b5436b81090c5a150425d892a812f12f434780968a1f1eac3fa8a210b0613e422b855a843f04ac1f0804881db1a3c25e80cd11761ba40cf8317058e07940ed89470f5a1ebc3a988131462042454a821f09d613e436685e50b16193c076850e8b230d3444c458b8dd22fc42428469056e15345bf45838dd22f2c1d884850a8222fa1ecc19f097a033418b86e90d1e23cc47e8199061a155c27c885d10b61c8c3f487fb07b204222abc68f11760c34528867b13de13e436a854117e1143e38b89388a0318bc327444d8a5e1894366443f8006218a0ccc8f31a29025e23c809680fb033445d819f0dd20c5c04b81990cf201f21ffc7a9129227ba1f0c6e90e9e1d4c4a487ad0fee10fa024c1ef097a1ba4066819f062e042402487a912922ccc1f04049833e12f418b80cd021228c40f781df0dd20ec45e583ff10b61fec5ea892b009203b422643ff83de12f459988bf07c21fca0b9c2f902e501f603e86d487b30f6400a43dd90360c221dbc3b70a1e1fbc38986ab0dae1b542a086350e75005634082f705f2288c00a87070f6e0f741ff8ab287c31a4451180490b061ca417286ab0ec90f6634082f705f21a4451183d90e161ca4024853d18810ede356853b0dad0d0e1568c888313062412941c78c5e20344a48bd282c31a3c37386af067e28cc56d885d05960adc3d987990f420eb41858161038d000e00188b2840f17141918746838f03443b44003800622b209dc923122e26b2057c96d10a9000e00180af0686132c45c83e70d12071c489813a838f02bc00183430646132c38285cb178204ec02b841f170a1964331865b191208fc1038113124203642f1849d1a1a071a09dc53d11721a8c37488af096a0fdc59c887301be12742758d0d154a174c4218b17070a04ea1a1c0af0006132c1918a7504420c8c0f9c4cb00ae173c52e841f07c207ca146cd070855094e39b8715189a033a057c8b1115a02bc2cd41f5867a231c1b48371115630d456d41f388ee0204053864b0f2506c6306859683331504558407d8762156c146807c82e703140fa41119402214457d40af80060c8c45686e9116202bc44c817314ea22dc160811110e6066445a81a18c5e04320ccc8b1095e0c8c53a85c50332015c4d881b11326035c667417391621a3c25684d3115e04444398199116a07b40b94199915e22c464c83f7116e2acc60e893b06d2215c57d88aa82e70f442ba83f70b5616345758ab282bf07f44c840af916222b4057814390e60446374853d095e283a057c003064604444a788b514ea22dc458868f115a1ba435a80af0286003405188ab174a1abc17a83b708f221542ba874282870c8c02580dd027f05cc07b8114822707e40f9800c815f000c1918a75116e22b437480af01ae22ac5d286af076e14f4257893d10b603ac3fd81150226015c0c38bd5115d044645888ad0dd212b429e847913ca21cc269837102be22ba06ac2d11a15000e00188b280671a243c34003800622b200bc58b0ce21642001c88718f2005c001801191721e044394003802e00cc37484830a0203e409980d506fa0e0c1c38385174a0f9c45c86a30d1214f4088889900061eac3d688f3121e1de400886b9196217942fc88b5116e16fc2d988ae8223037c1b2813f093a127c686881d04b2003419b802502f2050c08840038d121a8c37488990006262c3c788f7034225244248a1918ca30f456b40d58066037c00b85010dd20f9c45c86a30d12094c42a890f180a1aea001c6891132317c493800301aa0c1a033c68d188d005e4438c79006614041a18a6710e61ba45d28199069e155c3d48949070614f407c8067115e005c337868d143222d445b86130b7d005e3748ba503320d3c2ab87af10261eac479838301862c1400b82c511320d9c4c788b70b6218bc58c455793160ecc44c82c706ce0e8e4c788b6868714f4374869b11320e8c45583430aad1a6e5ec8ae30cde0ef61de87a8874714f43748367131e22dc1d181990aaf299c43944ed8b8625ba1a1c6e9068500ce4568033110d12165f88bc70da911a636c86d70d5a2fc221fc8bf0761108634780c510810e4e1b88aca806700cc45883930a76150421084fd03321ba463d868f069e03444608a09115622641b3898f116e0b1c5d7897f07660bdc17c81e50f561c443b1875f024604e21c9c39308431e0445c43a3858e18bc58583b0872713f40cc86e918f61a3c1a780d1049e230450487ff10ba22ac44c855706ce263c45b82c708be2ebc4bf82f705f22c744f742a18de61c9a0adc44f151d047e474898f114902be1b480d70252207419c825904a20e4c0aa815700f203ea038c12919b210aa026c3690f1900ce45888730a7a31e4257850100e222d40ad8469174a0da40c688b70b6e0b1c1c283870d161ba40f3803309d613e427686cd0bca2a844178825105a1df440187fb126a179c21f403383ce2e941b4818d116e16dc163837d103a1a2c02687ff0fea1e643be80af11fa200c52889351132) (ReplayFast.packedGroup 6 0x1f82025c8b9110e071c45b82c70d0e0e5c2d8862f07ce15bc3598385070e0bcc343822f10e618bc2d882c70d46143c43184d1036a0b743d487ab0f5e252448788131432012c35d42dd858e1a1c35985f70bd208bc010850f0a960ecc14f80910112194c417882505ba1df43e4822703ca33cc06282d482cf0acc1d6816715dd09ee51688950c5e225c35181c7072e0c4440c889304f61acc0eb81ef03be0b2c15b8843109e25243cc8c0915a90b56343890f17e60b52181cb57143a151a17fc5b10ab50bce16781e503b60bfa168c35309c9058617a838302c10a7e16382b318ce0ecc1c38768853318e4108422f8d46093c427822e852f0b1c56c42798cd619b4304863e80430084135c3971029071e37186e711d90696367859e80430084373850f072e218c63d8c7d116d04566708be48043322c13c850f18fa22dc01082791916143c63e84d106260e5c0d285c512e61a8408a88af00ae297420f83e908da159c2b18561022e04640bc80b501ee003427480830152272c12482f2822b22e4343839709620f9c08a41a58a1e0c4c24189af116a09ac45c89b3034a173c45741a5890626bc45a85af07ee071c3ea8801096216bc0d24279872e31ea114c5c1173106962ba83d119be28aa055c5450a8611e43b28aad0e9227d4055871b0f7904561fb84790d460084287854b0c5e16bc1148bf9022a071c57085f70ed61ea441188430a8a08bc5fa83af0ca602440d242718b9a25d2135c5a90be208a2120c353197908be3438355125d08a63518c5b074e09aa103c4790962125a0e8c085055219aa08ac6a30d0e16bc56a8c5b10aa17dc2f4890f0eca044e27986ba80430c4c28783970042204445c868f18f631f426889b3116e173c2e288af116a12c467283030e99012e329853709d615aa010c38311560e641cf83a106fa0c4c2878483072e1ad4343881118f631f426888b7004209e40258113022a015c4578399073e03742d788b518b607ec6484115847e04640d681b5052e0b441bd83328227120c02586b504e202e60af81fb016e035c1bd8334809709e411e804b0531008626886b506fa0e5c010822903a2046408a81ad036a0a7c19d83330172044c1bd41d183a200b40068921016e0cea010c483004231f445b8207048208bc14cc057106a09c2120cc7d116e134408c81ad0532090413cc5c504e1081e63e88b70012081c138c0dd1169008663e88b70d461a1c1c3837d09060e5c05e802104e208bc02b88af106a22d42f88a490b6a0f444fe845d08a625144248bf10fb226e2138cc7d116e1ad41be83971242037445a85c50b2e09040a3833304f20dea06ec62f0b522512010c0bd0d0e1ad406e802110e6142435d884f10921d9c4028139023609c42e785c5115e22d42f8841484e3090419a833b04e20dea2c5c5f90b0718bc359455b8d16155e0f185f50055143e24184f9872e004a133c6a30f3a243c4f882670d7112ee5438af10209063644a818d10dd121645b818d10e50e8e1d1889888c719bc529444d857220aa21fc5e50b2d10b62e5891c811b033425e84fb03321fd40ce808d0f210f6638c8ac90fa6118a148c2910b4106c62e281b0812b25245024013915a004c458406f8d46067c3748c03060e1ccc58280cb0f960b1401e87a90f561ebc4ae8949121e2a9460984ff187a175403786d30a9a02521dbc1e703c2180a009c01311650bfe1a880cd062e1b9c2fb85e905aa1eac3e58bff12ca23dc279884915490b564798127061613cc59042cf86a21a8c06683170dce1f844bf88f7033621245528b3f17e6307a009c013087e0c5c33a88b8850b0da45ed4013802622c20a1c7b10ff61ea44a4842f076e1552076c6e7062e10b41c188f70f5a1862026c34f069a0056605887c802722cc374843f033e28dc455801306d2050a009c43f0dd2067c25e80cd062e03b4009821f002a293c024c7f51285005627584fd0d2a1b22009c14301da004c1c2838706fa10fc374819f146e22ac25e80cd062e207400a87ab0ea21fd441289110c2a24a408482ad058e2264005800d110e003c0268077022624ac45a828508b22f542da85e50da2193200ac0ed087e067c25e80cd062e23cc47e8a4f009220ec3f084f9125207b43d487ad04121d4c00a810881db0d3c1a680ed043e090e438898f1101087e0c688b681db004c1cd834d069e10fc374819f146e22ac25e80cd062e087c3a887f5104a0424439837d103a1ba425e819f01da28841c283871132002c006800f009a090c45a40ed88be3104076855a84871c641218aa110a60b52121c5b50b6e24aa10fc34d069e012443940ed89d61b4465b86cc809310fc374819f146e22ac009837d103a12f406683171132002c226800d001e01dc02481d914361eec21540498d1e23f445d88f303320c3427584f90cf619fc40d86cd06661f242f282430c5a1cf2009c43f00920cf40094049833e0334374868f18d62eb43d4867b1292321a009c34f10e6004c02440978f160b3a024c3a30b21004e21f86e9033e164425e80cd062e012442e88550f661c8c47e8bcb07620424163808b07b2067c25e8317019a04240098a31012e13ac58188b500fb077c3984049887e12f40cf86e9146e22ac2c8844d062e0124165845f07621ec43fd855b09d61b342f2862f16fd0126374819f097a0c5c28786e9069a)) (q (ReplayFast.packedGroup 6 0x65452b406d896622bc01086e306a229dc27980cd00da28aa0cac46b083609c411a804f07e9049e287801b18fa218a00fc351003e0d44351812715aa214459140ab916e120c4d780ab1169049e06683510d4618bc56a885d10aa1ecc48781270756092c1d6418990362ffc17985f282e30c8c43140ab815622e20b0c7b30f320eac1d682cb056e0622055c1c70156006a058c4b1145502ae10c8351009718bc2f886a313fa233c06e884305960adc4068949158a1b540e582988037006c443404786ce267c1d3861113c61b2200dc50f00961bd41cb801b008e03e45cd850f0036012c02380f9184a1ad401083110d1e0a7c05888ab0d5e0e0c17a8b2301561e3c3ca81e70f36240452189f1029615d42eb8b2b03d2163423d847d07ae1f3c2118717103e091c30240b18a1e012c14f8047019a1a3c37a801b01f2309401080b111d20cb43f087970f2a1f744808aff0bca1b14098c4eb16a502c628786f5035a0a7c01080b1116a0b1c37381e7094208042f2899f10e102c616386e703c20bfc100887e81572b0447440478096143c37a801b099a0e5c02385c3015611ac6128c1d0c262b9420f86650cda014c13b829d05dd02ae45b85b102c1011e287801b0906011c0558c24808f012c287801b07f2008402388ab0d1e22d40f38a43116d011e18886f5035a0a7c45a80b1008e21c4440899f0dce0b1c2f284a0808f079c06883070f2a240402388a70262267a023c1e701a20c1c47b87ad0f2a240438f868f0dce0b1c49a897f05660654561872b008e15d40f440b18d1e0ae405888810dce155a058c1e1053e03441838795120232fc45b401b915e143c025829f04be033434786f50042120c25f8739008602c41cf822511560bd4536819110fe149c1c9825f0042143c025829f019a010c34784bf0dea1ce40588483073e089445582f514da061c07c86b5032221fc293801b119216cc0b84225835a0dfc43f83671192301a058c043097e0a7c066868f01f21bd435a848306060d5445582f50d5e2c8c1c18a6d0f1e1e5c3ca818703221e6c3ab871f079a0cac08285270162006c2d9817107520894679820f05e50d560d68aab06aa2204492887086ab010c25f868f16ae301c3a981e10f5a229c37385468607120c34e86e713320c0c1aa88c8845f0cf411743cd958222021d7c145113d0e9e29186250d95097e287804b0042120c12f839f115e16cc14f868f0dea22d40f383d10aea16344058799060e280406888ab035a21ca1cfc6f5176d0dfe36386c903d618244f1425f8a1e012c010825f10c6134445b837f115d0e661b886ca86ff16ec0b0c6e70a1e0a7c37a80210a9618bc0b088ab035a21cc0688aab11322d8c0f08387070a0b1c373868f0042143c12780d1105e21744bf864f0ca6061c0ca85fb089e2f1c49f857084bf0a7c457822b116e1bd42a5825e86ab1fc42938af484bf1a3c45a81e707a2097c521880b1156311c41c85e505ab267c44c429f8dea0cf41a7834d106d097e16386e70f661df4127829f008224d2117c6c70d9207ac30689e2835b149c4eb417180861f8441f87950752226a0b3c7970f862da2025c04b1171043e2138bba80db0d4437186870fbe1f643cc884910761f844fe8cb118ae0bdc17c81ef03e1012e44383510d0e143c0258021090601b40b8846b099a172452b86e30dfa0e5c612841f06fe043c02981670ec215c442784e30a6a15243d98a93073e020c0c1817d05de33c45d241718a1e295c241839701560c920b3c46b0b921bf44fe8aa50bca13ac33686650ec20a740d640ab88d613342e48a570836107c0878c7715221d82036c04b015601b2079c6e31086213c4a487b3152e1f2c15985450e2902ae45783510dc61a1c01084bf0e72010c45a85bd07321ecc3cc822f18d60acc12f82f280db01b402540878d4600cc35d867f109220142c6406d915e1904010850f015622d4036835100421b8c25889f90d461a1c287854b05aa27f4552850509e6021c30185d50daa217442d87b30fd2059c103406d8b7a0d4437184b113f2152c1be8ba510e616cc1fb806d11320d94005891f103a2e1a036c387070a0d4437189f900da05c43d587bd131627d43b440ab86a21b8c343802103ce23bc1e889ed149617f42f680ab152e1514371835100420f444f685ed0bfa12c423c89c9018a2d2c3e4874b07ee03cc1aa40ab87a212c423c838507ee086c25480ab094905c65a5868711e6243c0b885051579021e1a8868716c620f461e8aba80db078415c8387070a0d4435186e30d0e0f2c1e983cd0b2a17940eb8995109e01b43d9808713150e861d6839f030e14543b0439f88d6172437e83ab075a0ab40c38a930ec10e663e2884f16d217944fe4355843612a2179c18b167508be3d9822e85ab210c42789490f66059c54b42cf8086089212fc25f1075092e59f84f3056e062c125401f8c5e1a8c1c18385070e0b3c1658b05003e0b54125c82905961cdc3bf82c10d0e2fd43b28843109e15ec3a0879904960bdc41d401f819a1a1c279801f156d0b7648b8306859f0b3c16ac505096629da167c0cd059e066c1d987ab05aa12cc41942cf870e1a1c1c282cf0c5e1a8c58287190fa6007c5fb85e917e61acc42585af10261184328401f819a1a1c27986bb109e21243cc87d9107626e400f881a845f1e643e5883b163e) (ReplayFast.packedGroup 6 0x15bc228845b0a722fdc4b280f1084d14e629c84ef0fc915be2ac8b8f081d159e290896301b700bc06d800c86771a8c29e833a8ac314f45f444db8bfa136a21cc39310362e72043c3170dc6079c2dc84390086301c26d85610bda0fdc043850d09b212943f5893b0f661e6442b87cb07262c1454b40878b72079c0438033154a0bdc17c8843187208242a184a48ac3075c4038afe89b71a044a680330bda136c28644398b720f3c2fe89ec86a70c6c34283530bfe2d22205c6850bfe3052191c3f70c5e16bc2cf403180620032025c6d10b3d01061cb88630ade166c0258041064617140018c7d136633b45c6839710ea22dc45c86890c5e171445785af07ee0b4444c81fb0b2e17940eb86b310860ab440685a517c50c5628f83148083218c2cd804b072e000c2b78041053e1bd428f8c7b062a042e443810b116d0c5637a84368313147c67c410b8dce18bc16385b1158222ac5558c5f11f2179430f860d0c9e10ac4178bbf0f321e22020c8b9110e218c2cd804b072e000c2b78561072e000c0c488b719da1bf460786890d460d443718cf9093a126408583cb0ada15cc29b844f10e622bc12785b307ee1f14427885d0816075c55284f7152e1b4c02085d508722fda0c4c689062a1a8c1a886e3072e000c31785b1052e0b442b0837d174a226467c88af0ace21cc0da81888b7f1a2435183510dc616fa093cbdf0da9012e45a804b10c6166c1cb80030ade170419188b90dea147c09341458dea2efc25189b5028a23e22edc78f030e2cd2126c2b9058a09322e0c04b10c6166c443839718f6000c2b785c1069e0a7c5bc88828b8316b40f385751172147c225404b916a218c2e08397000631f410c868906a21b8c02588b68b8322d41cb8c7b110e15d42d681e710c6166c1cb800306a215bc22585618d121a8c1a886e309d6148435d856110e516fe27585210d7615844404127824e1e7a2cdc01b1161164648785970bca075a2adc1e70ab515be26880028ad715d4225456786a21a2416386b30bd217dc371824f105e213c32984f708ba2fda2b0c24f109d156e34486a306a21b8c18a85b716b617c433f8a6103ad01c6295851900e1155e1fb85af17c114d634286e30095048621c81208a1f061c67744e586d20d9c4384161869e0582230c6ef08c110a62d58428884f1ba42134401857a10021f8c6e107e10f9e2d583e6874f13041d34343862a0d0a100c31704010bbe2f582ee84ef12bc13b4493895e2aca0b0c68d02c1118618b8c0084a71a34129444b8d1a314a043c689010d10b60fd842c88871b7c60c44298d161f5a213c4b7184506261b2818888471a3c249441589de3032015c5a9005510062d6855687eb0c545ec43f186b628421f3c68b16990f362d7865e874f1bc42214393862e300a10fc369043d0dfe1ad89f886ab0c5441e4343869a282219dc6ef15b90c0e1b28a9a85ff1a142f0414b8d1a052a03ac6e300e908061a7820085df1ac42ed429d8b52330a0bdc6e702f50906371824085331ba455c42778d1e2b4212fc3151315095e3708a728497112449642478de2185211ec6df0c85031634780c4846301545b2407186ca01c20ebc68903ad08a63718cb083fb1bfc21441e98afe1a620eac3f904ad062640e875d08960032062c0c502f30be418540cf8f321d9c067830b026e006440d41718bca193a080c2f7031103b60cd82cb076102e656a8575184101b6421884f12921ecc36a8647075500861a982c11426090200fc2310cd9006e036801b0a1e120c00f86fd004226dc11481fd03d1008600d850f003e31f403688630b8a0e5c45c83e708f212cc05c88af099a295c1388233004102e600d850f003e1bf403684b308f20fe4066868f0b8a120c087802103b207f450b83f111ee1a7c2ca40218d1e165c2cc85e50796075c4f38a22803f143c00d806d0b8a007c37a89bb0042015c43180cd053e1a3c45b86e7113203b416088ab035a21cc0c882010766076408087aa80af0c8c4d9401f803e006c0b88247038e22dc287801b00da00842e280b9072e218c45788b907ce134448980570d46107c56a856710ba045c08c87b3016a0eac0af8342817317141cb837d174a218c45784d11226015c52e841f07d2159c08b811902f202e405a833b047a07540064247848e007e0e388b70042143c2a5801f1171091e45b83f90d1e006c03685c5090618bc2d788b910c60b4444c81fb19c507a608783f1099a295c119827080db01b445a41cb8c36267a036c50f00da006c0e58c7d053e120c0f488af032b172c37a819483d300841e88863097e03344f9880f0fc61ef41e885ab0aea0fdc52f82070b3e27d420386330c6e10c455641cb80da072c2878021003607a42ba829f0d161bd412388ab0d5e0bd4591878f08f20b92123c50f044b22dc373817b008e22620f4c6f510c6244c45741cb8a1e01b401081cb07a20a7c4f988550ea2203c37a88b7146622ac0d680cd097e16ac45b88730dce18bc0bd8a3d03222264084899f0802179432f41cb87a216ac345850f0dea006c43184d1064611e42588ce50fae07b40e588ab0d5e0bd43418831114e03441b88880839712c434581ad06ce21c445380d10e990656266846b04e2106c4da8c76824f173c659406d80da22d2055c2f5115501b645c80ab024e006c2e5850f0dfa0864241806d099a))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c1d3811e83cb13040cf853d03ca224c437888506ce263c44a824397aa1ffc3d98799048e094a0f2c4c103ca0e9c272824284d312e402382bf03ca1a3447182691149011e44888850dea011a0f2c04303c90afe43e82af8dea0a5e262890484d30d9c5c94267897209a2025c26b116a221c45781ed0b721a3402184b90096301c0cf887304ce22ca134c01b072e223c4d7804303ca004c43d82678dea06b20f1c68906a20c6c3718bd706aa2c1c5b187ab05ee0be42a180cb121e1c5c0eb80978c0217bc3e7407586a20c5c371822903da01d442782af012e1ecc0c58c6a83b70d4437181f10bc5049e0f6840a810f0e141c38351062e1b8c11481ed109e025c3d9879907660e4c179406591e6051a025c1e30b8100fe45c804b0082166c032812704b622cc1cb88150432120c2bf83b7070e0e1445783510dc61a24351819f0a7a256427784ff07ee326401f8633010e2d7a093c065024e0102090c6e30d121514090412784b6076c093888683b7096c3718387070a221c45788b30086067c0ed425b897212dc46941db8a7a0fdc2d985390ade2e9c228845b186504b61db8890824f0edc1a883170d461b8c469829707ee16cc09681db0c6e083c09341db8336062c02182f30e6a1f440a3879711ee1f0c424840d081e075c21a8464828f1a241a88317087104b62d9804303b617ea043c85d10aa216c3d9890f0ff630ec61e8086807f1f244b287b9007e116c2ac87ff0fee1c8c3df8c8307be1022054c57b0b3d0196025859b098a0c8c2e2868900821b8c168806511562e942a288730a421b8c344854505ea0d4418b88b702421bf463583ab030e10b42b688990a6e099c42a8a9680cb1714032812d10e6148426286e3116e1bf408785670152179430381d70856210c1c08c58825b0d4437181910bc631ac0ec85910f55019626285c506fa22dc37e842d00ca14842b38963093202a40a3860704b60fac31f812d05d60212032c31710e60644063887306fa1b8c1cb889906f60cd408d843f057e0194134443f870a0e1c34483510dc62c14067884f03ae30f427b860112c90b46020843f07060b4221fc351062e1a8c3718ad510ba21543d9890f18d60eac0eb88af031620a425c8bf885a31a2402088af0b5e18bc168889903f61054439862f0b5e1a241a884d9087e1aca26cc385070e1582191c59b098a012c02080f9072e0c8c4558325181e136445b4545862e064406388c082430bd41c18351062e1a8c37187a90f561e6c4a488f3121e0cac54b891503ae26ac0b584df0182048226cc3830b490c8e2cd84c50096010407c8397064a303c45b80410b4a166c26280410a8a0c9c2a588870646136420a88988b4b0d4418b86a30dc60a5c56a888d10ba215425c87b3121e2fe463583ab03ae062c41445458b5e16c444644d9870a1a241a8831709061a8c371862f0a8a1ea43d5880d129223cc4878a1903ae2a945f985f709b21f242868771018e0c2c33f82f70b42030c1084545870a0e1c1a883170dc61514446886f03220ecc2b0c2cb160a1cdc3ad80c7032218bc3448351062e1b8c25c8bf91052075c421884f1786033c07781228a8b18bc34483510d461b8c16387cb0d6617dc2f484db17ee213c42e8aa509b22862191c5f9058e1b8c2d8862f115e0b4432786711046203419144db86a20c5c37187b30f321f2c5828439872633cc0608bee83cb0c5c0c880c7180e29b408481e50be5012e02588b8882b0e0c17fc5a51155025e11482bf109e1c543cc83928097012c45a4087811e025a025c0870b36010402588af08aa12e434486a306a21b8c18b8387070a22cc0cf853d12b213fc277841503de077c2a2404b915e0bfc0f681ef03be012c21c81ed110e226445b81f109b6148443944db898a1bf42e582df093200bc1f9843b0c3a19b2025c4c5174a22642d288730322031c25c868906a20c5c2ba83f70b56136c01f804a85ff0d44371831705fe178c26288730a4215d42d5844a85ff0c5c262854b0d120d4424184b90b560bfc60385e110e515162a28c570bda213c426895d0f321fec0478bfe8a8b1f243448351062e2fdc40d870f007e030453644158b560fdc34486a306a21b8c0cf84610a7a2e9c20a87f5085e1564319845b17ed07c60ef81ef03da1a241a886e3062e064406383ad0f5623cc487830b03ae315c27b82f903e110e634486a306a21b8c18b85f10872075c421884f12921e6436a86d70c6215145ff404b821229b43a786810412203402584a489b70e1418b8731160a206c65344398596117452442ff8dc616ac1a88575081614d41c283870d121a8c18b8039007e025c5828201072610e426d82fe810f166c02088b50906021c457445591660ede1a883170ac1076e18b83510d461b8c14b83f70b66076c0f284b900861a241d68be70f521eac3d680f1129223cc48787bf0daa1b5c65d8bff03ae103c319854308aa0eda2fdc6890d460d443718317075a2dac67b89090f56151431b82c511e60e4c38a45f38ea6206c3d68ac6884f079c34483510dc60c5c2f98bf6810f109c04345f380de17b417f408789721a241a880868bd71a241a886e30402093c162884f09ee2fda2f1c3170322031c58a83ac81b7036c24e45e18a4215aa2e0c2b9121116960058566884f010c25b853d033e0c6c35186e30b5a0fdc5d386330c6e) (q (ReplayFast.packedGroup 6 0xc6c021804d0de6307421b828515560cf42758af702161ba443e807d1145042e57b83ad0f5a1ec43a987fb0212031c4a1887c809b097401cc6f5035a147c47c822f155610dc01c88d710f2227c373804c80730c6c2bf86b5008600e43738b2503d212e40c8807d818e078413440398bca15fc35a8039164a07a4026c1e10bc500e618d85bb058e0eac3d788130a010056007803f008200e445583170036005444688d511a20cfc0f3868d0222234c262851f11de15aa00ac01b062e00e40268015111e222403e8891020f30c457d407d8de6152c14b4015809a0c5c021807d04b6041c37488e303ce1a340d28c0705720052083c107033e2bdc4718b1b0d1a27ac4514107862e19a43d487ab129223cc1218afb11c501f6021804d0de6006c18b86af0072042c08384c50a3e05140c3819107522dcc0d2807d10fe038c1f98498834b079c2dc8b0904850516357801b020e12e4021833f05ea16cc1fb807d017a29b408486710ce61d3c104880d034a129203ec4c50de6128c5df89b500f9041e021839711ba256c17a81e70b72090c25c878f0f2e1e543cd87570e3e0ca41138223050e0b141d481cf19061cc4083410b8a96010c02686f30c82006c18b86af00720514262851f0972042c0c381910ada14dc36b885d0f661e641a0822b0486229458983988487079c5b6422b90fe1fc45b6410b8a3e1bcc357810b108e0eb20a2c6b501f226bc46e854503ce24cc287876e809b0c5c01c804d04b6062c0ea81451122222410ac4590a7a239a0eac18b062e2394474832d033e1a343b7414580860b1c59787a90f5a25243bc8afb126a238a026c01b062e1abc37a804d1126223c44a868d098a147c37381d5030e15b429b86d710ba1ecc3cc861914d2221405e814483ab1314449868d11821dbc05e81451191013618b86af008608ac0ea84c50a3e12e402686e711d20cb419f82f508961a3450085770af21e3c3cb87950f361d5c38f8329044e0a1c12683a901e2041a026c51f098a1bd418b86af009a23a4196868d0ede176c500404d8a3e131437a86af058e01340c3856d0a6e1b5c42e87b3108e0eaa0eac01b135e23745ba804a8217147c26286f50f521eb44a487530dae042429b80bd0ad22efc233807d99fa23e2026c51f098a1bd41d887a90f5a25243a986d7021214dc05e856d0ad2128c21d80a508e9012e00d88de8073042c15780390de60a14025888d11aa234c43c81e70dd201f2025c10b055e00e4379828515ee096c18b804b0dd22244471887d009a010c0f381b1818e09a2025c10b055e00e4379828515ee0c5c0258893052e21bc0cdc68d0a7a0d3c063821507fe2eb2025c6f3050a012c36386c90c1223fa025c043067a0d9c1d687550f5a178c3bc887f089a139201cc10b055e096c02587a7031600e444688d510f2079c03e418b8dd21b9c472403980720cb4440807d869e178a025c10b055e096c18b84830d6a1b74025888d11aa235c469822b058e079c29e819f128e080451a803d0285012e36e88b700730c5c0ea80390096224c448868d0a7a067c22c83e117aa2d5464187f30ffe1fd410489490f66200c64386d9076203b433b86790c8a162403e84a68097075418b82c70086012c29686cd0bca06c40c5819b033e238c0f3868d126a1dd43bb87791292200c41380670bce193c1e78631155a11a20d8c043058e0ec451a87ad03ce2ed454488e28097010c16381d5062e2bdc1d88a350f5a1d4c0848305009500e618b833d06d20d9c57b804b1192224c43780391121042e1cb801b111e234400986f504cd003e01f8041070622ac135800f0216006c45888af097208b4459819f0dd214f411086f3050a10dc4f0887309d623fc063855503621ffc0ec8799060d08b637a851f053e06b447c8aab086e21cc2f28899116e06442d7862f0dce0b045c5864e8217010401f83831156003c07c839703ca221c4578325021622cc29e83a7116e16f4379821f8c2610dc35084950b29042e1cb804101f200fc1c188ab064a003c0f2826b0dea131414f8c0f0215079600d8397111e004c37a839f035a2aac46f887b11421b9c0c88047818e0d0a007c8af0036003c37488b1055e22ca007c59b001e0cf41cd839d069e0a7c12d88730a5a087c36688b5116611642f285b50a7a2bb42ac400f86fa011c1358385070e1ad40f2813306d22074116825b116a1214459868d0146067c29e800d17aa003c3ff87b30f32091c080862683cb166c1358385070e0abc12d8af703ca090c44c83670745090e45a88b303da21cc01cc53d0d1a031c134830700721e5c3ca87570ff62404081842f09e215640778b45080a100c2c641e590e62bdc12d88b5116614f4121404b83aa0b1c025411f8dea2412025c04315ee0ecc48487ad03ce1fc43a988e3018e3212023c8af03ca012c36e801b074a1b9c374826b05a2011c10f804304ce0afc25c80c704d2079c3aa8367023d099e46e81e704cd0b460f2804b0dd21b7400d83a504d62a2c13387a7052e010c25c8269018e21ca14bc297112109a6520830684cf0e5c44789af0026010c25c81ad180e21ea0f2c8af069a0a7c0f28269043d07961cb829f00260d3c19e82bf10e221bc29e898f074e2202025c26b070a0e1c02588af04ce07941b4821f045a09a645988870a7a0e9a0f2c26903ca1a3444988a50a7a) (ReplayFast.packedGroup 6 0xd4400a4019899a170c1f28a55083a106c05080590ac61ed200ac00f008203e42cd8c25038e13342a5801b062e0c44344827b002a23a419685bf0ad5005635182c700fa18bc427885d0d661b4c5f98aa50bee150c032850c8003008400c833d001e0fe402080f90072086403584f9007e22cc0cf86e9002a12dc45588b506ce0da43468899028a21cc0f68387070a031c6038201060e022c3cb892b0e6e1c843fd800100d21d6c2788123026d00fe26485cf00da1b0c67c403981e6008401c888700820cf401f8015115500fe374819f06ce0da444c804710e500e600c88b2804322e4007803f00721b8c02080f900d6008400c833d07f201bc0d288b3109e21340cf87b30ff631ac1d98299070a12dc29e8559085e023c51c406f80820064459819f116a12dc29e83b707e2021c439889906ca2e9201fc8b900721b8c079806f00320cf400780410d12069442787b3007e2cc426d8886807f213c3cc8689007e2242079c26b008101be45c8041003209ac03740b98d12095c06382dc80df1a2419e8041017201bc449812d002a12dc04388ab067622141b2886e80df010405c819f0d121b8c19e80f317061e0400a83b711560d9446488a500de25f412f40f38082067c34486a30dc60cf425b853d0676256427f84ef076e0cf40f386a30dc616b423084270f56304205cc6a30dc60cf4020889111c6079c05c81e30bc6228c43e836511560bd4121812100661e3c47b87cb05662c343cd88490656075c62b84dd0bfa259205cc1e70d121b8c19e80410706021c26d88ab1146213c1b281d718ae041c43e4039803213e2010c019001e0e5c32087050042170c01c8013099201b61f28cc90d4100e600780210b8600641cb86410e0a010407c8013099229ba010c019008200e410c88b900422e9422a40398c821b9c0858040803f1a8c3ac4019801e010407c801b00321bd401c806d0b86062452a88df08d63094309801f136d01b601c800f099a006437a801b00da02e428f895f01e605343b088b681e7003c02080f9072e22dc067c46b0462070a05cc19511bd01b601c800f099a006400d8041062e0cf407c8c2506220cb446f88e90a3e15aa01cc00f003200e40c4859a80731b9c00784cd00321bd4036851f093223e41e585e5007222ac5d286af116a1a342d480b88073190437a803880db1b9c00c801b00820c5c1cb89af11ba07d40bd887b114215141b388aa8033003c2cd806d0032173c0d6889903f625ea036c8b9067a0e5c03680cf11560ddc5d280ed8dc6010418b800f024203b2067c0cf00da1b8c00780190432010418b833d072e22d4079826504520dec42787b301db0e8445b40cf80da003c2cd80190b9e133402080f9072e22d445b808708d61bf444c823105be0d944b081c280db1b8c00c821900820c5c19e8397004222ac1ba8ba502422c3413283ab01da0adc45a8b4105ea1a8c37185f10eb2210c036879b1292066c4a640218dc61a2418b80cf004203ce371833d11320d9443985e303e222d2067c6e3067a22d40888087009721cc1b288988033166c0208317067a003c07c8c25038e052400c88ed112a1a240d2884f0f3200fe26d814701e5006600781490b86010407c859b184a071c00c8897007e0b1c00783e5067a0104441854704021ebc0ec862f0b62204c0b8859c8033166c0078149008203e461281c7067a0694421894913120e0c4558327001e166c02080f9184a071c0a4833d034a213c02587670f321ecc3448317070e0e140d6888506ca21bc0c880c707660c1c18582cb05f2040458287370032033c3ad8c50835b0e5c132803f06f5012e3d9868900820cf402541a58d122a942758cf88293003c02080f9184a22dc007804101f230940e3810b821623ac44b868d03ce0b1c52182011156220c1b284011151042e0e38041062e0cf41cb86a3021622ac1ba838305ea09940a48893103204843ac8b0d075603b4421806d056e1cdc3cd8949129a1dfc0cdc9f10daa077c59b414982422cba085c689062e0cf40858893022221bc1b28885010e0082088c6a30eb2213c3cc87b3062e06440ed83b317960e1c165825282171a2419e855b00fa213c0eb82410bee2294032836510fd041e2fe85ea80cb2fcc2a384f70f5601943e4407d8f661b8c025c4db18cd00fe2908cf8802b0e0c083400f801e00fc020804b002a0c5c08888ab02160c5c12d818b00fa0cfc45782151165044612e86f3183a10dc142833d09d6044457b825b18d61ec43fd89431165005600a804b0b8a166c007803f00820e5c37a84c5062a147c4dd8b9311f2257c24c861f0b2605244558373029a15cc23a80a1014e08ec105819b0d5e22bc2ab88b683371b9c45b4149872e205411688ae8097003c01f80410096052445581110d5e0c5c19f88b3077a2cc20a4c25d0de60a140a2c04d02231ba4459404d862e22cc45a819b10e5012e2cd82af007d00e611288b4802b003c01f8041002a00e445586af0096223425c801b111e013437983151122067c374853d12ce13ac21b404d8096006c4478039112a052437a8317111223e456d86211679012e18d804b009a042e60e833d020e22ca026c31b009a01f6472833f020d013618d833f1581012e01c804d0636012c5c9833d158222da025c01b072e012c4ad8ac0809b0c541cf4039910e0794457803904b6))) (q (ReplayFast.packedGroup 6 0x4540d589a884031114224849880170d6c1ac88810016229a096c53d025907d61ab824483e722ac0f8c01510e507a64568873005222da0f2c5090d0e03441ad81e5061e1e5c47b87dd1092118c35f41e58cf61a04526404d89e601320f1c44108e9032e0658b7c83b70c741b1811507860b9c4d041d78b8a1a820eac2a90c7d07461ac85f917f5001618486af00090226044840e80d321344048068839f1f7423141cd86da33520e3c54b0e09000e4cb800280eb1c544b280750bcd070e1e483c305c226820ddc363159d03f61b380fd0d9106b617a8349061106261b081a5036e310c4d08188834b0f0c0d283c882770d6409d41a585da268203dc32100f502e61ad80b883470c7408a406f8b9a0ba41e083c90346272c037823e834705d404e841703a101c60388156833f14b430986f906de1b2a0cdc32109961a820c8c4c1008606c20c5c6a709de1ada0c4c2d90781003e3ec800e81fb1bdc07e4179832606c2060c0c102f1047e17a86af05c902b634280ad02a504561e483c103762682080c18b0db619f456f404f820222dc02788b0814731fc640407b8b9225e2027c6ff0642132c35085a70b7a172408a8025017a038406c888710e622bc00688b50d1a07242ba804f11721a8c03d835b116606fc5b983f3093213ac66680a303122262051c0a3015b17fc669404f8dfe22d42ba88af07ee047c0bd879f0a2e22cc44c88ff009e12d429e85d306c602ac056418995320b8c305805d07920f1c4d3835f19d6306a012c13d093e001c012407b80f60d6c42a890f04ad045606f81b313a904061cb81010312064437f88cd17d6325c26583210a7a01ec42a885b121e1fa40f988d7096a0fdc25281150ce603ac60b8881032b0d6c12b419189960c8435085cb116d062619083971926237c48982e90b9631f40c480610cd611cc040879300a2192a0c4c32112260ba42e58c7d0312236c314833d11c21b845018855121e14f437086a30b961a8425688d107ee2e9c57085ab0ce623744fe810f0bca006a080c1011161062e42c86da83130f041e4899b05522e020bdc36d131d040619084cb14ea22da056c68d03da0d5c09b830f079e0f543c78b71191d0016080801d13e20cac36a85d9039a02b400240f5816a03d20b8c0ab061105ae596889c82c308244a48446829b1a144a6888b0cfe277a009c6f5002504ee370813a82930d6409d41478b66291453d8222828b16cc1674143899213345ac413f813e020423787c6801f1fdc00741378d1a269418740b7816e0cd2096c19307e10096012813e82430b2415a8964822b14f4255411387160cac0b586d6815318ac054411184b20b4c140410b897a142a083c6d502de1b4a080c38906520a3c36a40fd8dea000a079c90b147d03b605b8cd881b719fc37640cf8da61b641458bc6814716e457c4095804a0452047c39d0345022e3f588171789021e63989d9047101f64d58917122901d60f78c4880df0a9410b406d97fa1622034c6b70cee1bb2032c0c90d0e31d202fc89f0c4a0eba02ccb271652182447440198d520062027c1eb19fa1b1a026c47b0919011e0b2805e808302c45d0820680731a1c01c403f8a0a03f201cc6a70225008e1e9840c80371cbc2cb401985ea2e7448a401580162262008c67f0b1d003e25b89428003003c00885cf0002166c2648015172600641f28c1d170a106c02a8aa319f1006600c86e90002166c00a8b930082006c45b84850de604cc02681eb0d921b1c28b803e8037006429e8041096e22d4374819f001e00042cd801517261ad4264801b01f20044035862f0b5228bc011804d00b2050c29686691156028c06d402382f622643178041096e14f42d48a2f033e005435a800f0b36132400d80f9002201ac000837d174a1d7401188730d26036a011c385070e14f4374834f04a61e3c3cb89490ff62d7c3558ae8803300042cd8015172622ca00ac00f0b36132402080110b9e0054459819f0dd222e400c84b70a7a0d441f281a5083621342278b10803322cc45c88b5033e12dc29e86a30d120d441db8087067625645d28899003221ca00ac00f0b36132400885cf002a0f945c2841b19b633e411985630d4100562cd88b5002a008c00784c90022086402088b906a2076c03a8873113203b417f4023801e132400885cf0002010407c839706fa2e9445c88b7010e11ac37e8a5704e2226419a804f046a10543ae876d1526033a00ac011043222d445c83510a6900460078011007213241cb804101f20c941508023110e120c0008021008e1ad445a88b30d1a079c37485ad0aea005434984850d9a0b1c2f2802a80b31a341a780c702c22eb442e89ee808f062c0208317008e067c02c88e903aa0cb429e868d07ea22ac5b588a7069e2204296800b01b5016602082c7128e02543d4404783160104472826311c605ec250868d03ce228c2f28a43040222ac43e852d0c7900fe1be828d174900e627c8023802200045c9859a8023004445c4015870a0e1c29e84b70dd2067c6038201049e00f410e87ff102e16843198ae88023010407c800f002a13e400880218992170c1f2841d0836028402c802312f50046351800f002a13e426480410002221c45988b506a60edc1be8ba5066a0ccc008889902520954102800c8033002c27580da802b010400780f9072e166c19288b90032) (q (ReplayFast.packedGroup 6 0x5ee0bd889881ab035444c4087810e22621d2ccd911310e8e48f8898874321dc44c4303860622621cfc3ed11310e7659688988493092444c434b86962262136c26d113104be132812e873729f444c4399985622621c9cb8911310de6410889886e326a444c42fd959a2262172ca1511310b86512889880e701cc44c426f84de2262139c2731131096612c889885b7183c44c427584ea226203bc07711310aee1b8889885230b6c44c428385062262140c281113101e603c88988467188c44c420384ca080a0fcc1f9113107fe0ff8898823b0b8444c403d807a0aea05fc68f0d52142424587df0fb21e644248233042902ce17e811d017e120405987eb095109f612982b5056610f423a423384fa1604119427d8fb221243ea81df03de1a3c35482f504660b942f685fd05210946128889883b713f429e83788347076c0d1411984fa2262005c00b001902d608b80b502310e3630982f88187243c06143858dee0e121c5c7cd09490e1e040808303890e1600088648707095424e42998c2e2262146c29905190e0600088ca83ef07dc44c437b849a098c24e437992ae09da1bbc79916450dd617a834719a10ae615e858a83f707ec44c418b8be2062a030c66b00c2052632b82b8814b172c37f86e10b5605245d388990c5202921b9c709110d0bbe129811701460ad420c86a0852b15ec17740918a7e1e12044c0910111058629e8949101a18bc2ba8a0502c2286414a80c102da1abc3e787a507190db61b180ca84370fdc10d849283af0c7c0eb4239847222621b4c4fb0d0e1ada1b3c0c901610d960358c9a85c70b8c44c42298a5208a21afc9bd11310d561af8898835701fc0d5818101450d4e2f285f505a90d463728b5e869f1bfc393431d8d1e0c721a6c3c307922a9c0bf829b0109077612781dc824f16a42ba86df024d0d162f285f50d8e0d0e1b68898868316a42f88231109220141a08cbf11310d061cb82650be208c44258813108625243cd834905ea08640898a9d067f18bc04942f7818e085a022c7c10fda0112078c3f7092e12ac23f80f112c90a5629d8bbc852311f423d88fa81830a541484045818201143968772804f009c07342d785ae22c2173cc9911bd0b5e45686f713a5076e16b81da859315343264293853206fc08c424384860b9a12ec2450d95024e32780930c9908461e988fa83bb06e41e441af84ba0f0c1e081af140d065e21a84310821024e04982cc8197091416440c3890e030a00bc5f1002d030e1ad84f701862fcc3e440c18b3e168c149821080cf03040cb82f7187d005e57985b70d12200c03386ed002e07741ed867f0195062e35186491721019e2f886890b761bac4798803121e2bcc0ee80670bce062c61c433b863e3372199c6a50c562632198c6a30eb2210c4a482d2865b09543cf4325992a007a167c245064a0b3c1e343298b56049a192c1c1048a0f1a096c4b702590756335866d0bba0752191c3c7078206e41bc431d84ee03444e143118d1a0c4218dc3fb11050c4617a831084af06fc12b8118842b0bd410a43178aea16ac6174315993223a2188c34514750c261a4886c85af0b5c4cd42ff85fe1552182cce70aa90bfe048855084ff09740df83c6829b17fc0a6423985b6171418f81fb04fe248411c4237849e07f204cc35f03860b6c53e89a10132027413e8921046d01a63758068839f12f427d80cd0d12108c33d872508c501a618c84bd09f6033434481e70be201a40e78422829b07b40a642f984aa1b12179c2670d890bc62e789be8547104c5dc4287850e04fe20d841f027e0a8a176c6a912310bae00088c683fb0d7c0e183c103822682052c2db063e19ac03082b9014a28541af81fc85cf0a7c47842d9818e0b62138c271053e10aa16fc5950b2e0f2c0ec893109150b2e12282ca80271bdc00942dd81060bc216cc319057a07843bd81f485a714f450c42d18d0e0cc2167c1af01090a3614681c105690abe13d8271055d0b2e13386ca850b1b24116c2a1050a08b42a442c984aa1b220d8c3190361064618c819080d317c4034408f82ca023a089c6af02250b1e354873e846b0d6c11a412786b2049a0d6c6890359007e36f801e80f71bfc03d41c58a960712162c54b0a650b062a58530857f152c26a42b98a9611ca15bc54b08ed0ad62b888b2856715b445942af8ad222ca154c573116507060e088b2835f06bc45942a58a2a22ca150c51311650a7e28888b2837f06fc4594299899e22ca14bc55f11650a3e23888b2851b11b4459428788d622ca142c55d116509ee23388b284e31474459426b8a4a22ca133c5231165098e29088b2836b06d4459425f8a4e22ca12ec7031165096e37e88b284af131c45942558a3e22ca129c4d11165093e38088b2849b131445941b9837222ca123c6f51165091637d88b28487130c459405788922e52001c5cf00ae000a023c047193d08161af82048363079c1ad81b0848317c42db81e7029903b60768b891995034e5f78cf301a60f72117ca63045d01c60948070847f0c7c1e4423b857a160a11ac0d10a1229e2118c689046108ce344898484630d2447a422f8e3a0c3a116c183078508ae0d58a0684531be453f422585ea0d1c184421d93420cd20d1c3630345085e1ab8ba2842b0d1c18741018d5e0e2431b810084171a240ca400b8692002c46142058386) (ReplayFast.packedGroup 6 0x1bfc2de80590b66011400886e105c60a643338629174d004600088ad0dfe0044458824d0d4216f445a8001115a004445886ff00b20fe412686a10b7a008c13184eb0b4e0cec03e80450d0a15d401782e300de023c11b88ab007a17f4443887303ce031c10a813700321e3c1ea880d076500f6342814b05da031c437402f8d4602b44434023893200bc1f9842504f60abc0bb82a88023011402c8023007a17fc1e88687019a07b4008890d0d0219f44a886bc802307b42ff87df0fb61e6448080110d7900f602c802307a215fc00088ad097e011403e801d05c601ec11b80cd115602c43ef879915022c8c05f82a70fe1008e01e848300b20fe400088ad0dfe008c1cc88b4804722d402c80230b6601344438001115a023c06686ff021e00f4241805907f2006c30386a100fa011435186b5012d008e00088ad0dfe00f4350848300fa0114351805907f21ad4066804d116a043c00d85e50c0e023c011809785d221cc215818903720a9445580ab04ca075448a837d052e1e3c1c884e88047033425f868707f221cc62e8373085611e41fb818902e212ec26b8a4d11561e5c077850500321f0c0118a5a811f00741538c9a809b00f403e88b5008a016425f84830d460fe400088ad0dfe043c00d85e516c100f602c84bf008a01f400085a70b7a172c04788930086038434380cd06322a2c13487e10f2e1e543ab87dd0e3e04140268223007a058c1078719034e025c0f240e180b2172c2de808f1126010c2d384bf008a1a1c03e8641000222b437f82e300de01ec11b887f019a0c644558509046a293c41d8a6d05da11ec3de878f030e065c301879b078e175c1be89f0811f172c2d38059097e01f40228001115a0f4439c80cd011e0b8c03d823710de02fc455408f819a15d41e881ed0bfe04dc340894080fb011400088ad0dfe0cf41a481af115626840e081a480b3011400088ad115e0d3c26488b10d0e016427d84ad0d6a1bfc00e86e1011e033403e88ab01c20d6c1bf82a706322992070c1890636003c19e8187034901f606686e109f600741a48b5100fa0a9c532408f800222b41a784c91162016402286b50dfe00741fd830906b622ac0c4885e80f7000445682e306d60772037c001115a1bfc17181fd01550116037804500b222ba037c8b9000222b437f808f00de15fc0228059003a218c196817b116207b425f831710121f741b3807a811f01bc022801d049a22c404780e11172218c0648887000222b400e82a702f607b418b880b0f32085a070c06f008a0934458801d0e72218a047c8b9008a0004456824d116212b403786ff00f711e4045842880df011402c8001115a1bfc45a85bd0d4209345db88b880b300041d388ac808b011402c88b9116a000445686ff0b7a2edc21b8b970c261a841b7859502860a8a02cc8b9000222b437f804500b21a842de88b480b3011403d806f0c82000445686ff13a60074264805905fa1b143098b2510d2010446a4059808a190428b849500b2023a020c1e10081023e34b8595116901be00088ad0dfe224c1d8821e808b011403788b91162221c03dc001115a1bfc00e85cb06760ba426489d3045205240ea838704f101be45c804f008a0004456817b000222b403784830dfe007415f833b110d01be3208001115a1bfc00e834f06ca01ec045806f0319022e1b7887280f7033410b87970fba09da022c01d008a218a027c01d10c5011618c868d03ce000445686ff0aea01141a784c911620eb43f084790f1e1e5c08f87dd115609dc0c48872808b22bc00088ad0dfe079c022804f10e6064c0c883471156072c45c404f800222b4014c36b0051011639c81e711720b5c439804183260d5c0c8401d877a00742de86ff00f6066c5db88b9003a16f437f807b06421a84129810f0336006c2f28399095a22c407c86e10d4613ec34386b7108621344a487fb09f61a8c370853d07f627742aa82ff029e0d740474007800e017405a401d8c82007412d825307b60ef4190833b0d42169c020827f06fa013c19088b5115e0ebc4434041837e281c33081ab0569007607c808b01c222ac1de86ff00f60c8445a88af110e1abc2ba85ab067612b426588b10d160f4423c853d07ee0eac1038041071600743f382fb008903861de808b0dfe01ec190820501c20d8c45a88af117215d411540e193460452045c641000222b437f808b11560c84102807b116a22bc2ba821b009e0df40708363117208ae370832881c30f0c1158114811708641ed86af000222b445a88af064215d447783f7096a14f410d88b10996009405e80e101b20bd41d6868d03ce04dc187800d07160f3c1ea879903922dc4319808a843712d410d43db80f60ef600088ac874707dc1d140318b7a0a641d180310b2900ee34683d515fa00ec44343b78b662eca1d9c5750b5a0fdc522859f041a17545b843b18b7a172c44943af83ce0eaa1d6c3970c820cf41d481e911720d5c0bd43ab862e20243e1880104120f441fb8ce5096211e41038253080e15341f343a9867a0d6c0f441d583aa0f1a007c00f16a5060e1b8818305dd0e9e49b834e849309242cb432393022262132c265064508de11b889883fb07f444c4099813222620e5c1cb11310b7613282dc81db03b444c4205840a2262038c071113107360e6889881fb03f444c41c383862262088c1111131)))) (q (q (ReplayFast.packedGroup 6 0x1a8c317805d00c2106415482b509d6098c29b801b015e2862030c689037e1b7c14980b5022e037c07b801b030205fc15982b5078e13ac22782ad154a2554329405d849e0c8435081bf002217441f7806101b2017408b80f700fe06ac13e405d80ba01fc05082a9056a0a7c2a44061837e095c24e805d053e01fc050854905690056008806100ca22dc000801500b30c8445640158dc201643508071002a0e02038c0110b860882032c0610d6a01c445e8001118e0c84350801111be1b8419888dd0b860192038c001118e0c8435085a70d12004446f82050bf20d645fd8849100a01bc11d888e80df004446f81d7197e2372030c0611161019664c88d080c31ad400881c7002a22da02dc0a1056d005603780150d46018403240158dc21a8c344806f00c2065435d8873067a0c842fc806f0bca037c0d98c17093a14ac28c801500ee10ac0aa8111143d005602d801500e2003202dc6e11156016c4d5406f89d6140c5bb887280cb1b8434486b680c31b8402dc843129200c202cc62f0d4617c42ba86850b5201642c38801100a252442488270da60b2435b40598d0a17c435183cb00b21adc2a7818a80b313ac28189c7093500a618f8028809f067432a8108809b004445b404584c621ca020c90f005d00fe1ad86890a120344117403d86b61a2447980c2807706e44394039825220744ed8339017609440bf8302806f22ac0f38224806b091417c40318d460b4a017c0c5007200fc5f980d30f9100a6148823680130c7c2e2824f05e2075c1268a47106a002404a401d8cba0d8c0978b2680370d641028aae802f0c640f3801680230ef432080110626006c00e8029026600c41cb81e9116a1b041b7813b117100a63208011003a04cc018802f00521bfc1cb801b062616f40cf81e911720eec1b086c10d461b8445581e1141a1e3c47b894910922d7c2b28230803b21cc37f802f006a004418f801d004200a400d8863115e04b40208323117100d64398011063e1bfc00e802f006a13242e4813f089e00a400d831310c622d41d68193018e079c2ba85ad096e14f4225830709d6154a01ac02f003a1bfc014801b10c622bc096804111720bf4019c1cd11fd00be014801b003a1904458802f072e218c0f4887306c20dbc45588b90dc2018a018c39701562a340f4402f80220c4c00d88b1005e007443188b90dc20d6c085402f803a218c00888b100360c4c0178375115500be017801b032622c425e801d002204cc0728c7109fa00a418f86ff06260c9c0e583630d9219741018a8b06ae07d4224819902f205cc3cb82c50ea200d401b87210fba135c097810314e204e4006816902460724386402f803622c425e8011003a31c427e86ff062616f4191861306ae0b7a014c01100470c7c443401b8036172401780288037008c1de82e304b600ec2de801b05320e8c45c866d051e00f4019833d06920d6c01888ab10e604a410e40338076008c14c85bd0b2e07640228033115d01160178886807b096c1de803b0b7a008c1cc403b805e221c027803b0bbe22c201dc02f007623bc45a403b805e221c4578011077a00bc011817b1172013c1898641008622d42ba81e7009a0114275826310e6031c18382710f1e1e5c38e814709720fdc2e982090eae17f4107820d00762dc401e404d872e0ea2022c1e70aea09340088313089500f6254818f0e61008e01780230b9200a2011c02f110e00bc01188b9007a2a2c457804f0b66010c45a84b907ee1a342ba873915fa22c41e5824d04aa1262011c023005f004418f83bc804700f41ac804f00220c4c01185a70b92221c4578045005e22d440087e70aea17fc0a6814b101a0edc34084b907ee1b3c252402f92020112011c0110626013c01e8029009a22c4126835904b6008c35184eb005e02b445a402f86b200bc449404d95160d643f08795120201144468317112501160a988b4807b006c45c83590079006e2de825b000222b4008831f0052184c21b838d04ce006a01ec011000222b418f88870b7a0864014803d115d00a612d801d005100f6008839703c2013c18985b3008612e41fb803311621f84066883f09761e5c3ca81630f861f7438f808900ca088c10781a68067013c00885bd0972010c189824d00660c1c05e80c706f621ca019c3f70b661e5c0b387c30c0e10341388c28805324dc1434011803a218c0228011025a011402c8011006600044568029007a0cf42ba86e106520d54455804d05ea0fe400e886f054e0292026c2f50b56130418c81e7029606b42f685fd0f1e1e5c29e83f704121f0c080804c807b00a400088ad00b20114019857500221b8419482e30dfe13041e48187007a010c0d88872807b221c00088ad00b20114019857500221b8419482e30dfe0f2400e8029078205d40e2809d0102172c4224029800222b402c8045006615d400886e1065200a2019c0330762011400888b5007a04b4439403d800222b437f86a1002201641fc801d057e221c00088ad0dfe043c02c83f9003a0ba450580610292075462181b700b627a2019c0590b66011400886e10982000445686ff116a00f401984ff0a0621cc0c488ab011e0bd40f08a0d0f1e1e5c29e83f7174e08243e181010c6601360de80f0806700f40088059000222b437f804504321b840208c9b06b207844398033031202aa01ec001115a) (q (ReplayFast.packedGroup 6 0x79c2db85f1007d03de001886281e317c41a482410462223c1bb884e81df01e406140eb849e0c7c17840d986b6142425f8a768097012c19a408981420362018c4b907ee022423c878f0f2e23dc08f87dd052a15f4018898708660842074c4b907ee022417a8479107629e43c7879709ea141c08f87dd14b60f4c4c340998686026413a87fc81cb029c04240e382fa1522070c1bb1159037e03980c281b3030c1398336812f1a8c3178a1915aa05bc090809680ab107420d8055056d035e06b874f1292041a06bc4bf00862d1c51340978b62051404b8653041e11744b240d581360e92069c133038903160aa88728187056443940c182ae21ca05fc2bb10e502ee1358872816b0a9443940b3835221ca039c07310e502be0a8887280ef01dc43940ad81c621ca053c1b710e501e603c8872814b14bc43940a3825621ca050c12510e5027e0a08872813704a443940758d1a01d200bc069002d025e2f48332812b16c415c408f895e076a044c0ef0165020e1a482ec80ff0bd416340378d1a00da03ec1f704910066344801880f70d7c175405d86320172038c355038501be04d81e280cb10ac1ce82f280831a244798040800b25243cd82f50692001448a4061818e033416b887280bb031c0fa405b82ba21ca02cc87306d6055a029c51b10e5014614883be80630324270402b802221aa00dc1f901a9004e36f804c8007000c026400790e6097c3644003803622ac0188013048e001c001802b00a20ef419081bf06860f2411682e5069a0a4417740518006001c0188013003622ac01583bd048e094c19081bf06860a14159402b8aea1a2c65f880108f2047a00dc0310026091c00180070d1600041a9802b00a220044058809101a1e643ee8a3d003606ec4eb8873147e03444628217122631ea00dc00703da091c001868b00020044275825f10e603441ab8217061e0c4c340848d09220ff445688af06c6068c00d405183da3272015c24701fa0b54150816b002b0c841024013800e000400184830062005435788ab0d561ab4009835300a203f427586790b5215d401581df03de1b9434584af173e0f5c47d842102c21f52015c6e50b5215d43458c9d005620044048805101a25243fd8827189e03a43c1845f08ae15045e48165095e1552028c6e50c5e32fc086829d10020ac41618457041225245a18783179205b425789f6802b15d434584830026005442a885711fa200c65f8479095e09dc3a2887305ea0aec45586c906a613ac64e8301091900e6145864e8063001c001800100621b9445c86a30be20da44218849109620344a48805102615d42d4862f197e27fc50c8ad501d2193c2a080c108be0b32018c8b90062001c36f8039077a093c10288ab0682093c10288ab06920bd436f80070be208c4421879b1292044c54e884b1026094c35081bf00060144439836b05ca07741e1834d030501462d385f10dbe000401f81e7067d00e600080588063001c09388b8805f03ec43940158c5e0d42003c00704a600442698220800f001c1de400b8d1e1e3c421802e800f001c190800b0029006e0df83c307920a1414d82dd051a021200ac24f12f2170c45a400b8006001c00588b50b86265c45c862f09f61a8c34786e5047a11e4257853d0fb225a40ad848880170c84000801111d2170c4bc88cd192e0fec19e834906b20d6c455887303660e8400580b501ae014c01c4007802222dc00386df002a1a8c001862f0036000446580110642093c35085d112d6235423c84b107ee2b8429b827d00a202d4667401b915e18bc36f86a3000600442d7801b09d6142443981b5077a0c8412781d705520acc2278537035615245b784250bf211d410282e48037000445686df00061a1c3518011064206fc12781d7003614dc0d58a190a92215421284e3121e0aa435d8475014e074a00dc24f037e0c84008827d056a01fc0508bce802b00044568003000e004445b80110dc20c8464c8483133a13ec46b823d08f214f401887d91276296442d89f7017a1fec0758304800f00441108001115a22e4123800703ae22d2003c321037e25c412380110ba20c8c00a801b01ee02d4003801d0102027c55382ce8037020c0bf82dd059d00560df80a3022e020404f82cf07920d8c5534003802a0fe445884cb0006086400883bd0442017200ac8b109960054008801b077a0c8403088d911d60f942e184ed0d42080420d841d00b6093a030c321099625c445a85c3115d006e026862f000222b400188b1002a22e419081e70d1a132c00086f705ae0d144398c9d1002202c4a48799003622ac357821506a202f41c1401b86da08143728400800700540008011116e006c4708ca9118e223c190800311a2326412981bf03ae237451f880f100601bc012c29106860f2200dc001115a018400d8011116e1bdc36486c70a2e221c0d188ab004a0e72030c011116e006c1a183631156221c012c32109961bdc008800303ae009419680bd06220c5446a401b91720056008801509a6132c12982e711a100561de8015009a1b7c35180110642093c0df868900ca01845e0891303ae04f406c80df199e006c13e85371432215448786bb09d612641c782a880cb019400a824f009a1b7c447891303ae234446e83410aea22ac194802880cb0054026821911620186344824f06421a842d381bf0dbe) (ReplayFast.packedGroup 6 0xe4041804480a7014c215402d805a0bca02bc24500f900fe08e89a1007d012e05a80bb0855004e36080a30096004c062402b80ae0b02012c0250055022605380b3134203ca042c6e10dca03f2024c0490855002654680a3018500060048000803b0074000408383fe0002040c1fb000101fe1c9800080fb0c8c000407b8472000203ac26d000101ce03e800080e3075c000406d998e0002034c2430001019e076800080af015c000402180420002032c15f0001014e1cf8000800f001c587404f85b60002024c60d000101162cc800080730fa4000403384660002016c61f000100ae2ce8000804b0f8c000401b87ca000200bc5c7000100562e18000800f15fc000c0011162005400388b501ee013465786e5002e22e41ad82410035005e1de80910dee0d0c0198016803722d43468015000e0d6c10580250171005600a83bc802f1bdc0474015805a22e445a809101ee005400b868d0d820e5c00381e90046221c2f88caf003622ac1a48101119e009619280dd109e07bc144879900cd006e04882910d820e5c0f48327020e07cc02780250166029c1dc808504a20cdc04f809b00360032012c8b50be2001c37086a301221b0401283bf09d60df44e686b6802f22e445a85ad0aea001c37086a30d0a03dc04886c1072e0c640f381e90be2005c03f862f0dda252c55f40298d8202cc053837113420214128806d05010096048808c802b0004458401380e62682000c011116e22d40038483002600940f386e5005613f40688001097a0c640c981990091000601580070906004c01288b503ce000445580ab068e0c72000c001115a00a437b8091002a218a015c02b000222b4016c6f70122014a015c013117100a6009800310d9004e00388b50d461b8427d801303ce00ac25e8069019a0c6439c81cf033200a42f6885500f614f40a7402b916a004c00386e10d46000c01585f106d2212440289fe8053001c37086a3116a17f41eb8b4e8027120c01c8007808a22c445a80070006218c02680cd16f603e2003c003116a1a2c0228001115a024401486c10076001c12780370026007c275888703ce07a443180cd00c9007e01d80710d82007c1da89a100e6037c05e805b065e00b408c401f807600fc07d40138122011400088ad00521b0401d824f006e001c45a868b115602ac1a48013123623dc424801f0099004e45a804d10c2004c07840658d4622d436f85f10d6e213c4248799100a036c186403f8d8202241b840078122000445680290d82093c00388b8806f0a4411f4029800222b404888b5006e01940088029110e00fc45b4065800222b40488037049e22e407081cd0542019201bc8b5115601d401b803f009900de4558075116a00dc3ca890115fe024400088ad0bca22e41a1824504ba0b2c15081cd085501d645a868b00ea142406880830be2013203ac8b50d160004456886301920d1c59187970fba02040988091000201d445640818192225c07580b111b101d61a182450d9101161de8003009a024c01d80910d8201140408075069222ac04680ad195a024404cc1f30019024e040835b009a01d645a807501021b7c081824081030244040408f85c22eac1ce408d83e2023203ac075110d01be02286c100760aa4159806f0186139c071408d80b6030403b809b001901d60018001012201d4456808191720d0c0654075809a024445a85f10dbe22b41488075062608dc45580ab069208c42d4862f064a0374421884b05121e6c4a488130226024a03ac09100ea0d2401488aa80eb0244148804d0dbe22d400f8843109e1e6401488b50d0a024405588ab06160014431837d049e031c07d404f995a02b4006404784a20aaa01cc0250006013445888b50be21b84351886306d212f465780cd1086213c424884b039e2d3c16889490e462014409858507ae11ec23e8047009e2fc403a80390da901ee25e84fb0dc21a8c04681990ea21fd442a804707b100960018001115a0244012804d112e223c43086e50dee02fc02fc193011d009602689af000622e43728001115a0c7c04888b50dee0e6c01281cd030e05d4040886700f613ac04c80d300be25dc3fc8813068a2ea202fc00100bd0266052802e81030004456831f01221bdc1cd802502ea18bc37288b5015e034c040839500be0d4c22c83cc80bf0c7c04886f7004a0274040839b02ea0a4442283950b9e1974070809900bd02be18f80910dee00941cd837d068622d42d485750dca0a4408380a711562704573885510060d2c05786c881e7021412883368123024445788b503da1a3402685f501e63272048c0030122013445a886306ca32fc48182f68123013404886df0d4622d40f6835901fd024600088ad012222e4067c24f0116001a048c04d0dca22d43468401000222b4001804d0dca22d414e862f034232fc22f8457055a0ac4400820912922f2429e8351019e19e435780911156008c25b8a8d020e0e14436410787920f0405389a0820b093c129898281f303e41b288ae80db027c19b40178dd617c42db81e7105e20943cc806d09fe005a036c90f10061a1403640538d821b1c36480530739039605980e482070c6443141018dc208c205fc0bf0d8e092c36440fd802223b205ec0df139e016a02cc3490d5223cc3ce890f122a0cac35f80bd023604d4275805881f700ec36083c4807f))) (q (q (ReplayFast.packedGroup 5 0x3c02b88b9001e001c64d8004800f02040004005809a1b7c003800500260364458400590c6003c02b88b9001e093c360803b006e326c02b8007138a013431780130d461b7c00a88b1001a12fc06680d708f22b4c5fc88ab003200145a8857b071214144b2400d849e1b04193801f03e602ec05a842b009e035412c801100190056007824f0d8200ec01b8886802301fc03b8282800f218c008800f049e0934003807100ae013400988b9193616bc34486df06b6221c021803d07ee12e440787770f7a209442a80a917f22f742298096800f001c0374013800e22ba007c011000e0882005c359012900262fc835916b9001e00386f700fa00544cb800910c6033c005893706ca031c02688b10d1e003c0f082bd0b6201743cb87950fba1c7c2598479091e309c113400f800e00540048937004625c2004c007002a265c02686e50012003c02f8862801f001c37b808b0d9201b40f5802e801300540038997001222c2005c007048a00b403480490069001e003800b002a093c49b80eb020a1a8401083131172013436f88b106fe12cc431400b800600244e28007001621b400488e1019213f40c98085001d002e003800906b604b41fd886680130084264801b002a004402a8a910931001e001800901d600844e288b901d601340038359012a221a003c015049e03ac010804d07f21b0401c888710c622c406680071156026400f80d50095002645c800906b21a8c3448085009a18bc2fc800b0d71002645c800901ca005c36080850022004c4438027115600a40198251009e028c04f80750c76084c0124013809a18bc05983710d461b0400a831f010201ec04385e51242046404f803311560404005c84312920d42004c017010a00241be86a3009a2b5443188b110aa23f45f64009810a005c00580271156004c00b86c1002a00245488a9f0581002600b86c1002a00ac033800900a6039c1bc809b01dd002605b80088057030402d809b014601dc039800c8027005c3608085002a098400988ab004f218c03188b080271b041b8803f0142004c19b80f504de0614271802a80170214026800b110d004e36080c5002601e4160400b8d461a243608015063e01ac040807b0016241c2f2837d13422b5445580ab00b2215200bc0150022006c2648021002e0152005c31f00a1001e18c891511ee21243cb87dd06920bd42d886df16a2002c02084f30a0a1e6c4a4877702262fcc09087c90f72001c4c3400981462a340048027018100ce5468088804b029c05980e513420dc402340178102005c0198024800b0d2435482f500161e6c4a4800502260cac36a8a9711ee137c42484428073) (ReplayFast.packedGroup 2 0x24002800f0026001c45c80cf06ae0e5c030800111621a3c032801d01d222aa004c04d0026001400780071172033c16c824f049a01c44434007800a004c02685af0c5e003c12783970d6a1a8c34486df06b217e40e8800b0012160c421845d055a0ac44a48a1915aa0df40b7802304ca0c9c3d1400590c6)) (q (ReplayFast.packedGroup 1 0x218c0028013072e003c02680071172018406780090016326c45880010d1e0764032801d115600c410a400b809a004c002800f000e22e406782d9110e) (ReplayFast.packedGroup 0 0x3bd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h90 h123 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u26 := (R (R (R Z4017 u27 27) u90 90) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u43 := (R (R (R Z4042 u27 27) u91 91) u107 107)
  have u51 := (R (R (R Z4045 u27 27) u91 91) u115 115)
  have u63 := (R (R (R Z4049 u27 27) u91 91) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z911 u90 90),Z1825,Z2773⟩,⟨⟨(R u71 Z321 71),Z3976,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1126,(R u57 (R u43 Z2080 43) 57),(R u57 Z2928 57)⟩,⟨Z558,(R u26 Z1296 26),Z2344,(R u124 Z3309 124)⟩,⟨(R u71 Z749 71),Z1556,Z2548,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,Z1870,Z2797⟩,⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R (R Z2168 u105 105) u122 122),(R u124 (R Z3104 u122 122) 124)⟩,⟨(R Z621 u5 5),(R u124 Z1439 124),Z2368,Z3337⟩,⟨Z778,Z1612,(R (R u51 Z2616 51) u59 59),Z3596⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,Z1022,(R u101 Z1935 101),Z2859⟩,⟨⟨(R u26 Z443 26),Z4059,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1197,Z2241,Z3184⟩,⟨Z680,Z1502,(R u63 Z2392 63),Z3395⟩,⟨Z804,Z1654,Z2686,Z3656⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3940,(R Z192 u67 67),(R Z192 u67 67)⟩,(R Z1072 u69 69),(R Z2033 u39 39),Z2904⟩,⟨⟨Z481,Z4138,Z481,Z481⟩,Z1222,Z2299,(R u63 Z3267 63)⟩,⟨(R u7 Z707 7),Z1529,Z2469,Z3449⟩,⟨(R u26 Z875 26),Z1749,(R u101 Z2742 101),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z916 u90 90),Z1840,Z2781⟩,⟨⟨(R u7 Z339 7),Z3983,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2138,(R u57 (R u26 Z2953 26) 57)⟩,⟨Z572,(R u26 Z1310 26),Z2348,Z3318⟩,⟨Z761,(R u63 Z1568 63),Z2563,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z999,(R u101 Z1901 101),Z2806⟩,⟨⟨Z386,Z4015,Z386,Z386⟩,(R u71 Z1175 71),(R (R u43 Z2194 43) u59 59),(R u57 Z3112 57)⟩,⟨Z631,Z1469,Z2372,Z3352⟩,⟨Z787,Z1626,(R u51 Z2648 51),Z3614⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3876,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1032,(R u101 Z1939 101),Z2869⟩,⟨⟨Z453,Z4072,Z453,Z453⟩,Z1201,(R u124 Z2263 124),(R (R Z3207 u122 122) u125 125)⟩,⟨Z685,(R u26 Z1507 26),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3424⟩,⟨Z811,Z1658,(R u124 Z2690 124),Z3665⟩⟩,⟨⟨⟨Z264,Z3954,Z264,Z264⟩,Z1097,Z2053,Z2909⟩,⟨⟨(R Z492 u90 90),Z4154,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1226,(R (R Z2325 u105 105) u125 125),(R u63 Z3274 63)⟩,⟨(R u7 Z716 7),Z1536,Z2482,Z3469⟩,⟨Z880,Z1754,Z2755,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z938 u3 3) u27 27),Z1844,Z2788⟩,⟨⟨(R u7 Z343 7),Z3992,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),Z2142,(R u124 (R u123 Z3083 123) 124)⟩,⟨Z594,(R u26 Z1314 26),Z2356,Z3323⟩,⟨Z770,Z1582,Z2567,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1007,(R u37 Z1908 37),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z398 1),(R (R Z4041 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1186,(R u43 Z2225 43),(R u57 Z3123 57)⟩,⟨(R Z651 u69 69),(R Z1494 u89 89),Z2376,Z3373⟩,⟨Z795,Z1631,(R u51 Z2654 51),Z3618⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,Z1051,Z2022,Z2883⟩,⟨⟨(R u26 Z459 26),Z4105,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1209,(R u124 Z2268 124),(R u63 Z3231 63)⟩,⟨Z693,(R u26 Z1513 26),Z2456,Z3433⟩,⟨(R u65 Z840 65),Z1726,(R Z2696 u115 115),Z3689⟩⟩,⟨⟨⟨Z284,Z3961,Z284,Z284⟩,Z1104,Z2057,(R u57 Z2916 57)⟩,⟨(R u43 Z500 43),Z1231,Z2333,Z3284⟩,⟨(R u71 Z733 71),Z1546,Z2486,Z3501⟩,⟨Z887,(R Z1760 u97 97),Z2764,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,Z1863,Z2793⟩,⟨⟨(R u71 Z362 71),(R (R Z4000 u27 27) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),(R (R Z2164 u105 105) u122 122),(R u124 (R u123 Z3087 123) 124)⟩,⟨Z598,(R u26 Z1408 26),Z2362,Z3328⟩,⟨Z774,Z1607,(R (R Z2591 u113 113) u122 122),Z3570⟩⟩,⟨⟨⟨Z156,Z3840,Z156,Z156⟩,Z1018,(R u37 Z1913 37),Z2836⟩,⟨⟨(R u65 Z424 65),(R (R Z4048 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1193,(R u43 Z2232 43),Z3180⟩,⟨Z675,(R (R Z1498 u89 89) u125 125),(R u43 Z2383 43),Z3385⟩,⟨Z800,Z1642,Z2663,Z3635⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3884,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1058,Z2028,Z2893⟩,⟨⟨Z470,Z4112,Z470,Z470⟩,Z1217,(R u37 Z2278 37),(R u63 (R Z3236 u59 59) 63)⟩,⟨Z702,(R u26 Z1518 26),Z2460,Z3439⟩,⟨Z864,Z1732,(R u37 Z2716 37),Z3710⟩⟩,⟨⟨⟨Z293,Z3968,Z293,Z293⟩,Z1117,(R u57 (R u43 Z2067 43) 57),(R u57 Z2924 57)⟩,⟨Z546,(R u57 (R u26 Z1245 26) 57),Z2340,Z3305⟩,⟨(R u71 Z742 71),(R Z1551 u90 90),(R u57 Z2497 57),Z3510⟩,⟨Z902,Z1818,Z2768,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z912 u90 90),Z1831,Z2776⟩,⟨⟨(R u71 Z330 71),Z3978,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1127,Z2117,(R (R u57 Z2929 57) u59 59)⟩,⟨Z569,(R u26 Z1302 26),Z2345,Z3310⟩,⟨(R u71 Z751 71),(R u63 Z1557 63),Z2551,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,Z994,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2798⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R Z2169 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z625 u5 5),(R u124 Z1440 124),Z2369,Z3339⟩,⟨Z779,Z1614,(R (R u51 Z2618 51) u59 59),Z3610⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,Z1023,(R u101 Z1936 101),Z2862⟩,⟨⟨(R u26 Z446 26),Z4061,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1198,Z2260,Z3200⟩,⟨Z682,Z1503,(R u63 (R u43 Z2394 43) 63),Z3408⟩,⟨Z805,Z1655,(R u124 Z2687 124),Z3658⟩⟩,⟨⟨⟨Z247,(R (R Z3943 u27 27) u91 91),Z247,Z247⟩,(R Z1075 u69 69),(R Z2034 u39 39),Z2905⟩,⟨⟨Z484,Z4147,Z484,Z484⟩,Z1223,(R u101 Z2304 101),(R u63 Z3268 63)⟩,⟨(R u7 Z710 7),Z1530,Z2475,Z3452⟩,⟨Z877,Z1750,(R (R Z2748 u113 113) u125 125),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,Z1841,Z2783⟩,⟨⟨(R u7 Z340 7),Z3984,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2139,(R u57 Z2954 57)⟩,⟨Z584,(R u26 Z1311 26),Z2349,Z3319⟩,⟨Z764,(R u63 Z1569 63),Z2564,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1004,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z389 1),(R (R Z4034 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,(R (R u43 Z2195 43) u59 59),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z635,Z1470,Z2373,Z3353⟩,⟨Z790,Z1628,(R u51 Z2650 51),Z3615⟩⟩,⟨⟨⟨Z181,Z3877,Z181,Z181⟩,(R Z1044 u5 5),(R u101 Z1940 101),Z2875⟩,⟨⟨(R u26 Z454 26),Z4073,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1202,(R u124 Z2265 124),(R Z3208 u125 125)⟩,⟨Z687,Z1509,Z2435,Z3425⟩,⟨(R u1 Z814 1),Z1712,(R u124 Z2691 124),Z3666⟩⟩,⟨⟨⟨Z267,Z3956,Z267,Z267⟩,Z1098,Z2054,Z2910⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,Z1227,Z2329,Z3278⟩,⟨(R u7 Z720 7),Z1540,Z2483,Z3470⟩,⟨(R u26 Z881 26),Z1755,Z2757,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z967 u67 67) u91 91) u115 115),Z1855,Z2790⟩,⟨⟨(R u7 Z344 7),Z3993,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2143,(R u124 (R u123 Z3084 123) 124)⟩,⟨Z595,Z1394,Z2358,Z3324⟩,⟨Z771,(R (R Z1604 u91 91) u127 127),Z2586,Z3566⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,Z1010,(R u37 Z1910 37),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z410,(R (R Z4043 u27 27) u91 91),Z410,Z410⟩,Z1187,(R u43 Z2227 43),(R u57 Z3124 57)⟩,⟨Z652,(R (R Z1495 u89 89) u125 125),Z2377,Z3375⟩,⟨Z796,Z1632,(R u51 Z2657 51),Z3619⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,Z1053,Z2023,Z2884⟩,⟨⟨(R u26 Z460 26),Z4107,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1210,(R u124 Z2269 124),(R u63 (R Z3232 u59 59) 63)⟩,⟨Z696,Z1515,Z2457,Z3434⟩,⟨(R u65 Z843 65),Z1727,Z2700,Z3696⟩⟩,⟨⟨⟨Z287,(R (R Z3963 u27 27) u91 91),Z287,Z287⟩,Z1105,(R Z2059 u103 103),(R u57 Z2917 57)⟩,⟨(R (R Z514 u3 3) u27 27),Z1232,Z2335,(R u124 Z3301 124)⟩,⟨(R u71 Z736 71),(R Z1547 u90 90),Z2487,Z3505⟩,⟨Z891,(R Z1761 u97 97),Z2765,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,Z973,(R Z1865 u99 99),Z2794⟩,⟨⟨(R u71 Z364 71),Z4001,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),(R Z2165 u105 105),(R u124 Z3096 124)⟩,⟨Z599,Z1411,Z2365,Z3331⟩,⟨Z775,Z1608,(R (R Z2592 u113 113) u122 122),Z3589⟩⟩,⟨⟨⟨Z157,Z3854,Z157,Z157⟩,Z1019,(R u101 Z1932 101),(R (R (R Z2853 u103 103) u115 115) u127 127)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4053,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1194,Z2234,Z3181⟩,⟨Z676,(R (R Z1499 u89 89) u125 125),(R u63 Z2385 63),Z3386⟩,⟨Z801,Z1643,Z2666,Z3641⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3885,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1060,Z2029,Z2899⟩,⟨⟨Z473,Z4133,Z473,Z473⟩,Z1219,(R u37 Z2281 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z703,(R u26 Z1519 26),Z2461,Z3443⟩,⟨(R u26 Z866 26),(R Z1734 u33 33),Z2722,Z3712⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1121,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨Z547,(R u57 Z1253 57),Z2341,Z3306⟩,⟨(R u71 Z745 71),(R Z1552 u90 90),(R u57 (R u51 Z2499 51) 57),Z3512⟩,⟨Z903,Z1819,Z2769,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3778,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z914 u90 90),Z1837,Z2777⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3980,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1128,Z2126,(R u57 Z2951 57)⟩,⟨Z570,(R u26 Z1305 26),Z2346,(R Z3314 u127 127)⟩,⟨Z754,(R u63 Z1562 63),Z2557,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,(R u101 Z1891 101),Z2799⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R (R u43 Z2191 43) u59 59),(R u57 Z3110 57)⟩,⟨Z628,(R (R Z1441 u90 90) u91 91),Z2370,Z3341⟩,⟨Z780,Z1616,(R (R u51 Z2619 51) u59 59),Z3612⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3874,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1025,(R u101 Z1937 101),Z2863⟩,⟨⟨(R u26 Z450 26),Z4067,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1199,(R u124 Z2261 124),(R (R Z3205 u122 122) u125 125)⟩,⟨Z683,(R u26 Z1505 26),(R u63 (R u43 Z2401 43) 63),Z3410⟩,⟨Z806,Z1656,(R u124 Z2688 124),Z3660⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,Z1076,(R Z2035 u39 39),Z2906⟩,⟨⟨(R Z489 u90 90),Z4149,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1224,(R u101 Z2311 101),(R u63 Z3272 63)⟩,⟨(R u7 Z713 7),Z1534,Z2479,Z3456⟩,⟨(R u26 Z878 26),Z1752,Z2753,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3784,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u51 Z921 51),Z1842,Z2784⟩,⟨⟨(R u7 Z341 7),Z3987,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),Z2140,(R u57 (R u26 Z2955 26) 57)⟩,⟨Z586,(R u26 Z1312 26),Z2351,Z3321⟩,⟨Z768,(R Z1574 u27 27),Z2565,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,(R u37 Z1906 37),(R u63 Z2808 63)⟩,⟨⟨(R u1 Z392 1),(R (R Z4035 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1182,Z2223,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z641,Z1472,Z2374,Z3357⟩,⟨Z791,Z1629,(R u51 Z2651 51),Z3616⟩⟩,⟨⟨⟨Z182,Z3878,Z182,Z182⟩,(R Z1046 u5 5),(R u101 Z1941 101),Z2880⟩,⟨⟨(R u26 Z456 26),Z4075,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1203,(R u124 Z2266 124),(R (R Z3209 u122 122) u125 125)⟩,⟨Z690,(R u26 Z1511 26),Z2437,Z3427⟩,⟨(R u1 Z817 1),Z1723,Z2692,Z3668⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3958,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1102,Z2055,Z2911⟩,⟨⟨Z494,Z4163,Z494,Z494⟩,Z1228,Z2330,Z3279⟩,⟨(R u7 Z722 7),Z1541,Z2484,Z3488⟩,⟨(R u26 Z882 26),Z1757,Z2758,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z968 u67 67) u91 91) u115 115),Z1859,Z2791⟩,⟨⟨Z360,Z3995,Z360,Z360⟩,(R u7 Z1149 7),Z2154,(R u124 (R u123 Z3085 123) 124)⟩,⟨Z596,(R u26 Z1405 26),Z2359,Z3325⟩,⟨Z772,(R (R Z1605 u91 91) u127 127),(R (R Z2588 u113 113) u122 122),Z3568⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,Z1013,(R u37 Z1911 37),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z415 65),(R (R Z4044 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1189,(R u43 Z2228 43),Z3158⟩,⟨Z659,(R (R Z1496 u89 89) u125 125),Z2380,Z3382⟩,⟨Z797,Z1637,Z2659,Z3620⟩⟩,⟨⟨⟨Z186,Z3882,Z186,Z186⟩,Z1054,Z2024,Z2885⟩,⟨⟨Z462,Z4108,Z462,Z462⟩,Z1212,(R Z2271 u107 107),(R u63 (R Z3233 u59 59) 63)⟩,⟨Z699,Z1516,Z2458,Z3436⟩,⟨(R u65 Z849 65),Z1728,(R u37 Z2703 37),Z3707⟩⟩,⟨⟨⟨Z288,Z3964,Z288,Z288⟩,Z1109,(R Z2060 u103 103),(R u57 Z2918 57)⟩,⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R u57 (R u26 Z1242 26) 57),Z2336,(R u124 Z3302 124)⟩,⟨(R u71 Z739 71),(R Z1548 u90 90),(R u57 (R u51 Z2490 51) 57),Z3508⟩,⟨Z894,(R Z1763 u97 97),Z2766,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3805,(R u1 Z43 1),(R u1 Z43 1)⟩,Z976,(R Z1868 u99 99),Z2795⟩,⟨⟨(R u71 Z365 71),Z4002,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R (R Z2166 u105 105) u122 122),(R u124 Z3097 124)⟩,⟨Z605,Z1437,Z2366,Z3333⟩,⟨Z776,Z1609,(R Z2593 u122 122),Z3591⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,Z1020,(R u101 Z1933 101),(R (R (R Z2857 u103 103) u115 115) u127 127)⟩,⟨⟨Z440,Z4056,Z440,Z440⟩,Z1195,Z2236,Z3182⟩,⟨Z678,Z1500,(R u63 (R u43 Z2388 43) 63),Z3388⟩,⟨Z802,Z1651,(R u124 Z2684 124),Z3653⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3886,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1064,Z2030,Z2900⟩,⟨⟨Z477,Z4134,Z477,Z477⟩,Z1220,(R u37 Z2285 37),Z3264⟩,⟨Z704,Z1520,Z2465,Z3445⟩,⟨Z868,(R Z1735 u33 33),(R u101 Z2729 101),Z3713⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3973,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1123,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨Z549,(R u57 Z1254 57),Z2342,(R u124 Z3307 124)⟩,⟨(R u71 Z746 71),Z1553,(R u57 (R u51 Z2503 51) 57),Z3515⟩,⟨Z906,Z1820,Z2770,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z915 u90 90),Z1839,Z2780⟩,⟨⟨(R u7 Z336 7),(R (R Z3982 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1132 7),Z2135,(R u57 Z2952 57)⟩,⟨Z571,(R u26 Z1309 26),Z2347,Z3317⟩,⟨Z758,(R u63 Z1563 63),Z2562,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,Z996,(R u101 Z1892 101),Z2802⟩,⟨⟨(R u71 Z370 71),Z4013,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R (R u43 Z2193 43) u59 59),(R u57 Z3111 57)⟩,⟨Z629,Z1447,Z2371,Z3351⟩,⟨Z782,Z1617,Z2647,Z3613⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3875,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1028,(R u101 Z1938 101),Z2866⟩,⟨⟨(R u26 Z452 26),Z4070,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1200,Z2262,(R (R Z3206 u122 122) u125 125)⟩,⟨Z684,(R u26 Z1506 26),Z2412,Z3412⟩,⟨Z808,Z1657,Z2689,Z3663⟩⟩,⟨⟨⟨Z262,Z3951,Z262,Z262⟩,Z1080,Z2051,Z2907⟩,⟨⟨(R Z490 u90 90),Z4151,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1225,(R u101 Z2317 101),(R u63 Z3273 63)⟩,⟨(R u7 Z714 7),Z1535,Z2481,Z3458⟩,⟨(R u26 Z879 26),Z1753,Z2754,Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,(R u51 Z924 51),Z1843,Z2786⟩,⟨⟨(R u7 Z342 7),Z3990,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),Z2141,(R u57 (R u26 Z2956 26) 57)⟩,⟨Z589,(R u26 Z1313 26),Z2354,Z3322⟩,⟨Z769,Z1581,Z2566,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1006,(R u37 Z1907 37),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u1 Z395 1),(R (R Z4038 u27 27) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1184,(R u43 Z2224 43),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z644,Z1487,Z2375,Z3372⟩,⟨Z794,Z1630,(R u51 Z2653 51),Z3617⟩⟩,⟨⟨⟨Z183,Z3879,Z183,Z183⟩,(R Z1049 u5 5),Z2011,Z2881⟩,⟨⟨(R u26 Z457 26),Z4077,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1205,Z2267,(R u63 Z3219 63)⟩,⟨Z691,(R u26 Z1512 26),Z2440,Z3432⟩,⟨(R u1 Z823 1),Z1724,(R u124 Z2693 124),Z3670⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3960,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1103,Z2056,(R u57 Z2915 57)⟩,⟨(R u43 Z497 43),Z1229,Z2332,Z3280⟩,⟨(R u7 Z725 7),Z1542,Z2485,Z3500⟩,⟨(R u26 Z884 26),Z1758,Z2762,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3792,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z969 u67 67) u91 91) u115 115),Z1862,Z2792⟩,⟨⟨(R u71 Z361 71),Z3997,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1158 71),Z2161,(R u124 (R u123 Z3086 123) 124)⟩,⟨Z597,(R u26 Z1406 26),Z2361,Z3327⟩,⟨Z773,Z1606,(R (R Z2589 u113 113) u122 122),Z3569⟩⟩,⟨⟨⟨Z155,Z3839,Z155,Z155⟩,Z1017,(R u37 Z1912 37),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u65 Z418 65),(R (R Z4046 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,(R u43 Z2230 43),Z3179⟩,⟨Z673,(R Z1497 u125 125),Z2382,Z3384⟩,⟨Z798,Z1639,Z2660,Z3632⟩⟩,⟨⟨⟨Z187,Z3883,Z187,Z187⟩,Z1056,Z2025,Z2888⟩,⟨⟨Z467,Z4110,Z467,Z467⟩,Z1213,Z2276,(R u63 (R Z3234 u59 59) 63)⟩,⟨Z701,(R u26 Z1517 26),Z2459,Z3437⟩,⟨(R (R Z859 u89 89) u113 113),Z1729,(R u37 Z2710 37),Z3708⟩⟩,⟨⟨⟨Z290,Z3965,Z290,Z290⟩,Z1113,(R Z2061 u103 103),(R u57 Z2923 57)⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u57 (R u26 Z1244 26) 57),Z2339,(R u124 Z3303 124)⟩,⟨(R u71 Z740 71),(R Z1549 u90 90),(R u57 Z2493 57),Z3509⟩,⟨Z897,(R u51 (R u43 Z1773 43) 51),Z2767,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,Z986,(R Z1869 u99 99),Z2796⟩,⟨⟨(R u71 Z366 71),Z4005,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R (R Z2167 u105 105) u122 122),(R u124 Z3098 124)⟩,⟨Z609,(R u124 Z1438 124),Z2367,Z3335⟩,⟨Z777,Z1611,(R (R u51 Z2615 51) u59 59),Z3593⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,Z1021,(R u101 Z1934 101),(R (R (R Z2858 u103 103) u115 115) u127 127)⟩,⟨⟨Z441,Z4058,Z441,Z441⟩,Z1196,Z2238,Z3183⟩,⟨Z679,(R u26 Z1501 26),(R u43 Z2389 43),Z3390⟩,⟨Z803,Z1653,Z2685,Z3654⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3939,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1067,Z2031,Z2903⟩,⟨⟨Z479,Z4136,Z479,Z479⟩,Z1221,(R u37 Z2291 37),(R u63 Z3266 63)⟩,⟨Z705,Z1528,Z2466,Z3446⟩,⟨(R u26 Z873 26),(R Z1737 u33 33),(R u101 Z2736 101),Z3715⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3974,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1124,(R u57 (R u43 Z2076 43) 57),(R u57 Z2927 57)⟩,⟨Z552,(R u26 Z1293 26),Z2343,(R u124 Z3308 124)⟩,⟨(R u71 Z748 71),Z1555,Z2541,Z3519⟩,⟨Z909,Z1822,Z2771,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
