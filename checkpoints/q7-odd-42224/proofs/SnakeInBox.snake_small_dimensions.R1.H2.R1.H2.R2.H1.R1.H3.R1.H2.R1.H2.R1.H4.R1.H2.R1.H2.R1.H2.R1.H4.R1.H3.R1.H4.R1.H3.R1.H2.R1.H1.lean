import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2271731 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 8707709974640019669132) (lf 6510321755) (lf 3350935)) (node (lf 14027071633) (lf 94905178124558541550665770) (lf 131407277777063) (lf 3252619)) (node (lf 1286173) (lf 1153027620096835744) (lf 140203907735727) (lf 139654083887216)) (node (lf 2751766533) (lf 132506252353741) (lf 115457138711704186097745982) (lf 2751766533))) (node (node (lf 11074183301) (lf 12819226791) (lf 69825498701915) (lf 3342667)) (node (lf 83572884127876) (lf 12685107357) (lf 925801) (lf 3506559)) (node (lf 2214846487) (lf 127008023060679) (lf 132507192107185) (lf 2214846487)) (node (lf 127004935774371) (lf 5570600981) (lf 8657969249) (lf 127004935774371))) (node (node (lf 900803498022609028) (lf 106114751766697) (lf 1843297) (lf 3359067)) (node (lf 963870386419851410) (lf 106115691405495) (lf 7449960491) (lf 105564659515436)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 811091) (lf 53328528793629)) (node (lf 1044931881915957412) (lf 122060220711062) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 1302673) (lf 3691307031) (lf 843875) (lf 3408231)) (node (lf 972865490711134344) (lf 7084410014100092207262) (lf 16175177933) (lf 131953878499386)) (node (lf 123708011454621) (lf 14832738501) (lf 8523833403) (lf 123708011454621)) (node (lf 1053937981860438178) (lf 123709622509769) (lf 3326223) (lf 1053937981860438178)))) (node (node (node (lf 10872832132) (lf 4228259887) (lf 6510321693) (lf 3227975)) (node (lf 10134659219) (lf 855787295844155546) (lf 1071984270166769830) (lf 3449251)) (node (lf 18143888187405) (lf 598085) (lf 1144046262788374758) (lf 18143888187405)) (node (lf 95119098552453) (lf 123709085524113) (lf 140203773386943) (lf 95119098552453))) (node (node (lf 1122313) (lf 1450033) (lf 123710025195735) (lf 3342673)) (node (lf 47832446984211) (lf 12684992669) (lf 860201) (lf 105563317338136)) (node (lf 6375596055) (lf 1646665) (lf 141303419314385) (lf 6375596055)) (node (lf 127005875298467) (lf 1531274456746983444) (lf 17249067233) (lf 127005875298467))) (node (node (lf 24740957888517) (lf 132504104607917) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 1677893641) (lf 106115691372719) (lf 130857723322538) (lf 1490998)) (node (lf 53330676293661) (lf 1925325) (lf 974951) (lf 53330676293661)) (node (lf 32438747504683) (lf 729175) (lf 3350935) (lf 32438747504683))) (node (node (lf 1187857) (lf 104465886920854) (lf 6913024035) (lf 3441003)) (node (lf 50031738724379) (lf 1581121) (lf 62129856929895) (lf 139650862661696)) (node (lf 123708011454609) (lf 14832738445) (lf 2105533) (lf 123708011454609)) (node (lf 1417261) (lf 123159866687688) (lf 3359011) (lf 1417261)))) (node (node (node (lf 78582687194285503361908741) (lf 7449600047) (lf 15101305051) (lf 3408201)) (node (lf 1220629) (lf 1548349) (lf 7584161895) (lf 3187075)) (node (lf 121506572230805) (lf 112713432342661) (lf 62129856946257) (lf 121506572230805)) (node (lf 1368103) (lf 1008921229187940496) (lf 1153061708313116862) (lf 1368103))) (node (node (lf 92919001325701) (lf 62125695672337) (lf 123710025162911) (lf 3473749)) (node (lf 100615985504407) (lf 69823350956087) (lf 132506789404841) (lf 109961632350236)) (node (lf 14966595743) (lf 99135754527527676485861384) (lf 9445818464107209818288) (lf 14966595743)) (node (lf 1035927981531652258) (lf 103367511405016791359471638) (lf 17248952545) (lf 1035927981531652258))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 123710025179345) (lf 3514795)) (node (lf 88520954929289) (lf 140200686117023) (lf 7315742765) (lf 1753174)) (node (lf 106113677910173) (lf 6241787981) (lf 8523800663) (lf 106113677910173)) (node (lf 102816082665643) (lf 6510288969) (lf 3211529) (lf 102816082665643))) (node (node (lf 5436088337) (lf 104465886920854) (lf 1603338648525766692) (lf 3408241)) (node (lf 102814874558611) (lf 141300197744817) (lf 69826572574767) (lf 123159664394326)) (node (lf 11476967587) (lf 44535388905489) (lf 15906611389) (lf 11476967587)) (node (lf 90673421184014633310388236) (lf 1794139) (lf 3227943) (lf 90673421184014633310388236)))) (node (node (node (lf 13221568645) (lf 16040468655) (lf 14832738461) (lf 3195211)) (node (lf 1946329093) (lf 106115557187757) (lf 7584161895) (lf 3383707)) (node (lf 121508719730837) (lf 56630687899719) (lf 111225898279995991999184944) (lf 121508719730837)) (node (lf 56628540203047) (lf 745555) (lf 8658083937) (lf 56628540203047))) (node (node (lf 110511187435657) (lf 132503030849709) (lf 1008928926708973726) (lf 3408215)) (node (lf 118209782145171) (lf 69823216705583) (lf 128108541313192) (lf 105564391079976)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 974947) (lf 12819095703)) (node (lf 92919941079177) (lf 122060287959238) (lf 1157564758318907584) (lf 92919941079177))) (node (node (lf 918820095555379332) (lf 3959840787) (lf 9445746397716005191840) (lf 3457381)) (node (lf 720660063086346376) (lf 140200551866543) (lf 7315497005) (lf 2080894)) (node (lf 88521223381137) (lf 100344827939109294114897932) (lf 7986667575) (lf 88521223381137)) (node (lf 129205167038635) (lf 729113) (lf 3162383) (lf 129205167038635))) (node (node (lf 14026940557) (lf 450585) (lf 108203214782563847118798918) (lf 3359091)) (node (lf 120409073868947) (lf 1153027620231151792) (lf 140203907735787) (lf 131956428636256)) (node (lf 24741763391523) (lf 62128917192721) (lf 69826438225983) (lf 24741763391523)) (node (lf 130303739076749) (lf 14832853147) (lf 3326257) (lf 130303739076749))))) (node (node (node (node (lf 1204357) (lf 8707709976289488437388) (lf 53332555816989) (lf 3522881)) (node (lf 14027202705) (lf 94905178124558541550665754) (lf 131407143297191) (lf 3375481)) (node (lf 18143888236565) (lf 1613893) (lf 140203773485287) (lf 18143888236565)) (node (lf 3020201989) (lf 123709085556881) (lf 115457138711701987074490430) (lf 3020201989))) (node (node (lf 13221666949) (lf 16040452263) (lf 69825498701911) (lf 3440973)) (node (lf 85771907383428) (lf 106115557073053) (lf 7584161865) (lf 92369177608216)) (node (lf 4228128799) (lf 14362935495) (lf 132507192074449) (lf 4228128799)) (node (lf 100617059377319) (lf 1531274456747098180) (lf 8657969217) (lf 100617059377319))) (node (node (lf 900812294115631236) (lf 97318390276241) (lf 53332689952801) (lf 3473755)) (node (lf 1253401) (lf 106115691405487) (lf 109412288176133265261609002) (lf 117659287601196)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 811059) (lf 53328528793625)) (node (lf 1044928033423917192) (lf 1777753) (lf 3285391) (lf 1044928033423917192))) (node (node (lf 1433745) (lf 34638307581975) (lf 876643) (lf 3424615)) (node (lf 972865490711117960) (lf 9371810785588751483038) (lf 16175177901) (lf 117660629778496)) (node (lf 106113677861009) (lf 15906480325) (lf 8255266875) (lf 106113677861009)) (node (lf 1053944579064430763) (lf 123709622509721) (lf 3195163) (lf 1053944579064430763)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 53332555702301) (lf 3293511)) (node (lf 10403094675) (lf 104466222637226) (lf 127558852591782) (lf 3473785)) (node (lf 51129237020685) (lf 4899512325) (lf 1144046262788374702) (lf 51129237020685)) (node (lf 94569275629730) (lf 132505178546321) (lf 140754603065566) (lf 94569275629730))) (node (node (lf 40133315338245) (lf 26941055115281) (lf 140202833862875) (lf 3375445)) (node (lf 47832447049751) (lf 864795044787617948) (lf 7584161865) (lf 123155503644696)) (node (lf 10805829787) (lf 44535120453701) (lf 132506789224625) (lf 10805829787)) (node (lf 127005875364007) (lf 1761367) (lf 17249067201) (lf 127005875364007))) (node (node (lf 42334217805837) (lf 132503030833297) (lf 106390194929471083827036192) (lf 3408225)) (node (lf 2214797321) (lf 106115691372703) (lf 1941613) (lf 1523770)) (node (lf 53328528744465) (lf 1925339) (lf 974935) (lf 53328528744465)) (node (lf 32438613270563) (lf 53332287348809) (lf 3490053) (lf 32438613270563))) (node (node (lf 3288473609) (lf 12752183462) (lf 7047241797) (lf 3457387)) (node (lf 10404224882845128286226) (lf 96718788228421268288176160) (lf 69826572574827) (lf 117661166649416)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 1941725) (lf 2617548835)) (node (lf 59926403964965) (lf 123159866687640) (lf 3522851) (lf 59926403964965)))) (node (node (node (lf 9463472261) (lf 11879702699) (lf 14832853149) (lf 3457353)) (node (lf 1677893651) (lf 35738222026797) (lf 860263) (lf 3219847)) (node (lf 121506572230797) (lf 13691846853) (lf 70926084202577) (lf 121506572230797)) (node (lf 56627600613411) (lf 1080978823225868432) (lf 140203706269886) (lf 56627600613411))) (node (node (lf 110511187370117) (lf 91880723694654925561987088) (lf 140202833862815) (lf 3490133)) (node (lf 118208171548823) (lf 69823350956079) (lf 128108608430249) (lf 131951865233436)) (node (lf 10671579287) (lf 128107668906183) (lf 9445818464106941382832) (lf 10671579287)) (node (lf 1384489) (lf 103367511432038939215052822) (lf 17248952513) (lf 1384489))) (node (node (lf 95118293049477) (lf 132504104607889) (lf 123709890961617) (lf 3375461)) (node (lf 119307817394327) (lf 105015911309487) (lf 7584194637) (lf 1835104)) (node (lf 106113677910169) (lf 6241755205) (lf 8523800631) (lf 106113677910169)) (node (lf 129204361732267) (lf 794713) (lf 3227913) (lf 129204361732267))) (node (node (lf 5436219409) (lf 4362526761) (lf 1603340847951675428) (lf 3441009)) (node (lf 120409073885339) (lf 106115557105825) (lf 13503584177088541573166) (lf 126458199326806)) (node (lf 11476983971) (lf 62128917192781) (lf 140753327849660) (lf 11476983971)) (node (lf 90673421238059478307651596) (lf 6376104027) (lf 3309863) (lf 90673421238059478307651596)))) (node (node (node (lf 10000375941) (lf 11745452199) (lf 1008927827197264028) (lf 3244363)) (node (lf 86321931657363) (lf 106115557187741) (lf 62129454243913) (lf 3408255)) (node (lf 8117288054694580748428) (lf 179226167279687) (lf 111225898279995991730552880) (lf 8117288054694580748428)) (node (lf 10846928735012546469922) (lf 679955) (lf 8658083905) (lf 10846928735012546469922))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 1144037465621479582) (lf 3424599)) (node (lf 118209782210711) (lf 69823216705567) (lf 1925227) (lf 117659019165736)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 974931) (lf 14966579351)) (node (lf 128104447402149) (lf 999917878962077846) (lf 3187075) (lf 128104447402149))) (node (node (lf 918828892453732493) (lf 1499191) (lf 9445746397716005126304) (lf 3506533)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 16175177963) (lf 117659958689846)) (node (lf 106113677893785) (lf 14027432133) (lf 1693423836555182168) (lf 106113677893785)) (node (lf 102816082649251) (lf 6510288969) (lf 3211535) (lf 102816082649251))) (node (node (lf 10805715081) (lf 532521) (lf 108203214782563847118798886) (lf 3391859)) (node (lf 837756402579759250) (lf 1153027620231151776) (lf 132507192090799) (lf 139653010145376)) (node (lf 2751766563) (lf 12396644407632368042000) (lf 115457138711704186634747998) (lf 2751766563)) (node (lf 6936768500368374268044) (lf 14967070875) (lf 3359031) (lf 6936768500368374268044))))) (node (node (node (node (lf 1335429) (lf 3288719403) (lf 6241869853) (lf 3547567)) (node (lf 7674638256168252833928) (lf 94905178115550791936065562) (lf 130857454854342) (lf 3408249)) (node (lf 51129505521691) (lf 5167980613) (lf 140203773485231) (lf 51129505521691)) (node (lf 10773096719422698307588) (lf 132505178579089) (lf 115457101795695841518534718) (lf 10773096719422698307588))) (node (node (lf 13221798021) (lf 16040583343) (lf 53332690001951) (lf 3457357)) (node (lf 85772108734596) (lf 12953559213) (lf 7584161833) (lf 1245208)) (node (lf 6375612447) (lf 15436677319) (lf 132507191877809) (lf 6375612447)) (node (lf 127005338443943) (lf 1531274456747098132) (lf 8657838145) (lf 127005338443943))) (node (node (lf 900812294652559497) (lf 132503030833321) (lf 106390194929471084095537232) (lf 3277149)) (node (lf 2214797335) (lf 106115691405471) (lf 16040960235) (lf 131952938975276)) (node (lf 53328528777241) (lf 181426532859980) (lf 13651140118577370775602) (lf 53328528777241)) (node (lf 1044931881915957384) (lf 6510288983) (lf 3293443) (lf 1044931881915957384))) (node (node (lf 1433759) (lf 93696104730988573316399126) (lf 811043) (lf 3457383)) (node (lf 32437673631771) (lf 9371810785588483047582) (lf 15906480301) (lf 123158187999296)) (node (lf 123705863905425) (lf 13758931085) (lf 8255135803) (lf 123705863905425)) (node (lf 1053944578930204834) (lf 119311441666201) (lf 3522845) (lf 1053944578930204834)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 6241755165) (lf 3342663)) (node (lf 10403111059) (lf 104466222637210) (lf 130857387475110) (lf 3506553)) (node (lf 85837127663780156267462668) (lf 630853) (lf 1144045712696983726) (lf 85837127663780156267462668)) (node (lf 94569074278532) (lf 132506252353681) (lf 140754603065534) (lf 94569074278532))) (node (node (lf 9740061028098951421956) (lf 62125695672361) (lf 123710025195679) (lf 3391829)) (node (lf 100615582834835) (lf 1564735) (lf 7584161833) (lf 131951596797976)) (node (lf 10805829783) (lf 99135754527527676485877828) (lf 9445818464107210014928) (lf 10805829783)) (node (lf 819750800968704162) (lf 103367511432038939215151174) (lf 141304358904033) (lf 819750800968704162))) (node (node (lf 9887797112474236461060) (lf 106114751733905) (lf 106390194929469984315408416) (lf 3440993)) (node (lf 84122774184073) (lf 140200686117047) (lf 7584194667) (lf 1572928)) (node (lf 87045020344130017658339344) (lf 15705260236) (lf 974903) (lf 87045020344130017658339344)) (node (lf 58827831877675) (lf 6510288983) (lf 3514795) (lf 58827831877675))) (node (node (lf 5435957257) (lf 12752183446) (lf 1603340847951921220) (lf 3309935)) (node (lf 87421711769747) (lf 106115691421873) (lf 69826572574823) (lf 131954818023496)) (node (lf 87650737709102135901454371) (lf 1712209) (lf 1941693) (lf 87650737709102135901454371)) (node (lf 59927477723173) (lf 119311374549144) (lf 3178789) (lf 59927477723173)))) (node (node (node (lf 10000343173) (lf 11879702695) (lf 15101305037) (lf 3490121)) (node (lf 1946329107) (lf 35738222026781) (lf 7047274569) (lf 3416479)) (node (lf 121506840682637) (lf 13691822212) (lf 62129856716849) (lf 121506840682637)) (node (lf 56628540153895) (lf 1080987069898653840) (lf 2105473) (lf 56628540153895))) (node (node (lf 110512261111941) (lf 97318524526761) (lf 140202699612375) (lf 3539285)) (node (lf 118209782161559) (lf 69823350956063) (lf 132506789159081) (lf 1376296)) (node (lf 12819095707) (lf 119310502109321) (lf 9445818463007429755056) (lf 12819095707)) (node (lf 22542605918217) (lf 122610110881943) (lf 17248821441) (lf 22542605918217))) (node (node (lf 112711552966797) (lf 3959873587) (lf 123709622460577) (lf 3391845)) (node (lf 119307280507017) (lf 105015911309471) (lf 7584194605) (lf 1884262)) (node (lf 123705863954585) (lf 5167947789) (lf 7986798679) (lf 123705863954585)) (node (lf 102815948431523) (lf 6510288921) (lf 3326217) (lf 102815948431523))) (node (node (lf 10805715085) (lf 532535) (lf 1892455) (lf 3457393)) (node (lf 102815008776339) (lf 141300197728433) (lf 13503584176538450182190) (lf 131955757547606)) (node (lf 93469629776035) (lf 62128917192777) (lf 2089087) (lf 93469629776035)) (node (lf 90673421238057828838834188) (lf 104576584825608357357961242) (lf 3309867) (lf 90673421238057828838834188)))) (node (node (node (lf 11074117765) (lf 12819226795) (lf 1826911) (lf 3260747)) (node (lf 86321931657349) (lf 12953559227) (lf 62129454243881) (lf 3441023)) (node (lf 8117414157133615939732) (lf 179227241021511) (lf 111225898279994892218925104) (lf 8117414157133615939732)) (node (lf 10847144907794660253730) (lf 6107619411) (lf 70927023743073) (lf 10847144907794660253730))) (node (node (lf 110512261243017) (lf 132503030849705) (lf 1144037465621446814) (lf 3473751)) (node (lf 819742003801809042) (lf 69823216672815) (lf 7449976939) (lf 1409068)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 1007715) (lf 14966841503)) (node (lf 97318121824393) (lf 122060287959190) (lf 3195139) (lf 97318121824393))) (node (node (lf 918828892453707908) (lf 3691405335) (lf 9445746397715736690848) (lf 3539301)) (node (lf 972865490711134356) (lf 140200551833775) (lf 132507057873069) (lf 109963645616186)) (node (lf 123705863938201) (lf 14832771277) (lf 8523833451) (lf 123705863938201)) (node (lf 129205167055019) (lf 53332287234073) (lf 3244303) (lf 129205167055019))) (node (node (lf 11879456905) (lf 532505) (lf 108203214755541699262988326) (lf 3424627)) (node (lf 981871590655615122) (lf 9445602264933595480224) (lf 140203907735783) (lf 131956831289446)) (node (lf 3020202019) (lf 12396716473473078755344) (lf 115457138711704186634747966) (lf 3020202019)) (node (lf 8707709976289488486564) (lf 122060556427418) (lf 3359035) (lf 8707709976289488486564))))) (node (node (node (node (lf 1335443) (lf 3288719399) (lf 6510321741) (lf 3211591)) (node (lf 1812111379) (lf 105016045559979) (lf 130857454854310) (lf 3424633)) (node (lf 15944730714125) (lf 5167980613) (lf 140203773452463) (lf 15944730714125)) (node (lf 95119098552483) (lf 132506252353737) (lf 141304358756543) (lf 95119098552483))) (node (node (lf 7231862348606289805445) (lf 8781505959783715651750) (lf 69825498701855) (lf 3178833)) (node (lf 1237015) (lf 12953559197) (lf 860233) (lf 102264782405656)) (node (lf 6375596059) (lf 15436792007) (lf 132507057660081) (lf 6375596059)) (node (lf 127005875314855) (lf 1531272257321074708) (lf 17249067249) (lf 127005875314855))) (node (node (lf 24740957921293) (lf 106114751766673) (lf 106389051217826615441096736) (lf 3318163)) (node (lf 2214797333) (lf 140200686117051) (lf 16040943787) (lf 139649520484396)) (node (lf 53328528777233) (lf 1794253) (lf 1040503) (lf 53328528777233)) (node (lf 1044931881915941000) (lf 5973401673) (lf 3326211) (lf 1044931881915941000))) (node (node (lf 11678236816) (lf 105015642742935) (lf 7181492323) (lf 3506535)) (node (lf 32437539397651) (lf 9371806279240076607646) (lf 1957999) (lf 131954281152576)) (node (lf 123708011454617) (lf 15906611405) (lf 2105581) (lf 123708011454617)) (node (lf 1053944579064422562) (lf 123709622395033) (lf 3178785) (lf 1053944579064422562)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 12839366271999406604316) (lf 3375433)) (node (lf 84672462880915) (lf 103366643761306) (lf 1908841) (lf 3539321)) (node (lf 85837127663781805736230924) (lf 565253) (lf 1974385) (lf 85837127663781805736230924)) (node (lf 94569275629700) (lf 1080987069898653896) (lf 140754602934462) (lf 94569275629700))) (node (node (lf 92918464454789) (lf 62126769446957) (lf 140202833862871) (lf 3424597)) (node (lf 118207768879251) (lf 69823350956091) (lf 132506789404873) (lf 1277980)) (node (lf 12819112095) (lf 99135754527523827993837576) (lf 9445818464107210014896) (lf 12819112095)) (node (lf 1035923583082487970) (lf 103367511432038939215151126) (lf 141304358904001) (lf 1035923583082487970))) (node (node (lf 95117487743109) (lf 132504104607913) (lf 123710025212121) (lf 3490145)) (node (lf 119307280507029) (lf 140200686117039) (lf 62129722712109) (lf 1638472)) (node (lf 88521357631641) (lf 1679437) (lf 8523800679) (lf 88521357631641)) (node (lf 10994736881380318601250) (lf 5973401673) (lf 3547567) (lf 10994736881380318601250))) (node (node (lf 3288604689) (lf 12282282134) (lf 1603340847951921188) (lf 3342703)) (node (lf 102815008792731) (lf 141300197744829) (lf 62129856897071) (lf 139651399532616)) (node (lf 11208532131) (lf 53331750395977) (lf 1810621) (lf 11208532131)) (node (lf 59926403915789) (lf 123159866572952) (lf 3309861) (lf 59926403915789)))) (node (node (node (lf 11074084997) (lf 12819243183) (lf 15101304989) (lf 3162443)) (node (lf 1946361877) (lf 33539064438813) (lf 7047274537) (lf 3359103)) (node (lf 121506572181645) (lf 1630279) (lf 111225898279995991999184976) (lf 121506572181645)) (node (lf 56628540137507) (lf 712787) (lf 8658083953) (lf 56628540137507))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 140202699579551) (lf 3359063)) (node (lf 100615985488019) (lf 69823216705591) (lf 131957033582792) (lf 100066832859176)) (node (lf 14966579355) (lf 128107668971721) (lf 1007735) (lf 14966579355)) (node (lf 97318121824421) (lf 122609976533143) (lf 141303419248833) (lf 97318121824421))) (node (node (lf 774704907479523460) (lf 3959840803) (lf 9445746397716005191888) (lf 3424613)) (node (lf 88520954912905) (lf 140200551866551) (lf 62129722466349) (lf 1966192)) (node (lf 123708011454623) (lf 7315628109) (lf 7986798647) (lf 123708011454623)) (node (lf 129204227498147) (lf 729161) (lf 3178765) (lf 129204227498147))) (node (node (lf 11879456909) (lf 450601) (lf 61029942616135) (lf 3482023)) (node (lf 120409073901723) (lf 869299194305052832) (lf 132507192090855) (lf 139652339056726)) (node (lf 1351717) (lf 53331750363153) (lf 69827243663423) (lf 1351717)) (node (lf 90673421238059478307602444) (lf 14967087323) (lf 3522861) (lf 90673421238059478307602444)))) (node (node (node (lf 13221601413) (lf 16040452267) (lf 53332690034775) (lf 3293515)) (node (lf 85772108734610) (lf 103916399599773) (lf 7047274569) (lf 3473791)) (node (lf 8117414157133615890572) (lf 179227241136199) (lf 132507192107217) (lf 8117414157133615890572)) (node (lf 100616656707747) (lf 5839151123) (lf 70927023611969) (lf 100616656707747))) (node (node (lf 756688309946753156) (lf 132504104607919) (lf 1144036915530088606) (lf 3490135)) (node (lf 963857191877664914) (lf 69823216672799) (lf 7449960547) (lf 102266124582956)) (node (lf 1318945) (lf 8560262138234951729288) (lf 1007699) (lf 1318945)) (node (lf 792726454291169416) (lf 118761685827734) (lf 3227907) (lf 792726454291169416))) (node (node (lf 148437157003280) (lf 4228309015) (lf 9445746396616225063072) (lf 3359079)) (node (lf 972861642219094152) (lf 140200551833759) (lf 15906726061) (lf 117660227125306)) (node (lf 106113677893777) (lf 14027432077) (lf 8523833435) (lf 106113677893777)) (node (lf 837765199746654370) (lf 6510288921) (lf 3293455) (lf 837765199746654370))) (node (node (lf 11879587985) (lf 335897) (lf 108203214782563847118569510) (lf 3506547)) (node (lf 981886983952621714) (lf 1153027620231053472) (lf 132507192058031) (lf 139653412798566)) (node (lf 3020234789) (lf 132505178579145) (lf 115457138711704186634616894) (lf 3020234789)) (node (lf 8707709976289488486540) (lf 1810525) (lf 3440955) (lf 8707709976289488486540))))))
set_option maxRecDepth 524288 in
private def p2271731 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x101c310467f89d6181233ec5510ea1155e2a784ed0af9125e2e28609063906562ab8195092e19ee230847c8cef04d409e83fc8ceb0a9427185728bb31084213871e8887110c28e4469839611a42ec422b8456011c0fb44a389aa128a335c3730e3d17060e485c08cd308b428e466582660234060465183aa061c0cf817485330b0414c82f70f32191e058826c8c87090417b464180720e2c0424633805e0212144c299046e091c144461988c6092a144c2c50512019a07cc0f900111806167863281b70f9406d42db853e0b6a2e3c6010b8d17e630085f88bab18042ea43458c8e0d1202fc64700bd000632380008c17191c30545f18d0217c2304c6810c11181634986188b7b1a4c2de45cb8d22172a0b6c60502d917de30285f68c3f1a2430f45eb8d2a17aa008c651002118fe328863e8c2b194430a45e98cee17a22eec6770bb9189633b86748c4719dc33246138cee184a2efc6990bbd176634c85d88a8b19fc2a2461f8cfa15122f5c67b0a89130e33484c28bd319ac26143f58c860fd22efc64107e90d6631183588bbb18941ac43458c3e0d120b6c5eb02d917662f4816c80bf177c02f45cb8bb2017a2e2c5dd00bd00462e580108003171400045c78b8e0002195c3cb0655036e00980da8ecf16743b344ef8aae13ba3d8c4b50f611dde2d387768ecb124c3b247b389621eca3dac21f0f691fc627687ef88c211ea3d0c3210f4116f62de80008fdb00bc0df41d783ae07f2399c68b0e1e11ca2fec6990bf901fe03f87328cf302e4136424b8d3219e211cc24b0472019a3f5c1d505151fa634b86828fcf00dc3dd80e306d2006c02e43b9883a0ee23f2c0bb04d90d9e1b3836903fd1f8e05180d88fc3140429843bb816a0eea3efc03d01c51f761ae83670a611f6e2a484990ab51f6607e828c8bcf0e841d1432b888a0cac1d6414d80be05342ec86910bcd1f5e031806105cd1aae1e983d90d551bc61e983c90de11f5618a83428fa70ab417e47d18272023a1d0c541074211c23e7c0af07791f3605385828e8b09b413580b10e891f2e0d1826a8f93008405147c787ee0ee237fc5470dfd1f161b0835d06711cbe17d830102721cba3e1c2cb0592019a3e0c24d0e5d1efe16e82df00cd1ef605a80e08f7700dc04247b9894211bc29c855a8f6f0e5c1d847b5898e07820fdc18703aa07ea3d9c1a509fe121a3d8c2510f5f00ec0e2439d873a107c1d647ad8a961eae250855a8f5300f40e247a7814e0ec22e9c6810ba51e9612082f88c4318841a2473184de09b411087308f470e5c1e38309074e196423647a1807a0cfa3cfc19104dd1e2e184878a8f3b10741e0428981de0a223cdc31908f91e66123823700cd1e5e23c84e70a61176e2ed805e8f2b118423c40ff826e03fa3c9c60305d51e460d3826a8f1f156c32a87648f1b02e4137461b8c360d123c5c46108d91e2605a83be89470c2425184728f0f10243c1478588e215041d3478387a21e0a393c3090e4d1e0e18483a88dff152437f4781816a09b23bfc24f0a69034606881be8e1312d429a461d833e09aa2e1c3450b86187230bc1550e11175e05a826e809b0dcc1bc8345009a185c34885d68c6f1a6431b418f85820a320c5c18b000a063a3bec163049a0bfa3bdc1310ef301fc033477789f21dd626d852c8ee713dc24247718162019a11ec23d00cd1dbe19084848edb001c05140db8036007c06d83b706751dae129823f00cd1da603f821900cd16ee2dd861706891d9e27684230b011d96230846e8ec70de428e4761864e12cc19144bf898a142c112821f051512f625e84bf08d910ee09b83fb0875160e1cb83ae80db0cbc036832c8b03160c29b85808ebf1584140475d844608640e2462f8d1218ba16dc1d100ce03bc16a828c83a3074416d475b844207123acc4ed0a2d1d5e19083c08c3318641a242db85a60a2a16cc2d905b6019a3aac26d0d911d4e0ea828e858b0b0c1624751884615fa3a7c12b051a0a3c39fc12f0e7d08d611a80668e9b0ab4136474b8a0216323a4c2cf05a2019a3a3c1c502de071a3a2c1a300cd1d0e150828c8e830b5c136473f843a019a39ec2cd04d91cee180812f05f11ce60cf826e8e6f118424984708e6b0b342c642c5858a019a32cc6590cee18c2383c1a30e0d1cce10b8731825e019a383c2c904d1179611d81a30389173e2e785e48cab1c1c32a472f8476019a396c6950ca91cae0e381c502de06321adc341067e0d6c18a472987921c9e1cb83a68e3b0c8424546c588120f4c1d445e38d26178a316c71d0c591b063608241048a1b9a360c6c1049e1b12392c70d0d091c8e1c383408caf1a2432b4721856e15fa38fc05f068a176c34986188c9f1944327471d8d2a192a331c6890cc51c6e204814908911a5e34c86968e33198c344869c8d0f1a24343471788f61c5632f86828e2704cc04680bc8c771a74344863a8e2304d41fe470982ca019a319c2cd0c6519e633c85448bc3093c0a982fe8b93017c2e485e08c670b441278067006e1c222e6c5cd0c65079e10181ff02e2079a32fc6990cbd17ee34c85fa8b83000402f85bd0d26176a2dfc0010b8216fa387c6770cb1180e2e786028e1b1a54316470b80020d142df86810c351c260e281c702de06c2383c6950d091c1625881a7038913be0cc84ef08f51c0e201841f08911bf625084930df9) (q (ReplayFast.packedGroup 6 0x11a2065c24301951e2e24a878a84cb154c132474b8b5e1d2a092c55f02491a562cf86948fdb0f24404474f80c21d3a3b7c27f0d691c76257876e8ceb16cc33a466387320e6c2e3860d0c420c6c40044d387ee10fa1d3c461072e0c641e3830908fa21541d34029878e0c641cb8461092a0c2423886530cb618dc30a85cd07620cbc1d380a70052024406f424b8aca092a0ecc1d9051d13360308037018203821f7c24d10f10cce18483a6860b0b0413540cb83121fb2064c3c106660ef2062c27f0d6a22642ce827d07be151c36680c50d9e032406584a1018e135426984cd0ab61af434186850482197c34b870d060a108c10386d1109e0f7636a83b9834e12cc38e43058af6160429f8561055a0f5436582f70d5e074439a42078846108441640cb87be1b3c06485470b3a12842ad868b0c4a146411480cb0daa069c25988888197167425085470ab61a2c312851706f20dcc28c86850e5a1a0c34b865f0c6e096c230888108f21d94103819102d621140cd82ad0be609a4305805f014e0c6c21385828193139c27686d5034e12cc24340c789aa226a062c4ab06ea0ca42a383df0b3a110406183ef0ab61a14346870d0e5a185432780c50da2032423a8325018e0ee422540c786ea16741ef84ab0a8e156c3458625113209fc35a827d0d9a1a14386872d0d1a185432780c50da20324276851b045202943418697027e050c0a280cb018e052c35783310ff2221418286cb05721a2438f82ad099e209417b40c587be12ac2ce85470ab61a3432786830c6e108c2c180c5109903261ba83ab0cc60c7c303830907ba0cc4203840101921814266886c8cc70c2419643dd87ba208c22645e58cc61a7434440178bca068c11d88a1002e0702450c0630082179244fc7c30fca019a44ec1a305a609aa44dc2a50d791e9615287a4913309e43644897812e1e1a33dc4950cf5225605c83c086ef0ddc225479b892a11843cd489386ee0cc2130c26108f92246137813904d5223e09e83c090470c2406580c71045223616b858c89d30ec431f8544898713a40e684c29047208c3c146998c7e196a289c30908c21e2c32986990cbe144c23c488b83460b74135402f848600bc43bc189038d206640c83b0811b023443b488984d6071401d87c2910b0b0414d826d04d6068c442824d00ce04cc0c74829829210244144887856e1a421b1c3630629221614d873505ed220e16082f88e970b3c3a548299052112212fc551084618dc34b858304be19f228ac51508f51fc62a787f090fb1f0c43e8066898b1314286426584aa0adc132488188c221fe248847a90fb02dc136487b807a071a43cc03b038d21de09980be90eb13dc24648738086038200ac0dd002a038200cc019062921c6095877890df0874110817489bb0a5c14141d789ba075a436c3a70a8211b2435c0ad04dd21a61ba8444902b118c40a4867849a08ec3e1806704e302c413848658b56163a201c40308421112431c65508dd218626a86be90bf02c4070485d81c604b406f42078416081c23d485b834e175a39ac15f0e691dbe27b876e90b313dc243473582a2019a38ac15b06010ad639a82cd05f60be415a876888ff1c5423f48578d361cb4236469988da1a6419648558c4618c2429c0a704dd20ae20e882a856b04b413642b385660ad438f485189e213ac38f41c3802a00840e1482390460cc2414c8290c95213e248854f09da1e523f8c4910fe121361ba844a90970d8418a484981c60224060462d880e0c142e1862d0745210e2ae8842908f0e5c1d647ff899a1ffa422c4ed0aae16042ae85d89087157c38f48418abe15ea335c3790cd506d624a8461036920fe26a851890531c341d24613884611120dac6390c7a1cb4309862308e20cbc0da847c8eb314fc41440a58b3a1d6204fc09f0006029241ec24d060120ee1d288398e1a18e241bc46d106b19641d1482b9056162a419c0e101be056405148318c0e0c6a417c37f06d5078610d817303c108f6128823c905b0c6c304861a83571f0c135826d03561dc240fc4d1103d1416282858c9057139c23c48298aa2108c2bd47518aa218dc34b83ad0ea215ea413c46d0a820e8a412c6af05461af2411c6130c6120860748124903f118c3494121824204a4224481d84ae11942f5481b88c611b240cc54108f9205e27c858a902b186c23285be902712bc0d4848690231cb4386830f03021e12407c2b70af92036275857c8df7119437d480b8cfe1ad2400c4e908f11fee3fd880109a61812404c54b0b05201e35e84df89ca137c1a648058a9a1b2237dc17b08dd19fe13f86a4881f051c22643f38a3a19fc1bc85da86a70fcc1d28353081d1be620084488c8b16ac2da86fa8b4f16a42d386f88b870dcc203844486a70e941a983a6881f170c322840e8bbf0e64074840507e6177a401c6d90b561b321f9c39907e60e92092c399080210842ef4123824604942bf47f78ac2109c3fb467f8a3a14641b9867e8573158415c84f10af920063fd8473061a18123ffc4d30c350abe157857e8fe70a943f947fd89da153c2bd47fb899a118c23747f9873210041d247f7857615fa3fac0e705091fce18082fb05961e623a8c31709ce121234cc72d0c211a562b082af0cf91a4e0bf846e87ab0f5404b840907491a462b0867c8d1315842ab463b8af618ec1d646818802) (ReplayFast.packedGroup 6 0x15e625a872288ff0f5c2ad42e5872e0f1c172427385621b2415686a504d60ab413d87810da2087c0c8819f034e068c19383bd04e50e9e24a83a684e71b5436783c904e50ef630b827b07ce00f442f80e301c2019c04483890d6e0022139c273093e0c642bc847f0ab507860f0834b0fb10d9e1cb83c90749087e2ba82e90b3d02e605c83bc83cf0d9c1b487dd043e079a2cfc27d00f61a922a2c20d08f513a62ea8628898f0c341d444bf880e0dcc22643538a7e15741a942618632125423085eb09d21984130447789261e5203dc6cd04ea01ea21dc5cd0a8901ee03d86c88797108c1e58868853f13b414f435b90a2210c2be42e38b0215fc2af885085a718ac1d141fb86b6009419f418183020b4a09ac13503f50b562f7831c80df01bc43742d3861e11c2150c3090e6d01ee03d86d8853f197c34b847b0a7a1ff203dc07b0da50a3e14f83ae80f701ec3664273893e0c6445b41118892035623b855a80f701ec08880d50c160b4c0d3859f0da2108c35788530c9209ca088c0d50c1601ec16981a7114a2244135822500ce0b8c01b8159054222d407184bf0a1616e42638111051d0b4e0d3814f816a1e344608739114e002203dc59f01aa01ec46786d50926118405a8789077a09bc18b841d032211f4357866707a610ea03dc59f0c16035446486f10da201ec2ad84930da901ee21186830c6e01ec01e814f014e1fb20a7c8c501c101ee34186970d2a108c2cf86d50c6e124c3f6814f014e0c6413686dd05aa0b4c1508067013a01ec01b809b10652326447809b11911ba625a86e8919f167c36884230daa1bc4249855b0d5e10ec34648b7916e156a464c0b5119e223a45bc14f0d0509ce1e2871a829f18dc139814e8dd30e2c1a0407b81be0374374807b00cd223e05a80df01ba01ec398486f80e6112a37cc4210df1035606a86d89053061c11a81be852b0a5435740d581aa1b4a0a7c697029d11de327868c8877193c38d40d581aa1b320a7c6370cbe0eb429f85410afe21bc23e409d8062027415980d9029e019a159c03702b20362157c14f116d03561e1860b087611dc05680b101aa0f9405386d501a6167c32682af08461b42157c6830d2e18dc2cf82b300ce1fb444e82af0dbd1936249855a856701a42cf86830d1a18dc34b864f0fda193437a84ed0ffa170c2c0855d0abe0aca326c03d096a08f43208747038e007400444778876182c06a83e5007a167c1e1826f033e223c36886d508460e5c23b80d9012220a435744778b3e09b41568423072e11dc09f88d5089111de324864d0c6e1a5c34383ad0b0211dc2ad488f9192231c06c443b81aa10ec04883e9016a0f0c13682ad064a1b54367859f093e216e2ad86830d0a1a5c38683330f3b14fc42d443b8c160fa405a826f033e0354192843b111e0f0c004803101b204fc36a86cf0b3e127c2ad868d0c9e1e7446ac4090d5d1e763ce8448911f0fa405a888f0136233e04e826f033e0022447c3e9064a223a157c561055d223e05a826d04de232411080d9006e223c033483588c20c2441a8470836b0c240da485b8f3a15fa374c2d304d2086c14546e789c20d32372c4a90ab51b8e21187ec81ab233c37286e90c16166442d86e30846069c1e1826f1122029c06a88b50dce1fb431b86830f59233e46786d291a71a0c2ad48d181960022467c60b0db2216c36885a5034e0f0c1f4803d0966214c0e286830ab6069c448823d119b128436b4853884618dc42987ec86ef051c1bb460b84f6090a2f9c60b0be5211e211884684f709ec35a42938d960a4c35e45e786121cb438685e70f05232e0d384b1091521a62ce88689193034c46248c78136027400448c582b21cc221dc0b9011e10ec44a41d583aa1b62461c77d11590cbe197806d005923060d3826890cf069c43348bf84a614d245ec1a710ce071245dc16302a6019a45cc0dd01c602cc01b8066916f056403348b5847a1c12459c4e7114922c629680830a5d22be0d4848a915b1efc3a248ab878a0f4437548a98072019a453c031002a037c03f8021037d22962468761090d228e25884fd091122862588854856b16ac15a474380ce03bc3a146f38a92152c37948898942129c376488589c20dfc296486f83220ab4134485589fa121a3a9c311067114e629c87528fd71294237475389aa129434946b980f600fa35bc023067516e62dc857286a311241a8844a8bd313ac2f4440f86f2103a2f7c5c70c19137e0ad864287671c4c1e04001800217bc0c242e586320eb216dc15b05ed0a7e29f87fc851305cc0d64273814e0eca100c891113a019a0fdc6b904ea1ada0f8c4a90d6907562a886d0826b1b3413986c881e704d413d80f3030e1ad2079c29f01e607540f884df040104d6144829f03aa07c4145828f026a07ec121c2430d710a2614f80f303aa07c414484df03fd090e13d86cc83e30a7c0f887ea83f707ec11ac243046907e632a876483e30754079829f00aa01441a682c505b20a3c09a82db05ca21bc11281f9099103ce14f80f30ea5013602681f0908b129c416c30907ae21b2411c4db0ae519b62bf82110af5017e02f866c83bb0b0c0ee828a90430c0417d82530e91202601b80d887e716741f945138b3a211224dc49b0a2500a62aa802884bf0f1412f462d87a218b22efc5650bbd18ee2a8863a90031594410446984ae))) (q (ReplayFast.packedGroup 6 0x10b621686d2885710ac369442f885e1b4a1c0c3810da5105620a86d28b5b16b4369415d82ba1b4a20bc4170da5113e22786d28b6f16dc36945b18b621b4a2d4c5a90da505860b086d28b6b16d4369477589ee1dd2451c29d0b66093c2e048a18642122a44ec1a70bad222612787a890f316bc43c40d19176068c06887068727210c1c94883896a21ea414c1a1105114de29b853d10c6156a2bcc1630af121e632482f902c61d220f0c1e106ed2026259803d0fb91b7636e8809007a0c8a3d8c1a70f621f0c3c8474b8e96019a43ac0b10ec121ce0bf84a290a7214c438c1530ed521be19080ae90d313f42c5460b8b4608bc305855a90cf12c4244486589ee132242cc4b10b66093c26d84f70a5d215e01b80e090ab22ec07045a78a1e169c27e84b10b1a162c29788b1027a0b6410b87bf05c102f605e8139827204b417e428d858a0a32109c29d05820a2c0c785571106084c438485390720be416488ba908f0a742e048438f2200dc3e1483f8f860bfa16dc2cd05b520e617d830104a61f0a41ac2f104e21f02077c2f7051a03bc3e04819863215543db86990f151de631b865f1031085617d8215025a1de2419c24d0f75109e10a81ac85070a5c1414123884e048c224479f845a146201dc4b5071600ea36ac501059e164223ac4750f3d131623a84c4877f0efc36a416f82de1b52414c8a10da9208642a86d4819311d406446dd8dba1b523b9c7730da9080623a82008f231e4436a481391961b52407c8670da91bce23a86f2901322d436a46ff88ea1bfa3fec8af0da9194632886d48fbb22f436a47d9914a1b523abc7570da91f5643a86d48e3b1c7436a47b390b21b523a8c7510da906ae0d586d48e0b204c36a46fd8f661b520d2c1a50da9120e24186d48343068436a41a983521b52190c3210da913fe27f86d48903120436a45078a0e1b52281c5030da913de27b86d4834f069c36a460188ea1802258c4b10da912ce25986d4897311d425c44af895e1b520d7c475035d06c623a81b0891b123436a448989121b52243c4870da9122e24586d4890b121436a450988ea14222f9c4750df913f627e86d4864f11d4193450d88ea143225bc475096d0c9623a832487271c1436a435f86be0e4a0cec31d0be606723dec27d029d1e9e09d87608f430a742e082fb049a0b123cfc2250a191e7601e80b50f361c1c45d4403859a21920e8c2a50532074445d437785820a2a104c37508060f2c211840b08960ddc0a088510412146a069c8bb01a61c1a2f4c4090bd11e6e1f287bc8f2b0b0430e479385f61e341804743858a1d0a3c6c25305891c561538714898b0e2c03184b50a6613142de42db8b5e230a14dc29b05820b6a390c5610e410eb61d684a28bd30504224455786020bec16587c087f7067c2ab88ac877f12bc27b852e86cb15840e685e881ff0fec07f401f803e0d9418a40af815e0efa2e0c30105f2058c16242838ac20a0c3af80e501ce17023b0c01510e515462a586d082df062c0b788a486ab13640fb835508e50a3e2a886370d2e0a3a3aec561101d08762c6821d09910aee1c58532824f0aec14181270afd1cde13587b10f7d1966143821d03bd0eb632c821e85ab0f241cb87ed075a02a416a4727875e0eb40558496841315ec2c0820910851c8e0cf88288de3000c00d80c10bdd02fe09680be80f7059445d807a8dd3152c18c849f08f913ce2cb83d90f55017e02f84f28dbb069c451434386861d8419d45bd87161c22064c3c101920c92263c407098d11a609782e0807700ec19e417b82f616f20c9c2d704d505e60bc819308d11ade10f883905c9095e12b81cb0ebd1aae25383cf0ab51a5636a83210da119ee25a8532829f151c0a743bd89220ef20b5c025001100060b580008a770e5c29d45e787a2179a333c4951069130e26784c28cc70f1433346518966194229dc53b0cc509862aa82608b7314ec3ce454f8b2e16e214fc54f053d130e2b184c28ccf1544423465187ca1e821d3c555074d19262d7882085cb1554172462980761ba230bc5550f3517be0b188088b371104355428984360a222abc037037d0ef62ab846110ad0d4e05387b684e70e5c393862b063218dc3d38628843f0f1c39342018a6614d426d850c81db12d411e81c30346070205bc0b701da023a0e1c4b5047a21e4033414f8b36053c13a86c8829f09cc10f85750d4a09ec1a981a7029e070c367414f834e0ef40a783bd07ae069c10f86d1094e11fc34186850e1a1c9c04886490ac21b2c44e82010c2e15e601b80e2877b0ca40d3821f07c60c8c46588890dae0c2423f86830d0a1cb4324853d0ac211b436584d504de080435e80ad0196194400443b9845e20fa1a9c27b0d4a09cc10f83b90d9e0f9c01e8353016a03840b2873086a700f410f83e70daa11043688327079215e437e86d70ab613b42dc86830d0a158434b870d0d96160444e83bd0bde001c0028091014604041a943b98daa1a9419483d7093e0c942ad86830cce0ee43c486d0877318dc1dc4667893e0f5c2ad86830c6e1a9410f83e30da20ee618c87b7014e18a20e1c3e7096600f41dc826f038a02c411e86670eba142c2f780670692070c1c487d48ccf069c45246498d2e22cc2be46298cbe1e7c33d460b8f261a3a2f7c3e70c2e037407180b1115116e62ab87e90fb5167e206830d0745) (q (ReplayFast.packedGroup 6 0x5bc23580e110be02b405a87c100ce0c9c375800910f618a4011848f06760e241e9839e88d700f401b820f0dd50f2e1788351034622ec1e58469865603821e5c16f06520bc41a881a3075e22ec0cf80ad016203343e080670012071c00d86330a5212da1d7c8bb0af21dc406e4351906a06fc195c0370f861d12178c2f10b690bd637a86f70d121b7a178c2f10b6605bc19582f501a60bdc3e18037096e071a195c32b049e220a195c32b05e30934178874486571e7401e82f502de152406983c30b2a0ba417b887b037e0b3424781910ab61a0c32f832b06a2200a195c6f50fe21bda17ac16f07860bd41778781065600f41f3887b110606fc2478191073f15242ca82e90ab61a0c40183938cbe0d443f886f486a3108c14f86d686570bbc3c083e90b690b8e46083e7096d05be0d3880f02de210c0df416f908606ac0b1806100c61f742478177101e0e4c0d387910bae0ab4166832b030e05bc273850b069610fc4078393093a20241a882e30dad0d4645583510ade218a171c2e303aa0e7437786c70ab61954251439d8ab61a0c34b857d0a6e15844304351878622ac2da84588657069c2eb8791059a075413780ad055a06ac0b187dd091e203c1c9849d0012008400e81890c66038c1b683c305b2139c36b82e30ab61a0c34586970c4a145c0ea86d909aa15f42b086be85c7165c36c42d9834e1f6215ec5a10b321c02158c1bf01a200dc41f415582ca055403342ab83d20aaa147c8af08b2162c2c787bf05b20894234427982ca0e2422e425f8712117a12ec1a1114108ee22d8459070e0fb2104c3470702116c09e843e81ab0f9c3ef40a9873e02a41d740ab847622ea037c2770d6a02ac15886cd0b320f3405582ad05620adc06a827904ee153412e855b0d1a193c341863700de0824342870d057a1b2c211825f00e20e5c1d1832b0e4d097e451829d0796102435942098d521a9c35186ad053a0a3a037c0ab056216641e6854d04ba156c346864f057e0af406a827904120de4037868b0c4a146c2bb825f0d050a3e2d988b284bb02ac15882b704f209dc36584a104b901c6038844884c70974365420988461a0c31b868d0c9e1a5c10484970e4e0e743ac84eb10a219ac1a8844508160532104c4230d061a2c312868d0c9e1a5c104814d1099035613c827701560ac415b8423079a16642a684930ab61a0c36580d504bb1a9435a825d0d99035632f87f104c60a3a055c0ab04f209dc13a83cd0b321a9435a86cd01aa1a0c34b88870ece1b2c12ec8a30dad03562a6864c815716642a6825d0d9e02ac34186aa81570974367854d0b3209d413b82790d4a1ad43668397084618dc34b87ed110e02ac365829d11461b5c31680d505c6102403486af058a0f2e0ad80ee84bb16641e6827504ee09e435286b50d9a108c194803d096609742b0855f0aba1b2c45186d7079618dc34b87ed0cc616040538317063a139c2448607034a181445d84070b86036432580910e1a0d9a1e5c2770d6a15342cc83cd04ea09e435286cd04ba158436588a30dae1a0c3d5425d865215342cc83cd072e108c33e825f0d361a8431586830c7e156c3f6866304ba0c742f586070796100420384630c090f2e1cb846b074503561e68599095603541e5407180e21112460c5b702ce0bfa037c599084601ba431c5b50aae23040ab87c105f1144612785110b6e0be2288c5b7118112f61ed855a893b069c18244798a921274230817f09aa218c37240f5851a03d4033415d870e05741f3845e88ab00f4377420f8f861f2c44f41298b6e115202fc31908c20c2434186850d1a18dc32f872d0c2a0b943db861708f21e2c036832d0252083c25e851100bd23161cd870a80f71e6c05a807b0e61188626c84d11189171e1eb84a7061211b4416847310361504232800d012a0e8c2e38405081a18821d0c70d0e5a0e8c1d48399073602641d088c582fa1c2a413c70d0e5a209a05bc46d0132025440a409b815a026c15980b700cd230e04d80088223127c088428b858a0a2a218c15708621172282c251098911c610b850486bb11641ae845c8223107421785a507b60524088430b83060c2c23848c18f8605a42ab40e781ce03a43854709839a1c7a122c2450e11115e10181fd00ea1cfa1f0c3e108ad08e611c85308e87055c0b480668af71fa42bd41dd853a208c20d81dd0e8522f61c6845c88ab0e3422a883e914b12d4452487580c221d245bc0b502ce038401c87c30f0122262db816902ae222245ac38108bd214e42988389167093c17c48b182ae019a457c4590102115a40bc42f102d229e2d187da914b0e1c29a488980ce1dac27f853290df0f9c0b3845e85ab156416a42738aaa09ca393c5590e4d049e2b08126906712d4444475d87ca21ba390c16310651b562a9875c8da7154c39044418b5e1b5203dc06300f50fa622083e887d711041f5441b8882106a1c8c44107210e562208394871f11041c74439888210e221ec4410879117622e86d288b7116c369445988b21b4a22bc4570da5117e22f86d282cb0594369416982d21b4a0aac1550da5055e0ab86d2885310a4369441188221b4a0b3c1670da50f8e1f186d287c30f8436943e787ce1b4a228c4510da5114e22986d288ab1154369438387061b4a1c6c38d0da50e261c486d2870f0e1c369443188621b4a219c4330da5) (ReplayFast.packedGroup 6 0xdc2aa83ab064e0ab42d2809d0d9e032406b868f0d0a1a34301870d0c9e0bac1d1844d06060db401d833d0dae123c28a40d78926061a064c6610cbe1c3434183a3114e0c0c01d86d6813b1554374849f0cbe1a0c0c3407f81860a540b786ca80f71b4403d83e500fe0c9444e409b8f7a1b6203fc09d0da2026c03f409d8da202d439c80090da202d4064809d00fd032636881a30bad01fe35786d100f60f9436781e5081205c436887bd016a0f040db86d90b1201fc0d3848c80ff1524088407b8da21e2406486d10bae069c09e80b50e6202040ac888f01ae06dc03f81e502e21ce419280090f9e15240fc807b091e161c2c485330be5032636885d7034e04f405a888f01ae06dc03f8021038e03240db813d00fe1b4444780d70042071c24785d7034e02d4398815903ca05c40fcc41d0a9216940c3868d0c9e0f4c38d86ae827b06dc36880b501c200f401b85d70346069c09e806683cb06dc36880b507c6175c0d181a7037a1cc403383cb027b04f419283ba837b00dc0b280e0836f1e0436841878b4a0f4c2ad417180521b320b7c741029e1b620b5c6af118e0aca04dc5d70346026a06ac3fb04a222b2069c45f082e1f9a066c03110ed00a619581b70bae0334069829f015a05c40148021001100a606981b702de03340bb80d5106600a206ac0d30af2038c0ad83af019a0a7c056817102d603540b78327036e09c43e081c5096e0cec1ca83470692002407e8189030e16ac1cf41878592142411381e5053a0a320b8c0d501a605bc19381b704e21f040e280cd000a05c40de84b5030e0ebc2bc82c91116089c2848349062a0e5419d4187836e09c43e081c5037a12d4066818701aa0f4c069829f015a029c247816f0a9205dc3e4861d05360ab416682b1057a1d9436c855b073a1a0c37a86370dc506f6066816f01a605dc014c6d100521b3a06ac0d3036e09c43e081c502de059c06a84b705b60d4446085b7023310fc1fb87c3071a117a06ac0cd01a6059c071829f015a1f242da816701c60bc42ab87c30232097a069c1b701a621ac06a40d381a606dc13887c1038a03340b78005030e06f441982db07d20b8c09485b70f861eec234871500b906f61e181b704e21f040e2848f02de152425b83e70c3a0ab416682c1057a156c341869705ea1b6434887670dc106ee1c684b681ab002406983c3036e05bc2a480cd02ee00840c486d1037a1af405380b101a21f0436781c5096a035436b85a10fb613540fc41b78376099c06681b7034622ec17b856905fd10e600e86328377068c45d80e104da06ec2ab82c1059a0ab41e1816f0db21b2c2b0854f087106ee13682ef034622ec3f981bd019a00840db81bb0e5510e62d986d6879f16d417f4271859609c21cec54909aa13b436183cd07390ac615e85490ca61cb434b868505620bd21cfc2cd0b1e0bfc21c816686a3059c46085b7117a1f0a158c3cd0ab50a7e3838854837b1c1c45d80d881a30c643db869905410336235839f01a206f407083c3056206440b7854906a2033414f879d0f021bb41568499079d0a7e1a8816f0a9211ac14f80d1073e06f407083c30562064437a849908a903361a8816f0a9211ac14f839f01a206f407083c30562064424f80cd0dea11563a683ce819b05bc1a8846b01a20e7c0de80d9012203841e182b1032203342ab83e30f020ab4153859906520c9424f854908fe0f3c341868508aa1aca1a8c3510db111ae1a886d902de0d4406680d10aae0e7c0de80e101b2093c44182ff038e123c37f8325055a02441e184890b3211ac1f4855b054e1a0c34284550d6112261a880cd01a2155c158819f073e06f407080d9049e0bfc3e183e30252231c3dd801b095511ae37f832501220f0c2cc885b07d1115634b870d081216e41d2429f88aa03441cf829f079611ac24486ec895711a4152805c88d711ac06882b1073e06f406c819f034602744614489856206440b780d1073e06f406c8091074d11ae0de80cd01a2155c1a8839f01b2038414f826d05da1f0c1d581290f76006c3f9805d08d30da4104428384ae0a0a22ac0d1073e0a7c1e581bd019a155c0b7826d05da071c28784b6879f13b42cb854f0ab614f438b41bd856203440668037037a20fa1e5c03d07ce038214fc16f073e0334068855706a20a7c1e5803d01c20f0c1e782ff049e1b5a1e7c555055a1f0c16082ed098a0fbc38082bd0dc2123c2ad87e90d210f2e1d5839f01a20f2c3e1803707d203821e5c26d073f0ac40d180cd073d0ac606680d10aae0ac43e082ed04e10e7e05882670efa019a14fc351019a05bc1cf82b103220f3414f439f819a03442ab824d05da1d1214fc4990a1e0af42aa855b0d061b64211829e81a302ac06842f185e20bfa1a8c0cd115a0b343be42f190be1f02066c2f106a2068c45d839f079603342d586f6873f02d442b820e819b0f2c1e780cd0b561bba066c2f106a2068c1d788bb07960f3c22a80cd01621f040e3848f00ce02b40b7819f0322220c1d583270012008c19d83c9073e0e2222ac73d08aa03821e7c16f05e20d440d188bb032216541e780a708d10f3e1e78319093e15243bc88d287970bc41a881a3075e11ac06680b10f82071c247816f0796029c2a485950792156c34186370dc616d2235c2f106a2068c45d846887970f2c178835103460ebc45d819f0322)))) (q (q (ReplayFast.packedGroup 6 0x8e435e4245848a1af20e8c1d10d790b660f4865883b3076435e40f381e61af20ebc1d70d790b5e3d286bc85ab190c35e42af8f321af2154c6750d790a6614c86bc854707a4395405180a21af20e9c1d30d7908de11b86bc80bb07a402e405380a61af212fc2a90d79090612086bc80b707a402d405783d2015a0efc1e903bd078e0f481e283ff07fc35e405580aa1af2123c4e50d79062e0f4818a83fb07f435e420384061af20c4c4e30d7904960c486bc8247091c35e410387c61162075c2a309bd02ae2f287f0810f02ac4234071837e070401e84b6801f0e64210855f0a8e1674157855b09e21a0c342868d0d2e0494386864f0246097c3fc820d00e211242e285e3001e040c04385bf103a03aa165c55d101908ce1ec86a48113038404480e2829b053425f42118b421e7a052c46109da154c341868b0cbe1a5c312884f09de084418d80a50c1a18242fc87ff0a2e14641bc823281df03bc18f42c7894e11fc184868507421cb40fc881a8583135433440ed8e3203b203ac29d00e90afe25084a30caa11fa15ec42908b102e621480b907fa11640ab80fa856b118415a40cb819601ea15ac78b046a194a159c411056310541a6420b8a3a082c28b42a580360ac4434849308c215242c782ad0b16139c3a482c704a6100c36586c905661b3c1eb8309113209dc35286b50c02058c43c80370a460a442b782a502221af420482b50c56194c0de86c50f160a8410a80950c410ad635e808504aa01a408084610bfa197c23d8191033206fc0bb84390cce017429f8399069e137414080e50e110ace2c7840310d21b2444c82770d4a1ad425a86008563163c35782b10037006c36642b18e92057c153864884eb152423b401b84fa1a9413a827b00361b22157c57b0ab50a7e21183970c75092612482a509c6115c17c429b870e21ba14ac74703610a4e23384c2850f129c367428384aa0adc3af425f8cda01c42ed425d8fe61af211ac555063218dc32f882b05c908c612486bc842f136c373421380c2054c3d341e1842e16320c7c7b503be086c24340fd88c20c24186853a81df18243ff40bf856a1b6203ac2130b6600a4160826b03220ad424e86ff0be61654431859b0ab61a0c03a83930db101d6160818f04d6068c10980ef0f2a227c3f2824d0cf20bdc07e81e100ea03e40c480be845f0df4274832e844f134426c8604842b129c185421188422102106c401074508061088544833708340cd41f989b2134425383090741079614b856109ba095c07341bd873210141d1410d86120f5c1d486350c62173c38782a10f16060c0be84d903de039c086401f83521c1400f41bb84621d8a0dbc8990d4904f603786c8814b13b418d860d0c1204f4052851900e60dcc2e482bf0a2504f626784d7040e210430d40ef827a0b0407741a5883e0b52055c0ab0f41064e0d287a8831b143c36084b50a5d061e2d6881682e313e426482870b1905be25384bd0bce1a120b5c8a90f3505262db82fb02920be20acc16707ce22dc17d8301059a0b2c3e1808304f2134c22f414f842a0be20a4c1570ed504f61bb873504360c1203dc1a7096601ea096c5b7114904462d784410e86116a076c1910fde069a06ac4b304b9034e210855f0df219b40388123029901261cb83c508461d42023c049008e034612a8282819f16cc10040cb8f860bbc28240bf8ace080a056c5b5013a22c417f409d82d20f3a020c26905fe02fc0b4812d0006001c0c681bf01da010204dc13307f901fe216845a80f70b2c3e187c10f5d013e215841108b500be41084fd095e007e191848c803701fc04d801f003600bc0de401b8136018400f823500fe059401b80c3029e1b6403d839707560f0c1f386cf0a9600bc06c809106661c3434286ab0b461b5c36e838d00360212017c03700c21c8c11a8165015a027400481a7005e013c0658084803f01fc04d8165006e018406a80c3029e1b6403d83970756034436b86dd047a0e34193855508c2021400f803b0d9e0f1c24a831901a6006c06c80a70762206431e84cb0c461e5a00dc07b0122033c00d83a70e7200240c8886a81a7059406940d18d7a01ec1d5807f0136034425084d507560f242d187ad0d0a1a2c396862508da0ee423084e705b10356061814f0db201fc2d440d1806e0c0c18486cf07ce0e241a140cb871206ea04ec0b1015a00dc0658723001101fe03f80ad0186053c04e811104ce035406888d082230274061807f00f60f142d2814f0db2152c05380ad0c3a002408886d70f5a1284341868b0c6e197c3128583083a164c27383b90d7a032c0c88881034d044604e8063018601fc03d83c5029e1b642a580b107561b741938493030e017c36780d7807600940e140d58d7a1b6403f807b078a16942a580b1014e0eac15682d70526035c36b87370dba1b3c24a805f0d55034604e8037018601fc03d83c5029e1b642a580a7016218743918193055a1af414980d70dae1cdc41480d50d9e05dc06840d78b4a152c1e287ad0942135411786830d16182c31b86250886160a04ec07f0162019c061814f11161b6203fc07f04d9026e456809a80ff0274137819f034601ec1d5807f0d5e0abc46380dd01b200f41f4407f820201fa04ec26f034e118404e40c981d2039438f409d84de067c04d87bf02d610240a481a7032201ec1e283970f7e) (q (ReplayFast.packedGroup 6 0x7c2d880a10022104404682490e8610a41fe86a511120c943b78017076502d641686ce8143004420885b1070e028421483e081430234352876f11320e1c04680110b62104400f82a9005e093c25a85110f62032c06780418346010203fc01f054e058403f408d803e059c03f801108220284046876b049e0bb421686b507fa09dc0998754811b00442d88411005e1b6400f809d0d96158404683e30da207541e181670696230415680b1016a14d4298845b09ce089423a841d0b0a0b9c24086a104de18fc3e640b5803e230401786d9002216c4208809d0d96158404683e30da20e5c14d86cf06460f0c1c6812900ce1b24112822104aa098424640b1885a1c42050c01f02ce15b403fc01f002210442d8857306021dac293807e813b044400f408d8b620044208801f02ce1164216876b0602007c14e85b10022104400f816705360af422c842d0ed6117c1c68067064600bc36c88c10592089411086cb0da21b3c364856107920e5c12a827704c2219c35a40738782225405d80fa80cb02341fe4063872e0c241eb84730cba196c2fb85cd0e52167c1d18099012a042c0fa804f8396073438540118022007a023c3d70e1a1cb40fc40438306188200fc02f0db21ef4366401582aa0f8c45c4011802a07c40084015802a2164373801510b2093c008848f0b6214d41c0834c802b124c008c04f0976136c08d86af025a0a4414e889b00221a9400a880b0b6203241ec824f005e1b642a386cb0d9e025c2b0810d07fe226413986d1041e0e340b4809d0a62116c22f82ad09ce10741da858501da09ba00ac8590edd0046027812d005e16c40b3801110b2005400f838d00860f8c0d581350ade11641db80628087007c1c68015064621640d58134803f2164096889b0b62136c00a84f710ca0a743ba8531047e084c0ef83e3003e00ae36482770d6900562d880fe8023059c027811b025a226c14884db069200bc36c85b100860f8c0088387086211743b5853109f6019c32080db00b900463578325002a1b2406182e90d9e09dc25d850f04c6095415b830900ca194c32e865b0cae17f42fb8283008e02c4008818301a207941b8802a8023095415b8283008e02c4184856103ee004406881e500e600ae206835880230c2404c8011021a00ac20680a081630c242b081eb09b20794050809900560042032c30908c209542b083d70a8e0a8410a878b02fa07ac26c82830bfe18bc30f81bd1189005605a80af01ba00540514043809e057405880290d6a00bc36c85470da20f2436783190086029c0da87b68087013c26d85b10236057401480b1005e04640b380430ed612e41174043805201940308271035e001c00280430fc502c60148167023616c4017838707ce0b6c03280b104e2037400a876d035d057606186c9005e1b6426d85b100da0ba428786b504c61b44064856104aa0f241cb82610d9d04d626d886505121f52096c135025a16c43b781498d4a214c03641358d6a04b62d8824f10c606dc0b38300823716c420b82a71045044614e814881ff0e1c25787748193093c452407788c61344237404f809e0d3403b867e81430a0426e81c9019101de2d88415070200bc0b388b508b60f8c21f8209027609b4036c2770d91013e373802f0b620d341c086b5049e14d429884b108ea143411188c10d4a09ac44c402f805e01dc2158216805f046c03680ff02ce00bc2d8804f056216c403680a101fe044414d84330ed6019c298853509fa16243be84b881ff01b42d8867f023602843a18135022203fc219876b025a1ad209ac11b0b6201b40508743009e00bc158411b80da0e343a485b10b1e10cc3a540ff8222117c21783ec814308fc3f0406d8b6201b408d80ff082a0e0445a813502aa028207fc02f01fe0d3209ac50103c214c207fc06d0b6203fa08dc06d005e16c427082b3069a10ac14740ff88561044147406d805e01dc21586e700da0286352827d0d9901b603685a7048601b42d3827a80db01dc21786d10b6201dc21786f307ce030c20e83c30a1e1b3c35b831905ca18e40da872d00da003415040778b620a92017c5b109f2162c26d84f9099210cc2d884f909b60874298823d08e208e40c38077005e0a240d4888d03bd01de03b844f0b6213e426d821d0a6210cc238806700fa08f43b587770472061c19384b90676212c00281df111a04d203bc5b109f2136c10e8531086611c403380770ef608f43b582390eee061c41184c90b1a05c416c82e10556001c002801f01fe12e408d815d0141087621984db0b620e3410e806685df154c36441f983f2171a175c03701121332031c1670ec20384031807d015a0c0414e87d685c7090444d830085b7117c269845c857b104415e40f381e61aba11ac1610d5d05262db823502910ad625384bc81ab03543ae8008834b069438542958ac6186211bc89b04ba22ec164823705f1092622f845b08520fb211ac2c502d21e4a117c1290a6907160e2878d0b81084e0b3876b0a56084c22e411982ce21d43b588c102320d420e2c2fb10e21702036c495061211841e38319049208d415a83570c1e01b4117832c81af0a540e2403b80c216f401d80d706c50b4e1cd8095074903f618780fc84930e5c2308309046a0b4a075c0eb0d7907a612486bc819b033435e418f83d2063a020c1e90081079e0f386bc8473) (ReplayFast.packedGroup 6 0x16cc032848701ee0c0417c81e9025e08843e182c5035d03de00885b30ed619dc0a780bd84da00ca032c56b0092001c1908027002216cc27f84830a420c0417c88bb025e06a4032826f0092001c190809f80660042047c891006704f43684007809212bc24284ff000e22ec07b84e7004e0d1c2d98011038a0c0417d824f0a4a0ab400c83c303bd001e07b8049095e121427f848b004e16cc003824f006606e439d81c2806701242578027090a00cc28f848b01ee001c127833d06c600940e34033809212bc2458027090a03dc00381a1049e13fc2d98011041e15cc04f83f907ee00cc04783c100120fac01a81fb038d001e27f83470b6612bc00881ad000e001418a8139008215cc01f83f7067e0cf41f58525017a1d5a09cc5210a3e0c0435c833c81ef16cc4298813101503d6133814e80330ce400c83408067093c01d813900cd009e02484af0b6605cc013800300661dcc1a6837f09c222140208573041213fc1b0833d007e214c0d6848a806705cc02484af0b6600cc2418885069a136c04e8041077e03dc0c78230806705cc0138049095e1ecc1a685b300920dfc25784e10a5a14d411f8209008203d40f8803282e701242d984af042605cc3d9834d06fe138402082090a6a08c411f876b031605d40f182c50e9e0bea0b9c4af02e6120c04e88850699084e02484af090a012425787fd000a16cc00884e709ee13fc1a6837f09c201042b9820906c21f14245833d078605cc01f828b11760bec15681df83be07c62b086ca83bf0bbc2cc857d0d3a1a1c0f8855a8067139c0248011062e0c841094027809212bc004803303be1ecc013834c8427084c2cc83d3053e1b6c13b86ba804f01241bf84af0b66138410480110916009c109c5b310a6202a0efc4af0b66084c1c5837f069a13dc26d809d01ee14bc10d81df0461084e25780110b661dd41a684e10622082429a852d084e120c42983eb067100ce02485b3095e1c74190834d06fe1384188833d041200cc405414989b2102c02583070bb903e6127820c8103020418040498092004436785b307a203e42a38599050e156c0678685041e1c3439684cb1089033e3c38725056901260a486cf01f20a1c00883d107e216cc067820f09961ad42a38599061212c42ad86830d0a1a34386872d0c2a11cc40d846d001a14f42a080490746101c34088150c3617540498609063e0cba067c01107a216cc20485470b32156c34286b5049e05bc02381771136033c18041498d9e03e400884a9043a102410980970022151c2cc85b302de05fc44d8148843b00441e885b3003e083c15484cb0a8e16640bf86e506121cca109c01107a210242a385990ab61a143868782841f072c107421183d6179a107c01f0ae508360ad830081f31b3c2d98547002203e426d834909ee16640f5885902de05dc35a817f0552226c1188203020214c40288390841312c43bf41f9839606d42b941eb87fe10240e5857281f300441a686cf042e151c2cc834f03d6226c0e5840901f107ae1a780110b6615cc1ff8369036a05bc07c81770462080a0f4c4af0575079e2cc85470fee12a426a822d0572003c1f941e189ce10740c341d981e2076202ac055040507761cb84970761076e11e867a83ab043c0b241018202106a051c10101450176080805c80b3040402c40578202015a07dc10101f5027e080809e823b047435741cd84be1aba0a8c1510d5d014602886ae822b04543574117822e1aba029c0530d5d057e0af86ae82b7056c35741cb854e1aba02ac0550d5d06d620c86ae8227044c35740f181e21aba0d7c57505cd06a62ba843c830f162c36c41718b1e1b620b2c58d0db105862c886d882bb10cc36c41558a061b6209ac2d10db104ce16786d8825b0b7436c412985be1b6208fc4350db1046e21b86d88233141c36c4111859a1b62087c5010db1043627e86d8821716bc36c41038b561b6207fc297021903e61eb82c681ef0774008403b84a200ea02fc55500bd03b61a481e681d712b410840db80521bc203fc40900fd03462a4887e819f16cc0f440cb894a0b02064c399041902ee26783648173151c27940a98ab202a2058c3e7116d02b61f38278814309442de409d89b6219203cc07906bd023600886d6811310ac36c407f812e0514087406b80d6224a039c42f0db1018603482c501d61abc204840e801f1004007405b8b8a1c7c2df81cd04b21fd201cc3e70071011608f86ae807300e40b280e280830e2c45f402f80c20e2401c834101c2022419080c0804f1b240378694803f104c35740178852040a008c01700220234352801f0ede144444c40178142023400b83ed003e00bc2d88061071a05a416d4011802e004404686a5003e009c3e188988023023400f8011082216c43b582f3085a08ea013c017011a1a9400885b10822007c15480270e860114020876e808b02340db40278b620bfc00f4017811a1a9444c807f00220d1c208801f0552005c1c6805b08520ff40508313011a027c039829d01ee0ddc03a806703b6062c022802701f101ce00b801f00e6149c008841100fe16c409480b880e70234352876f0142023403f8011085210441fe85b1003e15cc14e8073064a005c1c6824f0dfa019c05880ac80e70f040398712802f005c05080110822023421483fd00fe1a943b784b1064a226404e8072802f))) (q (q (ReplayFast.packedGroup 6 0x1ad4127811105fe009c09880670926016c36780a10076085c08f83268097072c023c0bf036d010e081813303a901062a4849300ba006c00281030082143c26a85a1096e1b3c15a83db06ea1a0c34584790072197c31286b502ee147411481c1038e064401b8617007e017c3684041803601040d980648083006c02e80c305d2001403886cf0d6a098c01486c904aa0a5c1ed8549092611842048309008e012c33086110082136426880ff012a0264021870b009e0a840cb816d0cb901c636b810303960164429802a80bb017400280710b421ad41e9847880e3006c02e80658dae042c0158065021e027a032c111117601943238066802b0054368406b8222018e08181cb05f5017e36b801b08c205940b884e7023603443e0819100e1017600d8029000a017436b86c900b2040c04386cb04aa16842a4849109aa118420483d30fb600e434186850d0e05f40c1865f0e1a209c14980fd05a60c34125870a80bb001400d8059007a00a4230824f021612d4419805d110600cc06b8191027e054c0bb810f03b614bc0b0836d0996107424985490eca194c32d865f0c9e11f418b803d0546009419f83c30812111a02cc15b0206072c17d805904190176127810b096a00cc17f405b88c2225c18486350c62173c38782a108da07bc0f6807e80970e640de856508750106184840908c21e2c41b86530cba196c32b853f07320e6c2fe85f70b9a1e1c04c804b009e0a141408041020e0394100817d03e601ac02d404b80960dbc1ac404183ea041c142403181221024018846f00821c0c40a405788c212842d084d507be1f6c01c86830d0a05f432f870d0e5a11b407e83d4808304fc0a3810901b207dc0fa80a7040a077201cc4930a921e3a019c75b01ad003638683d3061203243968827080e0032018c121084a160a00cc30d104d005e1ba884d03c2145a00ac781017a04b40b54005803600640028015016a226200ac01b0032005444c8004802b1914013808f00ad001600d80190d4a19140b3800502020bfa002c01b00321a940b380290072072c322813502660bb4019801700e60f8c3e7801500820d74051834d000a00c40d881548067006c32280190022233401c82ed007e04d415686a50052201404381cb0d961b5c0b382e309aa030436886cf00be018c01980f7030e0e0c0aa834d07fa03ec332808b0bdd00ce26a86cf016e18e4014816705d60f0c3648255006e107422880a90fda021405380db0bde0174048834f00660eb43d185ff02fa060c231809a80c700a40b382eb08a6113c07b40398c8a02bc01f80f48033202c015801b02ce015c322802702ba027c10c806700fa020c00888cd083a022400c8081021a0a740e586cb11360a4435a86d7018e1b440bf839700720374367887300c61c3c202856501d20fd201cc0810da20f2400886d70aa21054227834d01c2039c053805f00721b3a089c11902c9043600d801901eb191407a81648033006400d41018f8205740b840f782d21c8422d80db06d2017207ac2fb05f2055c3b440e782aa059206ec38910dd02de1e38309072e1c34396821f037a167c05b40c1807a0f9c42483ca817b04a43f2405f87ae128418c805f0936156a006c309094e2114239846d1036003423285bb0bda061205ac1110f961d0a03dc2ad0d1201ea034c2e9055a1f0c034814d06b501561238054802f10440b38016816708c40eb81fd0406074c08a811702260144029806705fa1f4400440898112009a057c16910790166126803e803b07fc0fe801d00b102b62cc83cd0c25027e0888164813b0dbc0a4409b8e16039c2b284dc811f05743e0408180e605c2032c25302160bfa02bc1110c8a0bfa01cc39707ce00e4056845f012210741ff883b0fd901260c988ba808301cc0c3403f826a04cc0334031800600c40df802101c603641f180c08067195c31782870169009e0888170802716cc003810d02ca04d43b5813300ce07a408881870026047c19180330909004e2d98007021a059409a876b0266019c013834d000e16cc0868165026a1dac09980670026136c0408530806712c4015402789c20e142984013802612c400385b3021a059400cc1110055004e00385b3021a059409a8026800f16cc02484af000e0a7444d8013110a006401984af0e0a0d340c7809c806700441a6871d006500660098007009212bc2d98019004f1dac2b6852e8033009c00c80270cee004c02484af090a012419080bd0021004e01385b3002613fc024838b00ce14941bf84f7069a19dc01f813105fd00fe01384ff0092004c1c5806706fe13dc1a685b30cee14941fe812b05fd006609d809a8027001c2b684ff009212bc00885b300820824033801300ca006440581ab07ca00ca009c5b3009212bc003889b0396009c02082090a6a0bcc27f806700220194047801300ae20bc01f834107ca202a01fc335007e02bc05980a301b9004e188836b00260cf2047c033035621f43fe83eb0ea60022032c3210906023a013c049004e0044257800703960c8404f83e500ca1a9204fc7c70f8a0402032c76f00921ec444c4027800e012425785b30ae2010404f87b10356202a003c049000e0c8401384af002216cc03280410ae60fe414680f70ed600cc41c873101ea224207bc52f06020be427f812f0f8606ba032c56b0092001c1908027095e) (ReplayFast.packedGroup 6 0x1b4c15b854f09d610843528005002201bc00a866b001700142a3801107a61664250855b0d1a1854342800306120034077832c80131a94001806d0d6a09040ad86cb039a0b54162803700a202141b680050a8e00441e985990942156c3418697055a0b2c346864f00c21b2430a86850e5a1c3400484c70ff218142e8801506120cc43c2800b00590056002801100de151c1e985990942156c3de80a50d6a1b4400a86ce801301b40ad800500221b240378003039a143c0488009002e04740da801f069a0764365401781e21b2a004c15b0006073400886b50d961b4412082d500120b0c1628053024a18cc06688b900aa0cdc1c7400981e60022008c0030036004435288990ede226c4314011802206cc00d8003002e00aa008c01b0006004200bc1670b6a0972008c16700221ad2009c099102100462da82e2800f00143de86b50dae000c360800700221b3400285470b320ad4342870d0612129c1e980031136062415485b304220ffc0bb83a90d4a025c00f80b3002d00460018010800f000c36083d30dae004436680050b32151c001889b03120aa42d9800707fe118424986a50c9a1b3c341868d031a091432f864f09ce0db413a847b015a113418d813f0296050c30485570b8a066436440118d9a226c0c482a90b66228c076802705ae0b8c0b1873f0039000e00280030b2e151c00980110d6a05fc15f4011800a1ef400986cd002216d41948003000a165c28788cd0a8e13541eb847f06121a0c34288270d2e1c3439683ff10da171c2368091039608d429e8045023a01e422d841d026e15fc3e087d28023000c002850f119a0dd426a85970a8e0ad434586250a2e13ac06581bb0d1a1854342872d0e1a0f6c008800f00320c24422817d0306186c38583310ba6024c0164013800a1ef401186cd002609dc3648003045a05fc2da86cf000a165c28788cd0a8e135413f86a501620564368829103960a741e486cb0dca1a0c34786850d1617f434b85f70e5a189415c835504561fac065837b0a86189c09385ca80271ad400287bd0d9a1b3c01180030b2e143c466854709aa004c36480750052218c36586a50466072c05c80970d061a1434586370cbe1a5c386872d004a01ec2ef886d061a186c30485f100420f740d3831d0da20d4c1344021800600142cb84d500721a243f8817d0335004e00287bd0046096c0db825b0d6a1b342da86cf000600142cb850f119a151c01e83e702ce021c07086cb014e0adc00984b3002a00bc368872f072e0f24148855b00421a0a011c023000608b40bf80050b2e143c466854709aa0f4c00786e50d061a3c342868d0d161a5c2fb872d0032193c31281e70df6207c239834501d606ec065830f0bea13c442885d9039e17a402640238046006c00180050d6a1b2401480c50d490096001800508c602ea011c6cf000a006c3de800500de096c00185970a1e23342a383d30ab61ad436880a5036e005632883e501aa008c00a4013800a0adc00940218aa617ec2fe863704ca0a0c12b83b103920672009c0030922118412a80050ac2154c26a868901560ef434d869f032e17ac31180fc80230c24399847e8007023436b800500221ef436680130926000c3528233036e05143b7805b0026093c2d986cf096a00840bb81c107de071c0cf81a3006a21f40044021800a151c24985990ab61a3432786850e5a1a0c32f803900ee132c26c85350a5e0db4273803b0895000e00880050f7a1b3436b85b3000600ac429829d0d961ad40bf8013092611842cc854707a61b9401c86830d0a136426881790e1a1cb4002840910020604169870a8007030c00287bd0d9a1b5c00984610b3200442a381b30052098c3648297056e095403786d100061b3c15a86830d0a1a2c2fe86970e5a027414186d5042a13040f24003849e00a445180130b6612d401e883311060f9401982a301ae088c2f082f900060084012852f01f6037c19f82170ae20edc1fe40118dae00143de803f0d6a202c36685b30022004c2498461000a151c2cc83d30ab61a143968693099607ac0bf82a10d1a193c34186970cbe030c01880d30d92089c0378831032900fe00287bd0d9a1b5c2d981cb049e03e4352889905f20c040af87c28033101c26c80188077081c13a403182b6072c2d98838800b00c4002801b1136011a018c0050036040c11b802b02060b8c16b8163007d009e41282410419005e40381f90699005601e84b30082038a002c0270036001400b81b304fe00ac3528111095205fc0818013013e044c36b84e7117613542d080eb0ce219cc39686870a721ee425e83cd002a1b3a00bc6b50076009c00d80050026233400b81b702221e4200bc0130dae168426a81030052021c1e986c9100a1b2c2ad82550d061a3c342868d0d1617f42fb864f0c4a00c40dd8375002e145c105814109ce17240b281870cde0ab420e84f5088a158c08284dc80630f4c08180870d9600a440286c900261b5c2d084d50d9e00f4396870d0c6e0a5c12a840905a6209c181830f061a1944368839706ce0a54018817d034900ee00d803b04fe010c352403b839600ec35a404380b2056c035802a808321743e080488077040c01d824d0f8200fc0a8806280770be4180815f007d009e020867f00360104002804b0d4a009c02b86d6804f006c020800500961a9444c80430206)) (q (ReplayFast.packedGroup 3 0x2400080290d69002635280050f7a1b3400080090006074436580050a8e00441e985990942156c34186970fee0ae434280130d1a193c204840f0e1a0b4c396800f0bb605ec3fd40018d4a00143de86cd00da001400886c900de005400883d3000a151c2cc84a10ab61a1438680090812003c16986830cbe000c1ba80cf001605bc04c846109da00040684009800a1ef436686a5000a151c00883d30b3212842ad86830d2e000c004815b05321b2c3fb82b9104a1a34327865f001e01a417b8123055e09c40c887f10355002600287bd0d9a01b400280110d92151c1e985990942156c34186970012158415c87f70daa) (ReplayFast.packedGroup 1 0x1b002200040038003000a1b5c44d85b310a619fa002c011000201b4003400180020014062801080031a9400287bd0d9a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271731 : (runProg 6 (evenMask 217) (s2271731,get4 s2271731 0) p2271731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u60 := (R (R (R Z4031 u26 26) u90 90) u124 124)
  have good : Claims4 f s2271731 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1127,(R u42 Z2330 42),Z3613⟩,⟨(R u71 Z369 71),Z1469,Z2627,Z3854⟩,⟨Z652,(R Z1658 u92 92),Z2841,Z4164⟩,⟨(R u50 Z880 50),Z2051,Z3235,(R u50 Z880 50)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1172 71),Z2385,Z3670⟩,⟨(R (R Z490 u90 90) u106 106),(R u126 Z1536 126),(R u60 (R u50 Z2658 50) 60),Z3885⟩,⟨(R u7 Z710 7),Z1799,Z2889,(R u7 Z710 7)⟩,⟨Z947,(R u42 Z2126 42),(R u60 Z3281 60),Z947⟩⟩,⟨⟨(R Z189 u67 67),Z1219,Z2435,Z3733⟩,⟨(R Z545 u67 67),Z1580,(R u37 Z2716 37),Z4002⟩,⟨Z762,Z1869,(R u57 Z2926 57),Z762⟩,⟨(R Z1018 u92 92),(R (R Z2222 u105 105) u123 123),Z3322,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u28 Z1349 28),(R u57 (R u50 Z2490 50) 57),Z3786⟩,⟨(R Z597 u92 92),Z1600,(R u126 Z2793 126),Z4061⟩,⟨Z800,(R u101 Z1936 101),(R u57 Z3118 57),Z800⟩,⟨(R Z1072 u69 69),Z2254,Z3390,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1137 7),(R u42 Z2342 42),Z3645⟩,⟨(R u65 Z415 65),(R Z1494 u89 89),(R Z2643 u113 113),Z3861⟩,⟨Z663,(R u50 (R u42 Z1726 42) 50),(R Z2853 u103 103),Z663⟩,⟨Z902,Z2055,Z3257,Z902⟩⟩,⟨⟨Z141,Z1182,Z2409,Z3696⟩,⟨Z509,(R u126 Z1546 126),(R u60 (R u50 Z2662 50) 60),Z3945⟩,⟨(R u7 Z723 7),Z1818,Z2902,(R u7 Z723 7)⟩,⟨Z958,(R (R u42 Z2143 42) u58 58),(R u126 Z3293 126),Z958⟩⟩,⟨⟨Z264,Z1223,Z2458,Z3758⟩,⟨(R u28 Z560 28),Z1584,(R (R Z2748 u113 113) u125 125),(R (R Z4017 u26 26) u90 90)⟩,⟨Z774,(R u101 Z1892 101),(R u60 (R u57 Z3001 57) 60),Z774⟩,⟨Z1025,(R u60 (R u42 Z2226 42) 60),Z3328,Z1025⟩⟩,⟨⟨Z334,(R (R Z1388 u89 89) u92 92),(R u57 Z2503 57),Z3805⟩,⟨Z609,Z1606,Z2807,Z4078⟩,⟨Z804,(R u101 Z1940 101),(R u126 (R u122 Z3197 122) 126),Z804⟩,⟨Z1076,(R (R Z2270 u106 106) u124 124),Z3477,Z1076⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1149 7),(R u126 Z2358 126),Z3653⟩,⟨Z440,Z1500,(R u50 Z2648 50),Z3866⟩,⟨Z685,Z1751,Z2862,Z685⟩,⟨Z917,(R Z2059 u103 103),(R Z3262 u123 123),Z917⟩⟩,⟨⟨Z181,Z1198,Z2415,Z3712⟩,⟨Z525,Z1560,Z2680,Z3968⟩,⟨(R u71 Z740 71),Z1844,Z2909,(R u71 Z740 71)⟩,⟨(R Z969 u67 67),Z2194,(R u126 Z3304 126),(R Z969 u67 67)⟩⟩,⟨⟨Z287,Z1227,Z2466,Z3763⟩,⟨Z577,Z1589,(R u50 Z2760 50),(R (R Z4026 u26 26) u90 90)⟩,⟨Z787,(R u37 Z1907 37),(R u57 Z3011 57),Z787⟩,⟨Z1051,(R u42 Z2234 42),Z3352,Z1051⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1392 u92 92) u123 123),(R (R u50 Z2565 50) u58 58),Z3827⟩,⟨Z631,Z1641,Z2815,Z4140⟩,⟨(R u65 Z843 65),Z2024,(R u126 Z3204 126),(R u65 Z843 65)⟩,⟨Z1099,Z2276,Z3501,Z1099⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1165 71),(R u126 Z2375 126),Z3663⟩,⟨(R u42 Z458 42),Z1528,(R u60 Z2652 60),Z3881⟩,⟨Z697,Z1773,Z2881,Z697⟩,⟨Z935,(R u57 (R u42 Z2070 42) 57),(R u60 Z3270 60),Z935⟩⟩,⟨⟨Z185,Z1212,(R Z2430 u103 103),Z3718⟩,⟨Z535,Z1568,(R (R Z2697 u114 114) u124 124),Z3984⟩,⟨(R u71 Z748 71),Z1865,(R u57 Z2920 57),(R u71 Z748 71)⟩,⟨Z999,(R (R Z2217 u105 105) u123 123),(R Z3315 u124 124),Z999⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1254 57),Z2484,Z3780⟩,⟨(R Z593 u92 92),Z1594,(R u50 Z2772 50),(R (R Z4033 u26 26) u90 90)⟩,⟨Z795,Z1931,(R u57 Z3015 57),Z795⟩,⟨Z1058,(R u60 (R u42 Z2239 42) 60),Z3382,Z1058⟩⟩,⟨⟨(R u71 Z364 71),(R u60 (R u28 Z1404 28) 60),Z2615,Z3833⟩,⟨Z644,(R Z1654 u92 92),Z2834,Z4149⟩,⟨Z865,Z2031,Z3231,Z865⟩,⟨Z1121,(R u101 Z2311 101),Z3551,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1128,Z2333,Z3619⟩,⟨(R u71 Z370 71),Z1470,Z2639,Z3858⟩,⟨Z653,Z1712,Z2843,Z653⟩,⟨(R u50 Z883 50),Z2052,Z3236,(R u50 Z883 50)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1174 71),Z2388,Z3674⟩,⟨(R (R Z491 u90 90) u106 106),Z1540,(R u50 Z2659 50),Z3940⟩,⟨(R u7 Z713 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2891,(R u7 Z713 7)⟩,⟨Z948,(R (R u42 Z2138 42) u58 58),(R u60 Z3282 60),Z948⟩⟩,⟨⟨(R Z190 u67 67),Z1220,Z2444,Z3738⟩,⟨Z546,Z1581,Z2722,Z4009⟩,⟨Z765,Z1870,(R u57 Z2927 57),Z765⟩,⟨(R Z1020 u92 92),Z2223,Z3324,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1358,(R u57 (R u50 Z2493 50) 57),Z3787⟩,⟨(R Z598 u92 92),Z1603,(R u126 Z2794 126),Z4071⟩,⟨Z801,(R u101 Z1937 101),(R u57 Z3123 57),Z801⟩,⟨(R Z1073 u69 69),Z2256,Z3443,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2344,Z3649⟩,⟨(R u65 Z418 65),(R (R Z1495 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3862⟩,⟨Z670,(R u50 Z1728 50),(R Z2856 u103 103),Z670⟩,⟨(R (R Z912 u90 90) u114 114),Z2056,(R (R Z3258 u123 123) u125 125),(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z154,Z1194,Z2411,Z3707⟩,⟨Z512,(R Z1547 u90 90),(R u60 Z2664 60),Z3953⟩,⟨(R u71 Z733 71),Z1819,Z2904,(R u71 Z733 71)⟩,⟨Z961,Z2170,(R u126 Z3294 126),Z961⟩⟩,⟨⟨Z267,Z1224,Z2460,Z3759⟩,⟨(R u28 Z563 28),Z1585,Z2753,(R (R Z4018 u26 26) u90 90)⟩,⟨Z776,(R u101 Z1901 101),(R u60 (R u57 Z3002 57) 60),Z776⟩,⟨Z1028,Z2228,Z3336,Z1028⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2544 50),Z3806⟩,⟨(R Z620 u5 5),Z1630,Z2808,Z4106⟩,⟨(R u1 Z814 1),Z1957,(R u126 (R u122 Z3201 122) 126),(R u1 Z814 1)⟩,⟨Z1083,(R (R Z2272 u106 106) u124 124),Z3486,Z1083⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1158 71),(R u126 Z2365 126),Z3656⟩,⟨(R u42 Z444 42),Z1502,(R u60 (R u50 Z2649 50) 60),Z3868⟩,⟨Z687,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2867,Z687⟩,⟨Z921,(R Z2060 u103 103),(R (R Z3263 u123 123) u125 125),Z921⟩⟩,⟨⟨Z182,Z1203,Z2418,Z3713⟩,⟨Z526,Z1562,Z2683,Z3976⟩,⟨(R u71 Z742 71),Z1852,Z2910,(R u71 Z742 71)⟩,⟨Z970,Z2195,(R u126 Z3305 126),Z970⟩⟩,⟨⟨Z290,Z1228,Z2472,Z3775⟩,⟨Z579,Z1590,(R u50 Z2765 50),(R (R Z4027 u26 26) u90 90)⟩,⟨Z790,(R u37 Z1910 37),(R u57 Z3012 57),Z790⟩,⟨Z1053,(R u60 (R u42 Z2235 42) 60),Z3353,Z1053⟩⟩,⟨⟨(R u7 Z344 7),(R u28 Z1399 28),(R (R u50 Z2567 50) u58 58),Z3828⟩,⟨Z635,Z1646,(R Z2830 u39 39),Z4142⟩,⟨(R u65 Z849 65),Z2025,(R u126 (R Z3208 u125 125) 126),(R u65 Z849 65)⟩,⟨Z1100,(R u37 Z2278 37),Z3505,Z1100⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1167 71),(R Z2377 u106 106),Z3665⟩,⟨Z467,Z1529,Z2653,Z3882⟩,⟨Z700,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2884,Z700⟩,⟨(R Z938 u3 3),(R u57 (R u42 Z2074 42) 57),(R u60 Z3271 60),(R Z938 u3 3)⟩⟩,⟨⟨Z186,Z1213,(R Z2432 u103 103),Z3719⟩,⟨Z538,Z1569,Z2700,Z3991⟩,⟨(R u71 Z749 71),Z1866,(R u57 Z2921 57),(R u71 Z749 71)⟩,⟨Z1000,(R Z2218 u105 105),Z3318,Z1000⟩⟩,⟨⟨(R Z297 u69 69),Z1341,Z2485,Z3782⟩,⟨Z594,Z1595,(R u126 Z2781 126),Z4042⟩,⟨Z796,(R u101 Z1932 101),(R u60 (R Z3073 u58 58) 60),Z796⟩,⟨Z1060,(R u60 Z2240 60),Z3384,Z1060⟩⟩,⟨⟨(R u71 Z365 71),(R u60 (R u28 Z1412 28) 60),Z2616,Z3835⟩,⟨(R Z646 u69 69),(R Z1655 u92 92),Z2836,Z4152⟩,⟨(R u50 Z868 50),(R Z2033 u39 39),Z3232,(R u50 Z868 50)⟩,⟨Z1123,(R u101 Z2317 101),Z3572,Z1123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1132 7),(R u42 Z2336 42),Z3620⟩,⟨Z386,Z1472,(R (R Z2641 u113 113) u123 123),Z3859⟩,⟨Z656,(R u42 Z1723 42),Z2847,Z656⟩,⟨(R Z885 u26 26),Z2053,Z3237,(R Z885 u26 26)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1175 71),Z2389,Z3675⟩,⟨(R (R Z492 u90 90) u106 106),(R u126 Z1541 126),(R u50 Z2660 50),(R (R Z3942 u26 26) u90 90)⟩,⟨(R u7 Z714 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2895,(R u7 Z714 7)⟩,⟨Z950,(R (R u42 Z2140 42) u58 58),(R u60 Z3283 60),Z950⟩⟩,⟨⟨(R Z192 u67 67),Z1221,Z2456,Z3746⟩,⟨(R u28 Z552 28),Z1582,(R u101 Z2729 101),Z4013⟩,⟨Z771,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u57 Z2929 57) u58 58),Z771⟩,⟨(R Z1021 u92 92),(R u42 Z2224 42),Z3325,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1367,(R u57 (R u50 Z2497 50) 57),Z3789⟩,⟨Z602,Z1604,(R u126 Z2799 126),Z4072⟩,⟨Z802,(R u101 Z1938 101),(R u57 Z3124 57),Z802⟩,⟨(R Z1074 u69 69),Z2258,Z3458,(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1146 7),(R u42 Z2347 42),Z3651⟩,⟨(R u65 Z424 65),(R (R Z1496 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3863⟩,⟨Z677,(R u50 (R u42 Z1729 42) 50),(R Z2858 u103 103),Z677⟩,⟨(R (R Z915 u90 90) u114 114),Z2057,(R (R Z3259 u123 123) u125 125),(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R Z162 u3 3),Z1195,Z2412,Z3708⟩,⟨Z522,Z1553,(R u60 Z2665 60),Z3956⟩,⟨(R u71 Z736 71),Z1839,Z2906,(R u71 Z736 71)⟩,⟨(R Z964 u67 67),Z2191,Z3298,(R Z964 u67 67)⟩⟩,⟨⟨(R Z269 u5 5),Z1225,Z2461,Z3760⟩,⟨Z574,Z1586,(R u50 Z2754 50),(R (R Z4019 u26 26) u90 90)⟩,⟨Z779,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 (R u57 Z3003 57) 60),Z779⟩,⟨Z1032,(R u60 Z2229 60),Z3337,Z1032⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R u50 Z2562 50) u58 58),Z3824⟩,⟨Z626,Z1634,Z2811,Z4110⟩,⟨Z833,Z2011,(R u126 (R u122 Z3202 122) 126),Z833⟩,⟨Z1094,(R (R Z2273 u106 106) u124 124),Z3488,Z1094⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1161 71),(R u126 Z2369 126),Z3658⟩,⟨(R u42 Z447 42),Z1503,(R u50 Z2650 50),Z3875⟩,⟨Z693,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2869,Z693⟩,⟨Z926,(R Z2061 u103 103),Z3264,Z926⟩⟩,⟨⟨Z183,Z1209,Z2420,Z3715⟩,⟨Z529,Z1563,Z2692,(R (R Z3981 u26 26) u90 90)⟩,⟨(R u71 Z745 71),Z1859,Z2911,(R u71 Z745 71)⟩,⟨Z973,Z2203,(R u126 Z3306 126),Z973⟩⟩,⟨⟨Z293,(R u57 Z1248 57),Z2479,Z3776⟩,⟨Z581,Z1591,(R u50 Z2766 50),(R (R Z4029 u26 26) u90 90)⟩,⟨Z791,(R u37 Z1912 37),(R u57 Z3013 57),Z791⟩,⟨Z1054,(R u42 Z2236 42),Z3359,Z1054⟩⟩,⟨⟨(R u71 Z362 71),(R u60 (R u28 Z1401 28) 60),Z2594,Z3829⟩,⟨Z637,Z1647,(R Z2832 u39 39),Z4143⟩,⟨(R (R Z859 u89 89) u113 113),Z2028,Z3211,(R (R Z859 u89 89) u113 113)⟩,⟨Z1101,Z2299,Z3524,Z1101⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1169 71),Z2382,Z3666⟩,⟨Z477,(R u126 Z1530 126),Z2654,Z3883⟩,⟨Z701,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2885,Z701⟩,⟨(R Z940 u3 3),(R u57 Z2076 57),Z3272,(R Z940 u3 3)⟩⟩,⟨⟨Z187,Z1215,(R Z2433 u103 103),Z3721⟩,⟨(R Z540 u67 67),Z1571,(R u37 Z2703 37),(R (R Z3999 u26 26) u90 90)⟩,⟨(R u71 Z751 71),Z1867,(R u57 Z2923 57),(R u71 Z751 71)⟩,⟨Z1002,(R (R Z2219 u105 105) u123 123),Z3319,Z1002⟩⟩,⟨⟨(R Z298 u69 69),(R u28 Z1344 28),Z2486,Z3783⟩,⟨(R Z595 u92 92),Z1597,Z2783,Z4053⟩,⟨Z797,(R u101 Z1933 101),(R u57 Z3116 57),Z797⟩,⟨Z1064,Z2241,Z3385,Z1064⟩⟩,⟨⟨(R u71 Z366 71),(R u60 (R u28 Z1413 28) 60),Z2618,Z3837⟩,⟨(R Z647 u69 69),Z1656,Z2837,Z4158⟩,⟨(R u50 Z871 50),(R Z2035 u39 39),Z3233,(R u50 Z871 50)⟩,⟨Z1124,(R (R Z2325 u105 105) u125 125),Z3589,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1135 7),(R u42 Z2340 42),Z3644⟩,⟨(R u1 Z392 1),Z1475,(R (R Z2642 u113 113) u123 123),Z3860⟩,⟨Z657,(R u50 Z1724 50),Z2850,Z657⟩,⟨Z891,Z2054,Z3247,Z891⟩⟩,⟨⟨Z87,Z1177,Z2392,Z3689⟩,⟨Z493,(R u126 Z1542 126),(R u60 (R u50 Z2661 50) 60),Z3944⟩,⟨(R u7 Z720 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2901,(R u7 Z720 7)⟩,⟨Z952,(R (R u42 Z2141 42) u58 58),(R u126 Z3292 126),Z952⟩⟩,⟨⟨Z261,Z1222,Z2457,Z3756⟩,⟨(R u28 Z558 28),Z1583,(R u101 Z2742 101),Z4016⟩,⟨Z773,(R u101 Z1891 101),(R u60 (R u57 Z3000 57) 60),Z773⟩,⟨(R Z1022 u92 92),(R u42 Z2225 42),Z3327,(R Z1022 u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1384,(R u57 Z2499 57),Z3791⟩,⟨Z605,Z1605,Z2806,Z4075⟩,⟨Z803,(R u101 Z1939 101),(R u126 (R u122 Z3195 122) 126),Z803⟩,⟨(R Z1075 u69 69),Z2267,Z3469,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1148 7),(R Z2353 u62 62),Z3652⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1498 u89 89) u125 125),Z2647,Z3864⟩,⟨Z678,(R u50 (R u42 Z1732 42) 50),Z2859,Z678⟩,⟨(R (R Z916 u90 90) u114 114),(R Z2058 u103 103),(R (R Z3260 u123 123) u125 125),(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z179,Z1197,Z2414,Z3710⟩,⟨Z523,Z1557,Z2679,(R (R Z3962 u26 26) u90 90)⟩,⟨(R u71 Z739 71),Z1842,Z2907,(R u71 Z739 71)⟩,⟨(R Z966 u67 67),Z2193,Z3299,(R Z966 u67 67)⟩⟩,⟨⟨Z285,Z1226,Z2462,Z3762⟩,⟨Z576,Z1588,Z2757,(R (R Z4022 u26 26) u90 90)⟩,⟨Z785,Z1905,(R u57 Z3010 57),Z785⟩,⟨(R Z1049 u5 5),(R u60 Z2231 60),Z3339,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R u50 Z2563 50) u58 58),Z3825⟩,⟨Z628,Z1636,Z2813,Z4113⟩,⟨(R u65 Z840 65),Z2022,(R u126 (R u122 Z3203 122) 126),(R u65 Z840 65)⟩,⟨Z1095,(R (R Z2275 u106 106) u124 124),Z3495,Z1095⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1163 71),(R u126 Z2371 126),Z3661⟩,⟨(R u42 Z453 42),Z1508,(R u50 Z2651 50),Z3880⟩,⟨Z696,Z1765,Z2880,Z696⟩,⟨Z932,(R u57 (R u42 Z2067 42) 57),(R u60 Z3269 60),Z932⟩⟩,⟨⟨Z184,Z1210,Z2427,Z3716⟩,⟨Z531,Z1566,(R (R Z2694 u114 114) u124 124),Z3982⟩,⟨(R u71 Z746 71),Z1861,(R u57 Z2919 57),(R u71 Z746 71)⟩,⟨Z997,Z2214,Z3310,Z997⟩⟩,⟨⟨(R Z294 u69 69),(R u57 Z1253 57),Z2482,Z3778⟩,⟨Z583,Z1592,Z2769,(R (R Z4030 u26 26) u90 90)⟩,⟨Z794,(R u37 Z1913 37),(R u57 Z3014 57),Z794⟩,⟨Z1056,(R u60 (R u42 Z2237 42) 60),Z3372,Z1056⟩⟩,⟨⟨(R u71 Z363 71),(R u60 (R u28 Z1403 28) 60),Z2600,Z3830⟩,⟨Z641,(R Z1653 u92 92),Z2833,Z4146⟩,⟨Z864,Z2029,Z3226,Z864⟩,⟨Z1102,(R u101 Z2304 101),Z3534,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1171 71),Z2383,Z3668⟩,⟨(R (R Z489 u90 90) u106 106),Z1534,(R u60 Z2655 60),Z3884⟩,⟨Z704,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2888,Z704⟩,⟨Z945,(R u57 Z2080 57),Z3274,Z945⟩⟩,⟨⟨(R Z188 u67 67),Z1217,(R Z2434 u103 103),Z3722⟩,⟨(R Z541 u67 67),Z1572,(R u37 Z2712 37),Z4001⟩,⟨Z758,Z1868,(R u57 Z2924 57),Z758⟩,⟨(R Z1017 u92 92),(R (R Z2220 u105 105) u123 123),Z3321,(R Z1017 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u28 Z1347 28),Z2487,Z3784⟩,⟨(R Z596 u92 92),Z1598,(R u126 Z2788 126),Z4057⟩,⟨Z798,(R u101 Z1935 101),(R u57 Z3117 57),Z798⟩,⟨(R Z1070 u69 69),(R u60 Z2242 60),Z3388,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),(R u60 (R u28 Z1414 28) 60),Z2619,Z3840⟩,⟨(R Z651 u69 69),(R Z1657 u92 92),Z2839,Z4161⟩,⟨(R u50 Z877 50),Z2049,Z3234,(R u50 Z877 50)⟩,⟨Z1126,Z2329,Z3593,Z1126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2271731 ok2271731)
