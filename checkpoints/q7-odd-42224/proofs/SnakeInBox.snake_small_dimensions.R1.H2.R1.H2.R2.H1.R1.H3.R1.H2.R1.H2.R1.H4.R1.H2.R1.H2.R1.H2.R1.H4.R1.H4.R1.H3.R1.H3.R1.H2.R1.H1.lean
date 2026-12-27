import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2470868 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3825655833) (lf 62129856913489) (lf 141839281831940)) (node (lf 10537312389) (lf 1646789) (lf 141304358904001) (lf 10537312389)) (node (lf 35736342732825) (lf 118761350267028) (lf 3490145) (lf 35736342732825)) (node (lf 8560118009301034107016) (lf 8302034753247350751392) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 9740205143287027277828) (lf 12953559227) (lf 2056403) (lf 9740205143287027277828)) (node (lf 1253401) (lf 48933703852041) (lf 3162383) (lf 1253401)) (node (lf 123708011454617) (lf 53332287348761) (lf 3449251) (lf 123708011454617)) (node (lf 7449485359) (lf 1612349146718330950) (lf 7449485359) (lf 7449485359))) (node (node (lf 918820095555379332) (lf 69823216672799) (lf 2056411) (lf 918820095555379332)) (node (lf 7969822190145161560200) (lf 15705260236) (lf 3359031) (lf 7969822190145161560200)) (node (lf 1351813) (lf 14967087323) (lf 1277980) (lf 1351813)) (node (lf 11879702697) (lf 57731273269289) (lf 11879702697) (lf 11879702697))) (node (node (lf 11879587985) (lf 96718788228421268288176160) (lf 9445881521099197104318) (lf 11879587985)) (node (lf 2080595991) (lf 132506252353741) (lf 3424585) (lf 2080595991)) (node (lf 57727112241189) (lf 1826911) (lf 105565330604086) (lf 57727112241189)) (node (lf 1396149973103861798) (lf 1126030764498763946) (lf 1396149973103861798) (lf 1396149973103861798)))) (node (node (node (lf 2483101701) (lf 3825541145) (lf 111225898279995991999184944) (lf 2483101701)) (node (lf 47832446984211) (lf 1613957) (lf 1157564758318907584) (lf 47832446984211)) (node (lf 53330676293661) (lf 1540282755513507910) (lf 3457383) (lf 53330676293661)) (node (lf 12550758563) (lf 1859747) (lf 12550758563) (lf 12550758563))) (node (node (lf 110512261111941) (lf 12953559197) (lf 1728691) (lf 110512261111941)) (node (lf 101715094462613) (lf 99135754527527676485861384) (lf 3326223) (lf 101715094462613)) (node (lf 11476967587) (lf 6510288969) (lf 3187075) (lf 11476967587)) (node (lf 11745452199) (lf 9076870068535266394310) (lf 11745452199) (lf 11745452199))) (node (node (lf 1433759) (lf 106115691372703) (lf 17248788669) (lf 1433759)) (node (lf 50031738724379) (lf 14832771277) (lf 3522871) (lf 50031738724379)) (node (lf 56628003282983) (lf 1810525) (lf 1376296) (lf 56628003282983)) (node (lf 11879653521) (lf 7047028777) (lf 11879653521) (lf 11879653521))) (node (node (lf 1204243) (lf 141300197744829) (lf 8658083953) (lf 1204243)) (node (lf 12819112095) (lf 1761491) (lf 3178833) (lf 12819112095)) (node (lf 89464347826474012186542088) (lf 53332690001951) (lf 117660629778496) (lf 89464347826474012186542088)) (node (lf 100617327796375) (lf 62129856929895) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 10000375941) (lf 106115288604825) (lf 1085498367650955440) (lf 10000375941)) (node (lf 100615582834835) (lf 179227241021511) (lf 3449251) (lf 100615582834835)) (node (lf 87045020344130017658339344) (lf 8191327264458147414166) (lf 3195245) (lf 87045020344130017658339344)) (node (lf 1053944579064422562) (lf 15571108036) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 110512261243017) (lf 35738356244527) (lf 17114783927) (lf 110512261243017)) (node (lf 119307817394327) (lf 7969930299079227113608) (lf 3522841) (lf 119307817394327)) (node (lf 8338730055520019054755) (lf 15101272279) (lf 3441023) (lf 8338730055520019054755)) (node (lf 1450033) (lf 9076870068535266164902) (lf 1450033) (lf 1450033))) (node (node (lf 5435957261) (lf 140200551866551) (lf 16779018428) (lf 5435957261)) (node (lf 1286173) (lf 53331750395977) (lf 3375425) (lf 1286173)) (node (lf 127004935774371) (lf 15101305051) (lf 1572928) (lf 127004935774371)) (node (lf 132503030800529) (lf 132506789404841) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1220629) (lf 9445602264933595545776) (lf 70927023743041) (lf 1220629)) (node (lf 12819095703) (lf 14430134419) (lf 3490135) (lf 12819095703)) (node (lf 97318121824393) (lf 1008928926708973726) (lf 123158724870216) (lf 97318121824393)) (node (lf 9076653869361651925142) (lf 69826438324327) (lf 9076653869361651925142) (lf 9076653869361651925142)))) (node (node (node (lf 7231862348606289805445) (lf 1414164371881811994) (lf 2023651) (lf 7231862348606289805445)) (node (lf 118209782145171) (lf 15436677319) (lf 3178761) (lf 118209782145171)) (node (lf 88521223381137) (lf 9076798001593970114710) (lf 3482023) (lf 88521223381137)) (node (lf 103365905514636) (lf 15570862244) (lf 103365905514636) (lf 103365905514636))) (node (node (lf 15944059559941) (lf 69823350956079) (lf 860217) (lf 15944059559941)) (node (lf 7969714099905612644488) (lf 876621) (lf 3375401) (lf 7969714099905612644488)) (node (lf 1351843) (lf 15101272217) (lf 1245208) (lf 1351843)) (node (lf 62126769446953) (lf 62129454243913) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 11879456909) (lf 9371810785588483047582) (lf 1720445434923434046) (lf 11879456909)) (node (lf 85837127663781805736280076) (lf 53331750363153) (lf 3195205) (lf 85837127663781805736280076)) (node (lf 127005875364007) (lf 15101304989) (lf 1884262) (lf 127005875364007)) (node (lf 12550824099) (lf 15638012073) (lf 12550824099) (lf 12550824099))) (node (node (lf 10537312403) (lf 9445602263833815416992) (lf 8657838145) (lf 10537312403)) (node (lf 35736342749213) (lf 14564237461) (lf 3277151) (lf 35736342749213)) (node (lf 6789194545579406164104) (lf 106390194929471084095537232) (lf 131955757547606) (lf 6789194545579406164104)) (node (lf 1515577) (lf 140203907735783) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1204357) (lf 35737953443865) (lf 62129856716849) (lf 1204357)) (node (lf 1237015) (lf 13490495621) (lf 17248952545) (lf 1237015)) (node (lf 53328528777241) (lf 120960373522580) (lf 3514795) (lf 53328528777241)) (node (lf 1400875) (lf 9445746396616225063072) (lf 1400875) (lf 1400875))) (node (node (lf 9740205152083120300036) (lf 1548475) (lf 2056371) (lf 9740205152083120300036)) (node (lf 84628054252196339615170568) (lf 99135754527527676485877828) (lf 3211535) (lf 84628054252196339615170568)) (node (lf 8265006124671624773776) (lf 5973401673) (lf 3473785) (lf 8265006124671624773776)) (node (lf 11879702695) (lf 1612349146718330918) (lf 11879702695) (lf 11879702695))) (node (node (lf 148437157003280) (lf 106115691405487) (lf 2056379) (lf 148437157003280)) (node (lf 1269787) (lf 6241787981) (lf 3424567) (lf 1269787)) (node (lf 1368103) (lf 14832853203) (lf 100066027552796) (lf 1368103)) (node (lf 106114751783081) (lf 7584161865) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 14027071633) (lf 96718788228421268019740704) (lf 9445881518900173848766) (lf 14027071633)) (node (lf 86441664369572614550798358) (lf 1080987069898653896) (lf 3457353) (lf 86441664369572614550798358)) (node (lf 31339370061863) (lf 53332690034775) (lf 105565599039546) (lf 31339370061863)) (node (lf 1396149973103861782) (lf 200118633341034) (lf 1396149973103861782) (lf 1396149973103861782)))) (node (node (node (lf 78582687194285503361908741) (lf 106115288719529) (lf 111225898279995991730552880) (lf 78582687194285503361908741)) (node (lf 47832447049751) (lf 1630279) (lf 3195139) (lf 47832447049751)) (node (lf 53328528744465) (lf 1540282755513507862) (lf 3506535) (lf 53328528744465)) (node (lf 15771984035) (lf 15772475619) (lf 15771984035) (lf 15771984035))) (node (node (lf 92919001391241) (lf 1548445) (lf 1126035161941164210) (lf 92919001391241)) (node (lf 119307280507029) (lf 110514274869385) (lf 3195157) (lf 119307280507029)) (node (lf 12013838499) (lf 53332287234073) (lf 3219847) (lf 12013838499)) (node (lf 12819226791) (lf 9076870068535266394278) (lf 12819226791) (lf 12819226791))) (node (node (lf 11678236816) (lf 140200686117047) (lf 17181917404) (lf 11678236816)) (node (lf 87421711769747) (lf 14832738501) (lf 3440955) (lf 87421711769747)) (node (lf 56628540153895) (lf 53332555816989) (lf 109962437656616) (lf 56628540153895)) (node (lf 16174686377) (lf 16175145191) (lf 16174686377) (lf 16174686377))) (node (node (lf 10134659219) (lf 141300197744817) (lf 8658083937) (lf 10134659219)) (node (lf 14966595743) (lf 1794259) (lf 3342673) (lf 14966595743)) (node (lf 89464347826477860678582280) (lf 69825498701855) (lf 131954281152576) (lf 89464347826477860678582280)) (node (lf 105015642742935) (lf 69826572574827) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 11074183301) (lf 105565532897448) (lf 1153054011731607728) (lf 11074183301)) (node (lf 100615985504407) (lf 179227241136199) (lf 3457285) (lf 100615985504407)) (node (lf 88521357631641) (lf 9076798002144061571222) (lf 3285391) (lf 88521357631641)) (node (lf 12684927117) (lf 15571108004) (lf 12684927117) (lf 12684927117))) (node (node (lf 756688309946753156) (lf 35738356244511) (lf 16577781975) (lf 756688309946753156)) (node (lf 119307280507017) (lf 8560262138234951729288) (lf 3522845) (lf 119307280507017)) (node (lf 1351717) (lf 14564384969) (lf 3473791) (lf 1351717)) (node (lf 35737416622121) (lf 9076870067985174806694) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 5435957257) (lf 140200551833775) (lf 17181671612) (lf 5435957257)) (node (lf 51129237069845) (lf 62128917192781) (lf 3440961) (lf 51129237069845)) (node (lf 100617059377319) (lf 1810651) (lf 1638472) (lf 100617059377319)) (node (lf 12550856883) (lf 128108608430249) (lf 12550856883) (lf 12550856883))) (node (node (lf 1243008891927830546) (lf 9445602264933595545760) (lf 70927023611969) (lf 1243008891927830546)) (node (lf 14966579351) (lf 14832836819) (lf 3539287) (lf 14966579351)) (node (lf 128104984289447) (lf 1144037465621479582) (lf 131954818023496) (lf 128104984289447)) (node (lf 9076626847213796245654) (lf 69826438291503) (lf 9076626847213796245654) (lf 9076626847213796245654)))) (node (node (node (lf 1122313) (lf 9224227824150620029098) (lf 2023635) (lf 1122313)) (node (lf 118209782210711) (lf 15436792007) (lf 3260681) (lf 118209782210711)) (node (lf 123705863938201) (lf 1777753) (lf 3252619) (lf 123705863938201)) (node (lf 3288719403) (lf 1892455) (lf 3288719403) (lf 3288719403))) (node (node (lf 42332338626565) (lf 69823350956063) (lf 1693423835615526968) (lf 42332338626565)) (node (lf 7969822190145161576596) (lf 181426532859980) (lf 3522857) (lf 7969822190145161576596)) (node (lf 11342749829) (lf 14564270233) (lf 109961363914776) (lf 11342749829)) (node (lf 62125695639569) (lf 62129454243881) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 10805715081) (lf 1581121) (lf 1720445434923302974) (lf 10805715081)) (node (lf 8117414157133615939724) (lf 62128917192721) (lf 3211591) (lf 8117414157133615939724)) (node (lf 819750800968704162) (lf 1810637) (lf 1966192) (lf 819750800968704162)) (node (lf 12550824083) (lf 1080992019110232232) (lf 12550824083) (lf 12550824083))) (node (node (lf 86321931657349) (lf 1613893) (lf 17249067249) (lf 86321931657349)) (node (lf 53328528793629) (lf 14832672917) (lf 3342687) (lf 53328528793629)) (node (lf 8560118009301034123428) (lf 106390194929471084095537184) (lf 139652339056726) (lf 8560118009301034123428)) (node (lf 35737953558569) (lf 140203773485287) (lf 35737953558569) (lf 35737953558569))))) (node (node (node (node (lf 10872832132) (lf 4362543145) (lf 62129722499121) (lf 10872832132)) (node (lf 30238650343447) (lf 13490495621) (lf 17248952513) (lf 30238650343447)) (node (lf 35736342732817) (lf 120960776175764) (lf 3359079) (lf 35736342732817)) (node (lf 1342104577880973346) (lf 1892579) (lf 1342104577880973346) (lf 1342104577880973346))) (node (node (lf 92918464454789) (lf 12685107357) (lf 1859795) (lf 92918464454789)) (node (lf 84628054252200188107210760) (lf 99135754527523827993837576) (lf 3244303) (lf 84628054252200188107210760)) (node (lf 8265006124671624741008) (lf 48934106505241) (lf 3506553) (lf 8265006124671624741008)) (node (lf 12819243183) (lf 1612345848116068390) (lf 12819243183) (lf 12819243183))) (node (node (lf 1302673) (lf 106115691405471) (lf 16846250171) (lf 1302673)) (node (lf 32437673631771) (lf 7315529805) (lf 3473719) (lf 32437673631771)) (node (lf 30239321546787) (lf 14832853147) (lf 109961632350236) (lf 30239321546787)) (node (lf 132503030849705) (lf 7584161833) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 14027202705) (lf 96718788228420168508112928) (lf 9408965512754617893054) (lf 14027202705)) (node (lf 10805829787) (lf 1008921229187940496) (lf 3490121) (lf 10805829787)) (node (lf 57727112241161) (lf 69825498701915) (lf 117660227125306) (lf 57727112241161)) (node (lf 1396146674501730326) (lf 200118633341004) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 10000343173) (lf 106115288719513) (lf 1153054011731804368) (lf 10000343173)) (node (lf 10256632915856673923090) (lf 56630687899719) (lf 3350935) (lf 10256632915856673923090)) (node (lf 53330676293657) (lf 1540279456911376406) (lf 3539303) (lf 53330676293657)) (node (lf 15772115115) (lf 15504007331) (lf 15772115115) (lf 15772115115))) (node (node (lf 110511187435657) (lf 1564735) (lf 17114783975) (lf 110511187435657)) (node (lf 88520954929289) (lf 128107668971721) (lf 3277079) (lf 88520954929289)) (node (lf 11476983971) (lf 6510288921) (lf 3359103) (lf 11476983971)) (node (lf 16040452263) (lf 8781695141208057757862) (lf 16040452263) (lf 16040452263))) (node (node (lf 1187857) (lf 105015911309487) (lf 17181917372) (lf 1187857)) (node (lf 102815008776339) (lf 990906280989720716) (lf 3522875) (lf 102815008776339)) (node (lf 96218610196643) (lf 53332555702301) (lf 1490998) (lf 96218610196643)) (node (lf 106114751733905) (lf 15638257865) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 10403094675) (lf 141300197728433) (lf 8658083905) (lf 10403094675)) (node (lf 12819095707) (lf 1728659) (lf 3359063) (lf 12819095707)) (node (lf 89464347826477860678565896) (lf 12913288357382577635358) (lf 139650862661696) (lf 89464347826477860678565896)) (node (lf 7010591510958326464662) (lf 69826572574823) (lf 7010591510958326464662) (lf 7010591510958326464662)))) (node (node (node (lf 13221666949) (lf 11584834534455803985946) (lf 1153054011328954544) (lf 13221666949)) (node (lf 118209782161559) (lf 127008023060679) (lf 3547567) (lf 118209782161559)) (node (lf 106113677910169) (lf 9076770979996205891734) (lf 3375473) (lf 106113677910169)) (node (lf 103365905563812) (lf 127558517031076) (lf 103365905563812) (lf 103365905563812))) (node (node (lf 900803498022609028) (lf 69823350956091) (lf 16577781943) (lf 900803498022609028)) (node (lf 101715094446217) (lf 8560262142083443769480) (lf 3522847) (lf 101715094446217)) (node (lf 11342749859) (lf 14564384921) (lf 3506559) (lf 11342749859)) (node (lf 62125695688745) (lf 1908841) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 5436088337) (lf 140200551833759) (lf 2089087) (lf 5436088337)) (node (lf 33537319477269) (lf 53331750395921) (lf 3522881) (lf 33537319477269)) (node (lf 127005875314855) (lf 14832853149) (lf 1753174) (lf 127005875314855)) (node (lf 12282388643) (lf 16175145161) (lf 12282388643) (lf 12282388643))) (node (node (lf 86321931657363) (lf 9445602264933595480224) (lf 8657969249) (lf 86321931657363)) (node (lf 14966841503) (lf 14832787653) (lf 3195229) (lf 14966841503)) (node (lf 128104447402121) (lf 1144036915530088606) (lf 139651399532616) (lf 128104447402121)) (node (lf 9076653869361651826838) (lf 132507192090855) (lf 9076653869361651826838) (lf 9076653869361651826838)))) (node (node (node (lf 40134926082057) (lf 1548349) (lf 2023603) (lf 40134926082057)) (node (lf 819742003801809042) (lf 1646665) (lf 3326217) (lf 819742003801809042)) (node (lf 106113677861009) (lf 53332287348809) (lf 3375481) (lf 106113677861009)) (node (lf 3288719399) (lf 61029942616103) (lf 3288719399) (lf 3288719399))) (node (node (lf 1207006482650996740) (lf 69823216705591) (lf 2089211) (lf 1207006482650996740)) (node (lf 7969822186296669536392) (lf 1794253) (lf 3195179) (lf 7969822186296669536392)) (node (lf 1384613) (lf 1008925627905540248) (lf 117657945423896) (lf 1384613)) (node (lf 62126769446929) (lf 7047274569) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 11879456905) (lf 96718788228421268288241712) (lf 9445881521099734106302) (lf 11879456905)) (node (lf 8117414157133615890572) (lf 12396644407632368042000) (lf 3227975) (lf 8117414157133615890572)) (node (lf 1035923583082487970) (lf 14832738461) (lf 2080894) (lf 1035923583082487970)) (node (lf 1499191) (lf 1925227) (lf 1499191) (lf 1499191))) (node (node (lf 10537345173) (lf 178125984563269) (lf 17249067233) (lf 10537345173)) (node (lf 53328528793625) (lf 120960776290500) (lf 3375457) (lf 53328528793625)) (node (lf 8560118005452542083208) (lf 106390194929471083827036192) (lf 139654083887216) (lf 8560118005452542083208)) (node (lf 4362543159) (lf 1144046262788341934) (lf 4362543159) (lf 4362543159))))) (node (node (node (node (lf 1089541) (lf 4362543129) (lf 111225898279995991999184976) (lf 1089541)) (node (lf 47832447000599) (lf 1679557) (lf 17248821441) (lf 47832447000599)) (node (lf 53328528777233) (lf 1761367) (lf 3424615) (lf 53328528777233)) (node (lf 11745452195) (lf 1925347) (lf 11745452195) (lf 11745452195))) (node (node (lf 92919001325701) (lf 1581245) (lf 1859763) (lf 92919001325701)) (node (lf 84628054252200188107194376) (lf 99135754527527676485877768) (lf 3260687) (lf 84628054252200188107194376)) (node (lf 11208532131) (lf 5973401625) (lf 3539321) (lf 11208532131)) (node (lf 16040468655) (lf 13208364209916567142438) (lf 16040468655) (lf 16040468655))) (node (node (lf 1433745) (lf 106115691372719) (lf 17249034429) (lf 1433745)) (node (lf 32437539397651) (lf 6241755205) (lf 3506487) (lf 32437539397651)) (node (lf 30239724216359) (lf 14967070875) (lf 117658213859356) (lf 30239724216359)) (node (lf 12953460905) (lf 62129453998121) (lf 12953460905) (lf 12953460905))) (node (node (lf 7674638256168252833928) (lf 106115691421873) (lf 2105473) (lf 7674638256168252833928)) (node (lf 10805829783) (lf 1080978823225868432) (lf 3195211) (lf 10805829783)) (node (lf 89464347826477860678582308) (lf 69825498701911) (lf 126456320278586) (lf 89464347826477860678582308)) (node (lf 105015642841255) (lf 1957999) (lf 105015642841255) (lf 105015642841255)))) (node (node (node (lf 11074084997) (lf 101717107875993) (lf 1153054011731804336) (lf 11074084997)) (node (lf 87421443301523) (lf 179226167279687) (lf 3375365) (lf 87421443301523)) (node (lf 53330676293649) (lf 9076798002144061571270) (lf 3457387) (lf 53330676293649)) (node (lf 129204361715875) (lf 15772442787) (lf 129204361715875) (lf 129204361715875))) (node (node (lf 110512261177481) (lf 35738356244535) (lf 17114783959) (lf 110512261177481)) (node (lf 101715631349911) (lf 8560262142083443769540) (lf 3490073) (lf 101715631349911)) (node (lf 15235080355) (lf 5973286937) (lf 3383707) (lf 15235080355)) (node (lf 16040583343) (lf 9076843046387410583718) (lf 16040583343) (lf 16040583343))) (node (node (lf 2214731789) (lf 105015911309471) (lf 140754267373756) (lf 2214731789)) (node (lf 981886983952629915) (lf 1712209) (lf 3350935) (lf 981886983952629915)) (node (lf 100616656707747) (lf 1567303803656044572) (lf 1523770) (lf 100616656707747)) (node (lf 132504104607913) (lf 15638257833) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 7748434236364146507923) (lf 7121298999747529801888) (lf 70927023743073) (lf 7748434236364146507923)) (node (lf 14966579355) (lf 14698602707) (lf 3424599) (lf 14966579355)) (node (lf 92919941079177) (lf 140202833862871) (lf 117661166649416) (lf 92919941079177)) (node (lf 9076653869361651925158) (lf 69826572574767) (lf 9076653869361651925158) (lf 9076653869361651925158)))) (node (node (node (lf 13221798021) (lf 1414164371881812010) (lf 2056439) (lf 13221798021)) (node (lf 100615985488019) (lf 14362935495) (lf 3383707) (lf 100615985488019)) (node (lf 123705863954585) (lf 9076798002144061472918) (lf 3457393) (lf 123705863954585)) (node (lf 103365905563788) (lf 15168209060) (lf 103365905563788) (lf 103365905563788))) (node (node (lf 900812294115631236) (lf 69823350956087) (lf 16577650871) (lf 900812294115631236)) (node (lf 6789122479188201341064) (lf 8560262142083443753096) (lf 3178785) (lf 6789122479188201341064)) (node (lf 11342749859) (lf 15101272265) (lf 3539327) (lf 11342749859)) (node (lf 35737416572945) (lf 7584161895) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 10805715085) (lf 9371810785588751483038) (lf 1720445434923434078) (lf 10805715085)) (node (lf 51131384569877) (lf 62128917192777) (lf 3547567) (lf 51131384569877)) (node (lf 127005875298467) (lf 1843421) (lf 1835104) (lf 127005875298467)) (node (lf 12282388627) (lf 16175145129) (lf 12282388627) (lf 12282388627))) (node (node (lf 10268876947) (lf 9445602264933327044768) (lf 8657969217) (lf 10268876947)) (node (lf 1318945) (lf 14832836805) (lf 3244383) (lf 1318945)) (node (lf 128104447385737) (lf 1843297) (lf 123159664394326) (lf 128104447385737)) (node (lf 9076653868811560468630) (lf 140203907735787) (lf 9076653868811560468630) (lf 9076653868811560468630)))) (node (node (node (lf 9740061028098951421956) (lf 35738222026781) (lf 2056419) (lf 9740061028098951421956)) (node (lf 963870386419851410) (lf 44535120453641) (lf 3195149) (lf 963870386419851410)) (node (lf 123705863905425) (lf 6510288983) (lf 3424633) (lf 123705863905425)) (node (lf 4228259887) (lf 57731273252903) (lf 4228259887) (lf 4228259887))) (node (node (lf 13758603405) (lf 69823216672815) (lf 2056427) (lf 13758603405)) (node (lf 7969822190145161576584) (lf 1925325) (lf 3178801) (lf 7969822190145161576584)) (node (lf 11342749829) (lf 6376104027) (lf 92369446043676) (lf 11342749829)) (node (lf 11216124835161333678096) (lf 7047274537) (lf 11216124835161333678096) (lf 11216124835161333678096))) (node (node (lf 14026940553) (lf 96718788228421268288241696) (lf 9445881521099733975230) (lf 14026940553)) (node (lf 1302559) (lf 12396716465226405969936) (lf 3342663) (lf 1302559)) (node (lf 1384489) (lf 1810589) (lf 102266795671606) (lf 1384489)) (node (lf 34638441930775) (lf 1630363545496281130) (lf 34638441930775) (lf 34638441930775))) (node (node (lf 10268876933) (lf 13758963909) (lf 17249067201) (lf 10268876933)) (node (lf 53330676293663) (lf 120960776290452) (lf 3440993) (lf 53330676293663)) (node (lf 8560118009301034123400) (lf 106390194929469984315408416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 3825655849) (lf 1974385) (lf 3825655849) (lf 3825655849))))))
set_option maxRecDepth 524288 in
private def p2470868 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdea32bc2d706f107d610881cd0386091c025809303e9195604885aa8ca7025421b8651866a1652327c34b06ca0de20acc43502b1172e10785ca8c9b083c04980be81cf030407380bc834306840ce83a28c970f2c2e74631852a18c22d1c45b0b460dea053c071014d0d8e1b483630b410fbe11c823b0b410fae1f783eb0b4106ae006801302f903d618981f3035603d412b464983aa10d40ab81f686230b5c1be409d80e20c02035c315061e03cc035809c856f0a0415b42ef86220c54177842901ea026a323c38b0855191614185e285a70b6c16946438742142c27283088c83167c29642cb889a0b2c31fc41f072118f6272850a8c7704e40a080048c730e141d7463781060d8427a463588520bfa319c4e90895187e194860e89530f5c1c940ff81fe097a0e8c1d90c3d07160e881c482930e8c1d0814909520a3a0acc20d048e07bc0f881590bd118c621b80950b2918be0ea81d70009131e26384e5061518b614083950c571094180462986ce115a2cbc1b90b2d189e11e85db8bee164428c44bf836608e412e40a581fa0214052424b8496176a0dfc4bf037d17e61c4839682cf087c084825e8013059c004816a82d300740b445af878a06e42d7843a8afb08b428c41ad88660f340d6456b8afa15b423d856a8afb11fc242857c8b1f157423f855089cf139c1cb453d846a146229dc43f08a114ae11a86068a5308e411d8492875308d429641ad852a0e142fc83a9035a056c09383928a43163c184451b85b20b44195451987da116228bc49309ba0a42289c22708a50cae1b2836b0b410b4e16985a0854f007419582a68a2312a4149450f88420bfa0c4c1d3031204d40a78131083207cc0f78093049a012c01581c902f1142603b8091011e02dc2ec802b009512de0ed84b70581137e28484df0a751426191832f0a79140e19683290a7513d6188831308660a62267c3870855019e0128066811f076c176808f019a01ba1d8c42906050eb61d68419076112461948490893b133c24e449b8a26126a26ec51b09b90aee29582ba800314ac00044f18a56144226cc52b09e9135e29584d8895714ac255449f8a56127a021c5290085038e26b80e28977135c25d44e18a421382272c50309e1138e28184e487bf14641ef400b8a32002a25ac5190a2d129628c85088943146427143df8a1e0f7a071c4b501c5010e250804289271294021400b8926002a247c48f0015185e107861689230f0c24845d983a61762253c4a70085122e20c83968003122c0004625804a05e2311c14b02d113360c58194834b135c266406180c20692310c09903e1125e1b084968c3f062410d461d831604c230dc59f0a39026e21b809b03e118660e984b7888a063410d4111808604442508529096d0c5e09e839886230c4420d8316894f144c253461783e207bc04985d28c2b054c0f7434386860d0418742478492091c02545b5839a16d2231c25304aa012a230c463082e1182309c0830625028e04380a28b7f082c2df42ef862a0c5c17783728c230d7c181830505d20cf22dcc35f05fd147e0f981f1035616e2248c47505ae10ec248851e8c17021c0f146038656182a258c32b0c05125624a84b08947128c02144e9887a157216fc2df008613a429484a08c1f11e408485c78b8e10ea306c3cb0725182e16b837e8c1302640f94607843e1816080825e8c07040c00e80a6815b02b40bc4601829e07ba2ffc287072d12be28184ae8bcf0e141e785e6878f0ca421d42a7878e0b5c15345fd812a07ca2fdc32f087517e61c28433052a0f341d745f7829607822fac3cf02f50b2e229844d059617522f7c23708e20972297c3530bdd13b629784ec8be704fc0be45f181d6018402545ef85d60c0a2f6c38505020f341ca45eb827e0a241ca45e98126012a2f3c137072507160e2804a8bcb0e1c1c845e380fe0c022f0c29b07a60a5a1a3c3ed07761612077c0ef068e0dca2efc23d03c51776140839089cf107c22842bb89ce0aea2edc43103e1091603e835f05d20bfa121c243048914b61b3845a84a309440f84497892e14b422d45d982a609340f645d7884a0bfa2eac43f08820b022e9c1530095174609b817c8b9f0e141c845cd8596112a2e5c15502f9172621e844a8b8f162c13245c585020e522e1c14f03aa07ca2e0c14f02f10916122804a8b7f054c2dbc5b7048e16f620e81f48b77053c0ea81ec834b06942dcc0e9009516de12381ec8967125425945b58386012a248c37f092213fa2d9c44d08a610fc2c345b1884a0e242d483008b5f162c13145ad867602fa2d5c33b00ee02f225ec52b097916a603b80048b4f0bb403745a587aa156a2d1c59f09f9168602182bb094614ac27345018a0614022cac2e9062916362c6852c89ab13542ca845a8a0f148428344c9892a13222cfc52f0a591676221842a8b37148428f4599892e13b41854597820209922cac4950a6d164e17483128b2314c4261c5210985163e29884ef8a4213ba2c6c52f09a1137e193856e893301dc17682fe8047010c01184a10a521262254c4df091b010c24684a8832306640cb8129032114162978504898314bc260458b8a3e14842694589892a13522c3c35306b60b022c2c14b0745160e169834d06fd15de1a5836306f515c62b8831f065215ba2b8c577064615c22c0c31f065a14f22bfc28105f9) (ReplayFast.packedGroup 6 0x1142054c31d0471026623981f90226026409680a90a92153c1df807d046a03ac2a08555035210dc17484d1092e0c4a096c09903f20e6c08985490a9e0efc0758555016b025405a40eb88e60c7c1d480b98c3610ea05ac4370b2a0ba414c831305fe0c041a082ab06e603ac05c409983f2044c2a48099016a01f403f80770a82001408483bf08e60e6c221812d053615541b3831f08761494280837b06fa0d2416784170472171c2a985a50569105e10e8450825b110c0e9843705d21a8a04cc549077e11cc0fc8099010602542aa8367063e10ec2cc851c813315241df81d308e607e41cd8113088602642aa831f025a10ea04cc43701321654174842b05320c4c17f830106820d6c1418005071e0b02096c22307361554362812d0c32161c20b46c5845a1afa096c4430446074c09642a3859e0dfa0e4c27b0545044e089855c838304d40bc81c10392012a290c5970ab5048e074812304ad0bce10f85408227155c179855080f7009c03d8119016e044c025423986ce0a342908367051a0c24084836708e613cc276858909fa097c2c583650cca0b0c11c85a107e218a2361c28d0a410bce19d82f306ce1b0619a855485e711cc179831b0ab2154c1de83350aaa1aac14681510d7a148418483f107e6150422d84ed021208ec27e82c306ca19942d046ab8aa6153c2aa828d0a420ea208cc02b023202da2e9c5d303d9057622186aa825b04b40ae46bf8a3a167c32c46bd86be110c1128450882f105c228412d83ee04b410d45298a5206a60b3854e82bb07dc10d81a902b91aee0d783b285e70bcc0aa8435066a0cec35bc2970c710bce17985508ccb041c33242f385e6155a323c22308a10bce19d82f285bf171c161837d036e0b7a2c5c23b01fd0bce35b84790cae0c6c179821d0aba15242a985410792042421d85270b12097c1118529846a153a179c6b708f2195c18d82f30aba15242a9854f0a820f2411a843b0b16059a179c43503a6110c17984508927124c29481b38366098a179c35306b60bcc32382c08d6f08ac35b46b98b1610ea35bc55d08f2195c18d86b70a92154c2a783c9066a10ec2aa851d0b3e0ea235bc44306be114232bc2050a91182621a860885e311bc32b40ef89a2059a04cc1d705e20264077806e8c8f10fc32346b5844e1132359c2e906260d8417f86b186920dea0d5c20f02aa06ac35843c787920f1a358c62f03e51abe107815503d9178e14485e283eb05540fa4141851205041cb4115823a045402546ad827a0e4a355c22308990196032840e8d53118c30b45d1829e1742091c0470245133e26786a6805b00b402545e1823203020d5c027041e05540f681f302fe06ac03080b682fb009c0be80bd00c2004c0bc43b3876617841d5417f82aa05fc31746a7850e0b02352c35b0b911a8e1c4842a8d430a1c1cc425183a609422e3c1b90b8d1a7e11584508d3b0f241e285728b8f0f142e3469b84f60aa20adc12702b50db621282f5072d0cfe1bf833f06d90f9617483e48d330e142ee40ef81de0c4a34bc2fd002a0bfa2bfc38b088a19f21f2c3330afd0f8e140830485870dec161837c85730f8c15c83e48d2b074c0f944c786ce131a349c1fd045e0972029c05308151a46100860a8d1f021c0f240d7851a0c2206ac0d701aa0dea346c2ed00091a2e32084d08d1302440f94687845e059a324c43502ae192405481ee8d0b15440fd854c8d0708142a846818ab606e42a445ff827217fa28cc55b0a32156233fc23d03c1120630d852c88c312041fb8460878f08141e3467d831a0fd41f0462b8c560e4233dc5dd05020cec315467989d219de1a9844a8ceb084401580b68b5f11dc2d74509841e1422308c13f0c2116be10285ae8313083c0c445e583921792014c3d9005118361c2860c875311cc1d4453d88e214f22fac4370be919ce10485488a271214289408f80ee023a073c0e7013d19c602d80368cdb0a0418042a385ae0ee415145978aa6199c2aa42038406165a312c419072518461ec8285073100be0e6802e8bcb04ec3124035841215241038551006a154c11383d90102177420f858708a10b661ec839081030a041ec85e480f3020403c8004806b081c2a882090a9219a41bb80a103f20a7401a81030a8208a41af84510baa0a1c30884e7010201e42de4035865a0b642ac843502aa0a740508601079e0e142f580350bea0a5a01ac5ed006a0012300c559086a055431c42d985ae0a74237839b07da199c14c8555086e089c336851908ae08b41b0860105b2001409f866f85120e5c27383870b0d19b621b846f0a6a14041bf837d06920d8416c8451083e175414385ed072d19ae09f80048c730f3c31c409b848e026c025466984021532333c3b907da054218cc4ed06110b6617880990631043e16c810f06fd199616c837c8c7b020c2d3435d85b20aa2078c1f301e207ba1aac5eb051219941c3835d06aa0b02186c63d061905fe0bd800f02fd18060ea86008ccb17ac0408663884a0c0a330c23907e61162014c0290cbf04fc0c0465d8692168a32dc1d7048e012c04b81f0805f00bc0c0465988e614b2321c07d06760c12304c1d502ae07ca0bec0bb001a02fa02ec17b00ba05f22fac1d70c1117b609f85bd826e00120f6c5bd03d90546146831d06ce190a01ac3cf0bda05442fa817d039a00d21b2c34b06ca)) (q (ReplayFast.packedGroup 6 0xcec32242d988f20f1a15ac3cb0d310a8e08e8674851f0e242ff42518862094212cc559044b0e1435641fb878a05aa0dec40908160b1416e4105837a041413241f3886e17f20e9c47103f5032e00e816a812f025c065806e832b1a142a4416d805603020b3c01d079205b2097c2a3082503ae24e84ea816b0e1c1c9405b80b61572047c07f0b61016e02d855680eb0e1c1cb405b8aa2016c0b380eb00ea11cc2a681fd046e023c2a0810903a6097c2aa84d109a60ba4260859f0b3602d42a98645050216c416c40b585d208dc239832908760f0c1de855b0ab2116c3258385050e10cc1b085d5004210aa047c0eb016901d610e80750a820744221841706a60d6c160818d02ba12240e58197032a04d409d80050082023c12c84b680eb01d41af842108a103ae02d83350a9a1554075812f03fa042415a41d383fa0ad2097c0eb066a016c18d854d0aaa04241b3823708e60744221865d082d03ae147854100b615340fe807d02ce0cd419d805b063615342aa8367046e0a5c23981d3044a153c09786ab01d607cc29b85350ab20ed40a181a509ca18e4185821906aa179c20e80c30c7a001215ac23708e61a2c12f428f8a82087403e81d386be074a142c13d0c49059e0b3855683f707ec11b85da848b0c7406b41b786ce0c7417841ad8c6e116a0b3c1670aa106a61c681d90b39059e2a481a902ce016c342823708e6155418f852d0a6e14c4264859b0bee0f1c21d85590aa60ed434c41a980b615320b3c54903520914183805b0d0a153411b8167050a11cc15a83c70359059e11b847302960efc0b385f7078e150426284c10986042425284d10a620e940db845b051e0dac26e849284b3011c12c41ad8ab206b42a942b58212091423985270b12097c131821d0ab2125c340838508861144325867d05570d4c3534285848a150211dc3ed01e107ce33f859108b5008620e84290c26078a004c009004106a62ab85510a92016c18d8335067607cc235823b0a9a1a1411b810908d615541b386590b4614dc1a4858904be06a422184168477150c29f85470a8a08dc35f83c6836f06dc082826283e7155c2a8805b0a921a1419d807d06be074c11286c10aa6153c1e480ea83a7114429d842108821a9c1814167846e059a0c1c237046a157a0b3c51d098217da02dc05b0ab9044e250852281e314141d1405b80b6155a054c5ab00c701fc002405b8aa202a402d806281330f3c0b3405b8226016c04c84730aaa0d9c18f8541021203c421481d703aa074c002854f0d2e08d432e40f182aa10d410781f301e207bc0488183004e00ac002804b071a1aea0c1c20f086a05540f980910d6e0f4c0b3c5ed0b9502a6089805b00c602640aa8435041e01f41af80750bae10a41d980f103de06bc025802b0bc102660aa8435041e02542fa86af0b8605f400240638152018c21b829b00b6044c04c812380620a041ec82b2813310dc04c40a98226018c20d807580fa16e2031c05b022601d40b380a9053600c410783d90ba20ad41598285000a18bc04880bf00c6147a054c113041e00c404a80bf0306048c03080290b5602a20c1c20f0062025405f81f103da10a43178153062617c4014416780b6083c089829902ce02662aa836708e615642a985410ae20ef414686c30212054418c83f107e613f422d86650476026203ac05b0226060c107803100ea0f642e88611000901d604880750179060e089805b041e0a640b382ab030601f41af835505fe175c17685bd09510aae089805b041e0a640b383d7030714842ac4167812a0bba02dc55700b61542096c183026102d603e812c80b7152410280b508e60aac02d807d0a9e1504097823502cd016e15580b508e6016c0e982df078e01f403f80770a8204242ac80050aaa154c324831f0502192c11685af0ab50b7e1558205016a016c29385250b12140403e807f00ee156422181d308e615040028555021219241b3831f06f608b41a4841704bd0aae10280b508e6016c0898437012a01f403f807705d218bc002831306c20aac16f854109aa06a224bc4730a4e15042c481a885bf08b411a86490acd0aae2ce8239871a15620b3c58d02cd02d62a480b500b611cc1e380f58ab2154c1408385079a0e4205ac5270b1202d410284730a5214742cf80b50a8203d4097c54f0752155207ac113048902d6102847300b6044c05a80f50ab20f1c2a986310aaa0c7c21d83b50cf503d6084847302261494280844301ea0d9c18f837b0692191a07ac5250a02042423985590aaa10d404a85950d660a541948552816b1af42a0405b8aae016c2a84099858615dc2d0405b80b6026408980b500fe195c07a812e83a3087c2a740f5886e0254174862f01ea07c205ac05b0736044c05a8657025f15542a78549077e03aa02dc54908e6016c03e807f00ee02640548555063e0d9c2218657077e10ec2938589025e1504084825f000a08b411181d0825f11cc1df8239087502a60e98437012a0ba434a8005025e167202dc5490132074c089805b01520c7c2aa40a9877e02640e986570226016c239843b0a4e149435e85890a0215541b382ab097e162c2a080a902120b7c30742ab8132074c32b811300b60efc239843b0d7a15541b382398a4a1404221854102121ac420b405b886e025405e80bb00b6147a04cc0990aa104b61af822b0a1e) (ReplayFast.packedGroup 6 0x411e82370a9e1524183829b0a72154401d82430cce156a000c36708d60c1c00081ff0402002c14d852d009f0c6401dc5390a92048c2a9400b800207f40ff82010015006e018833b0181002e0fc8367063e11ac21c852d0a6a138c272850106160c24041828b0a7215242a88385079e048c2f584a9000a0bb403b8553079e0e14151800b0ab60f441088485039e0b9420a400b86ce0c440db82d701ee0d2405b830300361a6a000c46b0016147418f852d0a6e13240f0843b00020d9c29a84e506120e7c18e403980be1142005c46b0c8100060a281470296050c23581ff04fe0d9c18f83b5078a0f240b081650a5a14dc29a85330b3e0694272850106160224045830905160a441d684db07ce135c2558001007609f40698039069601cc005804f00a20df201cc4d9097a13c401c82ba81a7168c02ac05506f100e61a78039091e03540698219030a0ae41ef403b85aa0b0c01d8379020e0b1c039848e87d700c42ba43cd87b217121e3c15d076612241ab409b886e091c30a809a8783016c025423386ae112a04cc1ab0122026207fc23301fd0dde1b7830e85c3017c22542cd808e0b92158c56d0ad60ab602f86b484bb0d5c2e441938786152a038c46903fe189a02fc441087e107c3538397078e15242ea835b04ba114c233843f08821a9c05c8421060601c402f84e9055a121c242855b0326001403c80770a8214e401a8376855b17541ad82b106360f041da825d08a6119c2a882050876149c2c485d506b609742298467087e11043538421060602e427484430a9e0bbc002807900ee1504295853884bb17541ad82b106360f041da84e90886087422382270aa21a0c236843b0a3a149c2cf85890a9e08d4190825f08b20974115855b07ce06c42a0841302120b8202fc43f08821a9c20f839100be154a0c9c43f08821a9c17740b9888210fc210801305820d6c181405f8882108421f805f07aa0f3420f86a7072e0f1c21e85d506b60ac415682cd0326114c05c8488878f10fc22086a7083e12821e0c43f08821a9c31f4377896212bc2928336817313a4220843f076a0b041ad82b108a60c6c2338487090a156c1ed83ed07ca0cec2aa85390c5219cc05c43378412151215ec3cd070a1772159c2b306ae113a10fc3c107d5084615e83c6815b0844056408f8676023a02fc33700bd03e610f80f8823b084408e4273841609ca159c3370565016e023805a862f0f5c18b412586ee049219ec377067912261bb848885cb0ddc17242e386ee0b8a1b9c37706e50dc61bb837087030e042ab43838706155a08fc11f0aad045e08b855686a30d442ab41218242155a198c3310aad0dbe1b7855685c30b842ab411b8236155a1acc3590aad0ce619c855686af0d5c2ab44838906155a23ec47d0aad121e2438556866f0cdc2ab4243844212140e782428567108421f844100bd00ce19180d6801b0f54140845d056600cc315800d0acf0a0419d85b0875f0a2c1d740ad822a054c05685be852b10cc14a806a82db075c344411d823a05b20d1c1a302b5023e140808f024604dc09f829b000a0ba403b83008abf0e240024559870a10aa2a3c21f0d2515161e485fa80bf161c02f43d187a212140e783f5081d150e01580be8a7f09bc22482768a7712142254239847210d40ea842a8a5302a414c865281f308cc07c825e8a3f091c13b4519842209ac2da850f812607b217ec2fd0ab106a60d48558813302642ac44eb8c1215620fac1f50ab105fe0bf855889ab1abc2ac41ab8356156215ac2b50ab1131e2bf855887370e6c28c44c38b9e156225fc60d0ab112de325855882b305642ac44a98bce15620abc1570ab10a5614a855887f70fec2ac43f587ea15620aac1550ab110b62168558886710cc2ac43d187a215621e7c3cf0ab110d621a8558879b0f342ac43ad875a15621d5c3ab0ab10ebe1d7855887f30fe42ac43fd87360ff21c5c38b0ab10e161c2855885370e6c14d429987360a621e5c3cb0ab10f6e1cd83da87d70074311434d8a220a9a07dc2d70c9e06dc1b3834d06fa199407d83eb08ad128609e8396893b04dc2e040b1822a02c42df41238676048a24bc22708a1090e10882428927009c32f43b9829e0ee2239c2e9066a0bfa22ec3d50bb909e6217845c84e709e413982490b690fa6140835f0c8509c6242844c815300c419a820f086e02542e180a90179090e13c8271023a090a10bc3d70d5906b611e81ac81970f04065412d834a13240f08217028604b21d0c3e9074111c6331839681170c2c184808b0a2d0d1e28283468383053c0e040e781ce02f2232c22f0bed07be093812b03dd016e08f811500b50e9614683bd0749105e211846487a7075c31043c78d4e0e421dcc13702f5009613d8025003304ec00c432183720f1435c825c85fb17342e742af876e0e8a13fc08706420ee202fc2fd04fe0b02019c28105660abc02f8033001e003431643b9898e182a0d4c1a9077100861b080208563108421f844105610ee62ce81db000906b62cf84c1035a177a047c28107b21714047862c8767110c323438d851201fc182435587da0ee41d042b18d4e0bf2016c02d0561038626080e103c50c762a482258ab20f3c1124259876a0edc12c431986461b0a0d5c43503550c4e21886a885df04e42fc41ab879e06aa0fac43503e9025e0eb809685bf))) (q (q (ReplayFast.packedGroup 6 0x11b40018095060e083c050815f03560a6c007803b051a0d540288507000a14c42be85ba801f0064001820f0ab60044007800503ae0ce403b82ed0b4e02ec17f80630236045c1a880ce8033000c1078018802b000c107855d002a053c00281d701220c4c00cc33901550056107855d086205b400281d5002a170a001c095060e000c04180910126021c14b85530c0202c40a1802507ae14842ae8019000a075400ac0150625006604a8307041e009c03f8289027e00640bc805900960c4c0d3801b0761009604a8307052e1804107801f0a4215740128005004e17ca012c20f03aa04dc02e8312803f083c0e2800f0926001200dc0f70862118c20b8312802b024c048820f005617940e080048007083c00185bb03da054c00f80950006135410785bb002a00140eb80770b4e07c4218855d06ce00942e9806301ca153c00d83a90632154a012c02b00b602da00ac109012a000c26a820f03da050c013807f016e02f418d833b0aa60ef423c80b309fe005421881f1084e009200cc28900310096144813f072d005604a857709aa083c2ae805b06ce05442e982c30cca0fcc1f880df0b41000e107803102a6053c00a801f01a2074412880a90006013a00fc20f0a8201bc03d8079009600141768096802b083c018814f00c2118c037802b009a09442a78155028608b404a80a103ba057c0348005000e01fc05b80bd00ae0c6c19d8553051a0054058809b018a031c04684ad074a126c285801f09c60094152409b8166132c10c4069841e00c4030846300de0424068802b009a09442a78255012a05540f38143045a02840ee806900ee169c32a80bd0186033c2a9831b068a11e4058809b06d2023425684a7015a02ce28383a4815b134c26582610336085204dc6550aa60a3403b8455013611ec319409b8ab60c4427f84e1039214ba030c03103ce054c005809b009f00c40aa814f02a6083c00280ad004e01fc12783c1016d00c604a8307041e02840af806101660934129854f0aba0ea41b38031000a13ac14d804e80630254107816d086a0c642a980310ca902ce030800b041e02cc00281d702da10c404dc0770b4e03b4025809b04ad02ce1168095041e170c27584310aba11e41b380ad049e012c015805b017e0cec2a983190a5902b604a855d06ce002c107854f04ae0ea407483190aa600c42d640a9841e0bcc2a782510312093c002804b0137016c2844061841e009c03f80b700c204ec0bc40958aaa0cd41078555012a026c0f940958152155404a820f03ce05f431740ab8056047c05f40a98aaa025429484d4813714a40aa406f8a8201f408c406383ae1764031804b00de093c20d81f080c703342ec804a802b0ef42a9400f841e072c1dc400b801604d40058063002a0244007800481330924287406786ea0e02031c00b00c619ac09a800a80c7024403b820f0b7e045405b40158016083c0b7802b048e07b2008c3d70ab5002e0058011041e00540698277029e091c0f5805505450056008800b04e6035410785b5039a099c049861703da10640b981710c9a005405b400b801602b2008c0d5002202a40a981150132019c031847f0af5026610780950a86026a031c067002202a40a980ab022a053c06a809900c6083c12583eb017d026603380990152050c06a820f0162020c125855c81630a34191830d0749019e054815300ce004405840678152054c08a820f002202fc01880b3060e019c04c40b3802202a40a9811501aa083c05980bf0056026c2aa40b3802202a40a980b18156053c031c09100c502ae08a820f023a17a405d40a98132035410781f30a3205e4018802b06261574033c4850a42121a008c4870162035410780110b6a073428c826b0126185c0b98171016e106400ac2f907290046242833b015202c4107826f048e00ac0bc814f03d602dc2d480150022019c17182c909cd02a6134826d01aa083c05481810056189430b40a981aa083c13480b1015207c40f6848b02ea0be405b40a9841e09a413680b1012202cc055849d0a7e02a207bc34106e102a6054800481ab083c21380d5038e05e405681e9016e0e5c00a862e81ab075c0ea802700090266107815503ea02640bc8027005618bc0ac409983ea083c04c802b02ee05fc0ac40d3841e05e4056802b0a3d030619882e9085e0dda054c13f051211c2043c0310152048c14d809880e70c0402ac07700c5014619c83570931002e0e181148003000411e823706ce0c7c235854f088603042a8822100160804043830b09da13bc27e851d0a6210ec314840106f20d24228400b800208f42a7800b06920eca005c539000208f42a7823708d60c7c00580c1047e09041b380510a920f3c02a80730876077c18584ed09fa0de417882cf0aa600c419d82b680e701cc1e1855280ab0d9c28e852509da1404184805505e2145a028c46b063e000411b823d0016153c060823f04820d9c0ff83c508760144292850100a903062a8844301170884044c2710ab501ce1c283b50bb9015602a837a80a30d9c28e84ed01160d9c28e85250a02167c07d81110621010e02181be8017002c100808706ce0c7c235830b09e613b427784c90a3a14c40f2843b073a18a2005c001047a08dc1b3831f08d6002c0ff814b077e10ec28e84ed047609142a7855100a216942a940518442156c24282ca8017) (ReplayFast.packedGroup 6 0x41407c848d09f602e407282030202149428084950852028434b80cf053a0a0c01180a70761033e2a9833d05ae0c1c025407d824604bc01c4021819607542a6806d0041005e065854f010e02a4293858901360284042807d00f602e400b407d8196153c04380a90a4e162404d85b300fa04bc067835b06a602e408882c08197032c21381408197076c0ec80048043081c09580870152147429384c10b3e162430585550042043423c826304be06c410e84cd0b0e00e2010c1e301060384198846d0042116a036c22f0a9d00fe00e84750196044c19b40178246026c09783b308a2153c2ea8235007e048c097845104b60ecc2368539021a098c0d8811b032e06640238049030e005c092800501b601b406e411b88a210fc0c840f78a9207fc2a64091890a0ab2030c08500be02441e582fd07ea018207ac46b0a26156c1db8035087502d609e86a1016a0b041a983b281c30ba419880f701c203d427a4117809a11ca051c325014503ce18a80f3023503461b081168083034402040db81b61502097c22b0a81048e1af8540824308a42a0411f88aa122208dc45506e5046622a83fc822f117c2ae411587f61572088c3f70ab9041e1fc855c81fb11fc2ae40fb885a157207bc42f0ab903d61998592816302c404240cf819e0212033c067070503c6102832081970f0c06540ef8412059a05cc46d0a5500662228018802f005c05c40ed80be125a04cc20d013103ae21b83d281d30d6c22840e588fa1572071c2bf042100660c6801881c30dbc2ae406788fa019a030c0610819037e175833906a20bfa06ec0dd0a81031e0d180c702b500fe01f854081af02142ad40d5835a1472069c23d0d2101f6211844a80c70ba4199866c809b01f42a0404580c6150201bc037008a0132067c479040e0cb408680b0819b167c330832a81970b5c19482a8818f0b3420840c587320e4431580130b6102fe1c7818b07c102de21f86b48157110c10d4079871e1872035c38f029a063c098400987da0022029c05306ae01ac0ff815f0aa2119402f80b709821a0426880630a8e1502029c07900d607fc1df805308760ca42a8855308ca08bc1f484c101de150203cc3bf03fe014c038843a80d707fc1df8053087601ac038c0870a7101ae00480c306360f9c194831f0aa6155402f83e5050202ec174835b06a619b42f182c1072e01dc1f081290009014e029843d00d611fc35a406b8a3a07fc26084650aa1014e0ff851d0982052c33f855c806701c42ae4009815600242348477006613a4021c0c10aa10026055814b077e07fc03c800900d605aa004c079015600cc02180a102960efc0ff80c5017e14742918505096a0e9c029840b053e002407581bc817f01e401980430142052c1df81ff08761614282851500a6102420582c5054202fa062c0ab00d706e42a88227008600cc09081b100d608b424382748187017c060c4870d6902fe16e80eb0011014e0dd8052817b0a041cb40bb884a0b7c2b34073828204e434680728157156c01980858906027a019c033063e0ca418d80430aaa154c17485e3050219b42b3839700ee18ea035c06b03fe17da03dc47b0ab901ae1df84c5094a1612025c33f06f900ce06183bf03fe10ec2c2846708f211d4235850d0a16132427285f7045a017c2ae855b015615441c383f708c2117413c83610aa600cc2aa404382960efc0ff853900d6012c1968079018610ec2c2846708f211d4235850d0a16132427185f703ca010c158855b0aa602ec0554043810a052c065821f033e04cc00e804306ba09ec1cb838701561572035c14b077e07fc05f83a2809714e405e832f00d60d5c03d84df009615ec23e85c8817b01ac29c807906ae031405e83e5009615ec038c47d04b9012e0e980710ad2012c2b240bd877e07fc14c856f018215d423480bd0875031602f814b03fe032c0dc84970aa101ae29c81ff02be077403c80c5053a087c14c813306ae017c05b857907b60ba4198803b0c4a01aa03cc3bf00f212e2062c35700be02dc2bc83e50ae5030e0a583bf01e2147205fc50d09921a3a05ec3470a3902ee1c3845c8163087429385250b12140413281b1016102de241844a8167115412d83c681630d24224812e815b0d5c22840ab88aa1a9433c82c0815302a4055855b07860edc07a40ab8156154c1de83c9070a085c2a440ab876a0af414083bf073204f42a440a9813610ec2338479013f0d5c170409b840e14e40fe8657012f000c2a6409587ae0a12049c3ed08de14142cf845707760fb416b82db06ce0dac0a4409185c20aac25b408d88ea0b4c2034087865a0c9c197855500f7154c1ab83e48097088402540798a0a1612037c28d074206841b180d680d30d6c29d406585d20cc40d6406380be0d6434f406180ca0b9202ec0bb0ce202f2012c1370049016e334853880b315542c780010a99015e2a680010aa9009e21b8026806303f41208030809f08040818490809b0bb4174809e8097121c159403b85d20cc417f4009801207ea018c08501c20dac071402b879208240b4402783aa1a8a012c3890799007e240843a8037089c0cc401987160f8200ac05f0ab1003e10284770641000e001800f027e0ce42f1836d0719003e0078091012600542ad8011003d00560078083002a02541838087052e154c3008323051a0c341aa400f802a)) (q (ReplayFast.packedGroup 6 0xecc0e8854f020a097c13280ff0462129c27c806f0095006e140801a803f004c02f8539000e005c2ad804300f615241708679027a0c5c04a836d099d006e1ec8398802f005c2ad80010026005c03880a90a3a167c29e80b30a9d005e29c8013002e1524042832d0152149c2c4820700fa02e42a783b3003300842c340178a72021419680130152149c2c483ff0022081c03e80b50172153a009c0090aa1002e05f806b0231002606180310012005c00080130532194c0058001002615242cb8018802f000400985030012005c02f85530a72152400c83ff007e0f6c13d822701da0e4407480448033017c044855b024212142898069004601ca00bc001041611ac02f80130aa614e41de801707fe165c01a82e9004e10ec28e859f073608b40758005027e089c33740178002004c2a9805f0ab600442428513039e00bc2078023002e0f9c21b803c802b0e2409c83928013006402b800900020ba419a85e3002a017c0098299044e03b407481c7027a026400d848b00820bec08e40198032002602f846b0012022c015401980b601f400080130a9a154c29c807100ae11ac1de843b0a3a006402e804e80330ba402f80130112156c00882210a2600bc17b80188027004c00ec281067601b2009c0c30062009401b8053002600042ad846f076e160400e843b0a3a1494280801e80bb0d240764059843a0d2401c401f800211bc29c85550a92024c1b3837d0206007a009c28100be0ba41f28063086e0d4c1ad8029058210ac03a80130c5d014e01b80250ab600260048000806f0a041ea802e804b00dc0128056808b0d4c01440378102161c1f2402f80be12140348391004600a2004c54900121532016c33b05020f54062402b800215342a480530a9d00a61c382c0804b082c01283d9038e04f4014817b0b8a00bc00281530832196a00ec6730a7100662a681ad0a9d00560918116801f0e3417f80e7006e0172000c015057a00ac0008045003200cc11282bd0ab615442a685490aa6153c1178329001e08740e881230071006600080190b0e0eca000c2250056065415e805f00b200040428233015a156c233821d0aa2060c2a685490aa6153c34080f10bde0c8c26880650aa900060158059044a0af400e846b032a15442a685490aa6153c00082d9005a155202cc05f044605741d980e9015a047c1a984c7058100ae1568467070a00c402f80c10122096c0a082bd044a00742a6855300b203dc05e8329066a10cc174843b035203542a7401d802a007200fc05f02460484228401580be005414781d502ae04e403c801f047100561c28141086a1a3400281d7002900760158033003a14e2022c07b00c100c607e82ac803b0af411280b7017a0e1402d80c70ab611d421d85250a02138c29384bb092a05042a685530a92032416b801d054e09ec05280a701620bbc18380a30d1a0cf404e402b80b60af4112805f00560d5c29c8085046602b406083b3010e02f4233821d0ab610ec28e8527011a16242a686810bdd00ae022805b026614e415e822508d615342a4855300020cdc2aa851d0a4e149421980310976138c05d802b01de156c0ce81bb069901161c2805b07260ed415e805f01960d5c29c8045046602b406083b3010e119c10e843b0a3a149c046858903061812065c385072e12fc11282bd04f603262a485390aa600fc2ad40c78636160428182e9052a018a05ec55b0d3a064a05dc31d0a4a138c29384bb079601c429c8385056a12fc2a984c3026600741e4827b00560a940a183ae816f03ec1c283cb020e12fc07180c7075502c6149851109ba042c27b804a814f051c0da81fa801b025c2aa8237001902362b0808d0ac502862a782350aa102661a180f3061d023626080d300ca15a2041c0830ca1010e274855b00f6008c225804306b601ce01082c0808704bc2264019822a0062016c2e9066a0352011c4410ced007e17582c0801b007c00680710646008c2a9401f803e02142ad846907da1164298859b0152017c021401f801a0c7c23583670a5a0c6429a85310aa614042cd8023015214e42a880f506920dec0818122801b0efc039800d0a720824046846b003d00360508073077e057c183829b011a000423583670a9a14b418c85350a6614c42a984e5094a12d42cd843b03f21a0c185800d06760a04041855b07da0abc0a18163013216dc20582cf0059023602f83bf010a156c1f6846908b214c42cd843b01821a0a039c31b00e20c8c2a9828100db02ec03980bc8047023c2a440218042008a01ec1510aa9008e1a483dd0aa21a0c23c8109070e11742a9832905b2149c29285890a02043c1bf837b05a2008c03d83650a360fbc0d9402386921494280837b0a3a10fc1ee844d00c202c406681108043121405b401785ea0a2431784ce801b14e42a9833b0019001e00384230896001c00b855b08ee032c2a780870152149428085270b12026c211841d06920d5c091810d0c0e02e41bd822d01a1001e01080170ab611dc065854f010e02a429184b50a4a140429384b30b12026c03e81010c0e02e40e88203020a03e4036823101ca09942a484a30a9a160c12c849f03ae0014003803d00460d241ad835306fe03641608405080603241ee808c80470084065809b002e156c23b854f010e02a4293858900fa181c036854d03ae0014003823103a2) (q (ReplayFast.packedGroup 4 0x11dc1ab800900ee01fc2af804d0136152400f8005076607440008007011e0a6409a800300220d5c04283b30066060c2a7800d073614dc264812d03c6107404140098002001c008833901be002c0af805f010a01441ab809f00360e3401d830505fe18d42eb800901ca0f6c00282870d4e106c1c98129024e0f8408c81af008e01240f781f705ce02bc03340098012084c007400b8a920004003801106ae037c19c83050d4e021404f80e50c6a01441c6800500be04d4005400f800e004419c84990076003a008c001001201f400b80110d060efc00981b9003a00642a9401d8212187c02c8490803300740034017800e0024009855b005a01f4084847900221a0c2a9804305b2149c2c4801707660744050825e802f0064008c007000201f400981090136004423a8549003e023c2a98329092202a41a4852707661624343854e8023001c2ad80130a92000c0088317042e0054143802900aa0d4c2398057002d007e00380970a91006e003833b07c5001e009809b000d005e03d82e0800f005c019807d002611e4084805f0a7201c405480070a4e162400f80210aa6006c2a482030b5e08740e8822d01d200e40558353031a0b0200dc13d00350086000801308f201c408480a90a4a14042c183b70a4e162428e850509da005c30182d70692) (ReplayFast.packedGroup 1 0x70012000c0af800b07fe01dc03f8005000200641ed80148017004406b4003800e004c00880850ab6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470868 : (runProg 5 (evenMask 217) (s2470868,get4 s2470868 0) p2470868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h58 h60 h90
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u106 := (R (R (R Z4025 u26 26) u42 42) u90 90)
  have u114 := (R (R (R Z4028 u26 26) u50 50) u90 90)
  have u126 := (R (R (R Z4032 u26 26) u62 62) u90 90)
  have u118 := (R u126 (R u114 (R u86 Z2797 86) 114) 126)
  have good : Claims4 f s2470868 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u60 Z1404 60),Z2865,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u106 Z484 106),(R u114 (R u106 Z1752 106) 114),Z3299,(R u106 Z484 106)⟩,⟨Z770,(R (R u106 Z2167 106) u122 122),Z3762,Z770⟩,⟨Z1022,Z2483,Z1022,Z1022⟩⟩,⟨⟨(R Z163 u3 3),(R u126 Z1530 126),(R u121 Z2940 121),(R Z163 u3 3)⟩,⟨Z546,Z1836,Z3382,Z546⟩,⟨Z803,Z2230,Z3861,Z803⟩,⟨(R u7 Z1139 7),(R (R Z2615 u49 49) u59 59),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R Z295 u69 69),Z1572,(R u126 (R u121 Z3137 121) 126),(R Z295 u69 69)⟩,⟨Z598,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3572,Z598⟩,⟨(R u114 (R u86 Z909 86) 114),(R u101 Z2304 101),(R (R Z3962 u26 26) u90 90),(R u114 (R u86 Z909 86) 114)⟩,⟨(R u86 Z1209 86),Z2657,(R u86 Z1209 86),(R u86 Z1209 86)⟩⟩,⟨⟨(R u71 Z368 71),Z1630,Z3261,(R u71 Z368 71)⟩,⟨(R u7 Z716 7),Z2051,Z3654,(R u7 Z716 7)⟩,⟨Z974,Z2382,Z4035,Z974⟩,⟨(R (R Z1363 u25 25) u59 59),(R Z2748 u118 118),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z1414 60),Z2881,(R u1 Z38 1)⟩,⟨Z509,(R u114 (R u106 Z1758 106) 114),(R Z3315 u124 124),Z509⟩,⟨Z774,(R (R Z2191 u41 41) u59 59),Z3789,Z774⟩,⟨(R u86 Z1054 86),(R u121 (R u114 Z2523 114) 121),(R u86 Z1054 86),(R u86 Z1054 86)⟩⟩,⟨⟨Z183,(R u126 Z1542 126),(R u121 Z2944 121),Z183⟩,⟨Z575,Z1844,Z3390,Z575⟩,⟨(R u65 Z843 65),(R u60 Z2240 60),Z3866,(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),Z2641,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1585,(R u126 Z3200 126),(R u71 Z330 71)⟩,⟨Z609,(R u101 Z1933 101),Z3579,Z609⟩,⟨Z924,Z2329,(R (R Z3981 u26 26) u90 90),Z924⟩,⟨(R u86 Z1220 86),(R u60 Z2667 60),(R u86 Z1220 86),(R u86 Z1220 86)⟩⟩,⟨⟨Z387,Z1636,(R u60 Z3269 60),Z387⟩,⟨(R u71 Z739 71),(R u121 (R u106 Z2093 106) 121),Z3689,(R u71 Z739 71)⟩,⟨Z994,Z2389,Z4071,Z994⟩,⟨Z1381,Z2807,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1437,(R Z2908 u118 118),(R u65 Z66 65)⟩,⟨Z522,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3333,Z522⟩,⟨Z779,Z2218,Z3811,Z779⟩,⟨(R Z1075 u69 69),(R (R (R u114 Z2588 114) u118 118) u122 122),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨Z187,Z1555,(R u121 Z3038 121),Z187⟩,⟨Z579,Z1866,Z3439,Z579⟩,⟨Z859,(R u106 Z2250 106),Z3883,Z859⟩,⟨Z1182,Z2645,Z1182,Z1182⟩⟩,⟨⟨(R u7 Z338 7),Z1592,(R u126 (R (R Z3209 u118 118) u122 122) 126),(R u7 Z338 7)⟩,⟨Z652,Z2022,Z3614,Z652⟩,⟨Z947,(R u106 Z2356 106),(R (R Z4019 u26 26) u90 90),Z947⟩,⟨Z1227,Z2680,Z1227,Z1227⟩⟩,⟨⟨Z440,Z1654,Z3273,Z440⟩,⟨(R u71 Z748 71),(R u121 Z2106 121),Z3722,(R u71 Z748 71)⟩,⟨Z1002,(R Z2430 u103 103),Z4107,Z1002⟩,⟨Z1390,Z2817,Z1390,Z1390⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1470 u25 25) u61 61),(R u121 Z2936 121),Z87⟩,⟨Z535,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3351,Z535⟩,⟨Z795,Z2222,Z3830,Z795⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R (R u114 Z2593 114) u118 118) u122 122),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩⟩,⟨⟨Z258,Z1562,(R u60 (R u58 Z3067 58) 60),Z258⟩,⟨Z594,(R u37 Z1876 37),Z3508,Z594⟩,⟨(R u114 (R u86 Z897 86) 114),(R u106 Z2262 106),(R (R Z3942 u26 26) u90 90),(R u114 (R u86 Z897 86) 114)⟩,⟨Z1200,Z2653,Z1200,Z1200⟩⟩,⟨⟨(R u71 Z363 71),Z1604,(R (R Z3233 u59 59) u61 61),(R u71 Z363 71)⟩,⟨Z676,Z2029,Z3633,Z676⟩,⟨Z961,(R u126 Z2371 126),(R (R Z4029 u26 26) u90 90),Z961⟩,⟨(R u121 Z1279 121),(R u114 Z2689 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u106 Z473 106),Z1658,(R u60 Z3283 60),(R u106 Z473 106)⟩,⟨Z761,(R u106 Z2158 106),Z3754,Z761⟩,⟨Z1017,Z2456,Z4143,Z1017⟩,⟨Z1394,Z2837,Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1411,Z2869,(R u65 Z21 65)⟩,⟨Z493,(R u106 Z1753 106),(R u126 Z3304 126),Z493⟩,⟨Z771,(R (R u106 Z2168 106) u122 122),Z3763,Z771⟩,⟨Z1023,Z2487,Z1023,Z1023⟩⟩,⟨⟨(R Z164 u3 3),(R u126 (R u86 Z1535 86) 126),(R u121 Z2941 121),(R Z164 u3 3)⟩,⟨Z570,Z1839,Z3384,Z570⟩,⟨Z808,(R u60 Z2231 60),Z3862,Z808⟩,⟨(R u71 Z1161 71),(R (R Z2616 u49 49) u59 59),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1581,(R u126 (R u121 Z3138 121) 126),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z599,(R u37 Z1907 37),Z3575,Z599⟩,⟨Z917,(R u101 Z2307 101),Z3963,Z917⟩,⟨Z1213,(R u60 Z2664 60),Z1213,Z1213⟩⟩,⟨⟨(R u71 Z369 71),Z1631,Z3262,(R u71 Z369 71)⟩,⟨Z728,(R Z2058 u103 103),Z3656,Z728⟩,⟨Z975,Z2383,Z4050,Z975⟩,⟨(R (R Z1364 u25 25) u59 59),(R (R (R Z2775 u22 22) u50 50) u62 62),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨Z61,Z1425,Z2884,Z61⟩,⟨Z512,Z1765,Z3319,Z512⟩,⟨Z776,(R (R Z2193 u41 41) u59 59),Z3791,Z776⟩,⟨(R u86 Z1056 86),(R u121 Z2525 121),(R u86 Z1056 86),(R u86 Z1056 86)⟩⟩,⟨⟨Z184,(R u126 (R u86 Z1546 86) 126),(R (R u121 Z2945 121) u122 122),Z184⟩,⟨Z576,Z1848,Z3413,Z576⟩,⟨(R u65 Z845 65),Z2241,Z3868,(R u65 Z845 65)⟩,⟨(R u71 Z1172 71),Z2642,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1586,(R u126 (R (R Z3205 u118 118) u122 122) 126),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z626,(R u101 Z1936 101),Z3593,Z626⟩,⟨Z926,Z2333,Z3987,Z926⟩,⟨(R u86 Z1221 86),(R u114 Z2674 114),(R u86 Z1221 86),(R u86 Z1221 86)⟩⟩,⟨⟨(R u65 Z415 65),Z1641,(R u60 Z3270 60),(R u65 Z415 65)⟩,⟨(R u71 Z740 71),(R u121 (R u106 Z2096 106) 121),Z3696,(R u71 Z740 71)⟩,⟨Z995,Z2392,Z4075,Z995⟩,⟨Z1384,Z2808,Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1442 u90 90) u124 124),(R Z2909 u118 118),(R u65 Z69 65)⟩,⟨Z525,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3334,Z525⟩,⟨Z785,Z2219,Z3823,Z785⟩,⟨(R u86 Z1119 86),(R (R (R u114 Z2589 114) u118 118) u122 122),(R u86 Z1119 86),(R u86 Z1119 86)⟩⟩,⟨⟨(R Z188 u67 67),Z1556,(R u121 Z3039 121),(R Z188 u67 67)⟩,⟨Z581,Z1868,Z3458,Z581⟩,⟨Z864,(R u106 Z2251 106),Z3884,Z864⟩,⟨Z1187,Z2646,Z1187,Z1187⟩⟩,⟨⟨(R u7 Z341 7),Z1597,(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u7 Z341 7)⟩,⟨Z659,Z2025,Z3616,Z659⟩,⟨Z948,(R u126 (R u106 Z2361 106) 126),(R (R Z4022 u26 26) u90 90),Z948⟩,⟨(R u121 Z1274 121),Z2683,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R (R Z463 u26 26) u42 42),Z1655,Z3274,(R (R Z463 u26 26) u42 42)⟩,⟨(R u71 Z749 71),(R u106 Z2144 106),Z3724,(R u71 Z749 71)⟩,⟨Z1003,(R Z2432 u103 103),Z4110,Z1003⟩,⟨Z1391,Z2824,Z1391,Z1391⟩⟩⟩,⟨⟨⟨Z141,Z1495,(R u121 Z2937 121),Z141⟩,⟨Z538,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3355,Z538⟩,⟨Z797,Z2223,Z3854,Z797⟩,⟨(R u7 Z1132 7),Z2594,(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨Z260,Z1563,(R u60 (R Z3077 u59 59) 60),Z260⟩,⟨Z595,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3515,Z595⟩,⟨(R u86 Z902 86),(R u106 Z2264 106),Z3948,(R u86 Z902 86)⟩,⟨Z1201,Z2654,Z1201,Z1201⟩⟩,⟨⟨(R u71 Z365 71),Z1606,(R (R Z3234 u59 59) u61 61),(R u71 Z365 71)⟩,⟨Z702,Z2031,Z3644,Z702⟩,⟨(R Z964 u67 67),(R u126 (R u106 Z2372 106) 126),(R (R Z4030 u26 26) u90 90),(R Z964 u67 67)⟩,⟨(R u121 Z1280 121),(R Z2698 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z477,Z1712,(R u126 Z3292 126),Z477⟩,⟨Z762,(R u106 Z2161 106),Z3757,Z762⟩,⟨Z1018,Z2458,Z4146,Z1018⟩,⟨Z1399,Z2843,Z1399,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u60 Z1412 60),Z2875,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z499,(R u114 Z1754 114),(R u126 Z3305 126),Z499⟩,⟨Z772,(R (R u106 Z2169 106) u122 122),Z3784,Z772⟩,⟨(R (R Z1044 u5 5) u22 22),(R u121 (R u114 Z2516 114) 121),(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩⟩,⟨⟨Z179,(R u126 Z1536 126),(R u121 Z2942 121),Z179⟩,⟨Z571,Z1842,Z3385,Z571⟩,⟨Z809,Z2232,Z3863,Z809⟩,⟨(R u71 Z1163 71),(R (R Z2618 u49 49) u59 59),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1582,(R u121 Z3149 121),(R u71 Z320 71)⟩,⟨Z602,(R u37 Z1908 37),Z3577,Z602⟩,⟨Z919,(R u101 Z2311 101),Z3968,Z919⟩,⟨Z1215,(R u60 Z2665 60),Z1215,Z1215⟩⟩,⟨⟨(R u71 Z370 71),Z1632,Z3263,(R u71 Z370 71)⟩,⟨(R u71 Z733 71),(R Z2059 u103 103),Z3658,(R u71 Z733 71)⟩,⟨Z980,Z2385,Z4057,Z980⟩,⟨(R (R Z1365 u25 25) u59 59),(R (R (R Z2779 u22 22) u50 50) u62 62),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1426,(R Z2906 u118 118),(R u65 Z63 65)⟩,⟨(R Z514 u3 3),Z1773,Z3328,(R Z514 u3 3)⟩,⟨Z777,(R (R Z2194 u41 41) u59 59),Z3792,Z777⟩,⟨(R u86 Z1058 86),(R u121 Z2529 121),(R u86 Z1058 86),(R u86 Z1058 86)⟩⟩,⟨⟨Z185,Z1553,(R u121 Z3036 121),Z185⟩,⟨Z577,Z1861,Z3427,Z577⟩,⟨(R u65 Z849 65),(R u60 Z2242 60),Z3880,(R u65 Z849 65)⟩,⟨(R u71 Z1174 71),Z2643,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z334,Z1590,(R u126 (R (R Z3206 u118 118) u122 122) 126),Z334⟩,⟨Z637,(R Z1957 u118 118),Z3596,Z637⟩,⟨Z944,Z2344,(R (R Z4017 u26 26) u90 90),Z944⟩,⟨Z1225,(R u114 Z2676 114),Z1225,Z1225⟩⟩,⟨⟨(R u65 Z418 65),Z1647,(R u60 Z3271 60),(R u65 Z418 65)⟩,⟨(R u71 Z745 71),(R u121 (R u106 Z2100 106) 121),Z3716,(R u71 Z745 71)⟩,⟨Z996,(R Z2408 u39 39),Z4078,Z996⟩,⟨Z1388,Z2811,Z1388,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1468 u25 25),(R Z2911 u118 118),(R u65 Z70 65)⟩,⟨Z529,Z1799,Z3339,Z529⟩,⟨Z790,Z2220,Z3826,Z790⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R u114 Z2591 114) u122 122),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩⟩,⟨⟨(R Z189 u67 67),Z1557,(R u121 Z3040 121),(R Z189 u67 67)⟩,⟨Z586,Z1869,Z3467,Z586⟩,⟨(R u86 Z891 86),(R u106 Z2253 106),Z3885,(R u86 Z891 86)⟩,⟨Z1189,Z2647,Z1189,Z1189⟩⟩,⟨⟨(R u7 Z343 7),Z1598,Z3211,(R u7 Z343 7)⟩,⟨Z664,Z2026,Z3619,Z664⟩,⟨Z952,(R u106 Z2362 106),(R (R Z4026 u26 26) u90 90),Z952⟩,⟨(R u121 Z1276 121),(R u114 Z2685 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z467,Z1656,(R u60 Z3281 60),Z467⟩,⟨(R u71 Z751 71),(R u106 Z2148 106),Z3743,(R u71 Z751 71)⟩,⟨Z1006,(R Z2434 u103 103),Z4113,Z1006⟩,⟨Z1392,Z2833,Z1392,Z1392⟩⟩⟩,⟨⟨⟨Z161,Z1500,(R u121 Z2938 121),Z161⟩,⟨(R Z540 u67 67),Z1818,Z3359,(R Z540 u67 67)⟩,⟨Z801,Z2228,Z3858,Z801⟩,⟨(R u7 Z1135 7),Z2601,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1566,(R u126 (R u121 Z3132 121) 126),(R (R Z270 u5 5) u22 22)⟩,⟨Z596,(R u101 Z1891 101),Z3519,Z596⟩,⟨(R u114 (R u86 Z903 86) 114),(R Z2274 u124 124),Z3952,(R u114 (R u86 Z903 86) 114)⟩,⟨Z1202,(R u60 Z2655 60),Z1202,Z1202⟩⟩,⟨⟨(R u71 Z366 71),Z1628,Z3259,(R u71 Z366 71)⟩,⟨Z704,(R Z2033 u39 39),Z3645,Z704⟩,⟨(R Z966 u67 67),(R u106 Z2373 106),(R (R Z4033 u26 26) u90 90),(R Z966 u67 67)⟩,⟨Z1341,Z2700,Z1341,Z1341⟩⟩,⟨⟨(R u106 Z479 106),(R (R (R Z1733 u33 33) u42 42) u50 50),(R u126 Z3293 126),(R u106 Z479 106)⟩,⟨Z765,(R (R u106 Z2164 106) u122 122),Z3758,Z765⟩,⟨Z1020,Z2460,Z4164,Z1020⟩,⟨(R u60 Z1401 60),(R Z2857 u103 103),(R u60 Z1401 60),(R u60 Z1401 60)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u60 Z1413 60),Z2880,Z35⟩,⟨Z503,(R u114 (R u106 Z1755 106) 114),(R u126 Z3306 126),Z503⟩,⟨Z773,Z2170,Z3787,Z773⟩,⟨(R u86 Z1050 86),(R u121 (R u114 Z2519 114) 121),(R u86 Z1050 86),(R u86 Z1050 86)⟩⟩,⟨⟨Z181,(R u126 (R u86 Z1541 86) 126),(R u121 Z2943 121),Z181⟩,⟨Z572,Z1843,Z3386,Z572⟩,⟨(R u65 Z840 65),(R u60 Z2233 60),Z3864,(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),(R Z2619 u59 59),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1584,(R u126 Z3188 126),(R u71 Z321 71)⟩,⟨Z605,(R u37 Z1910 37),Z3578,Z605⟩,⟨Z922,(R u101 Z2317 101),Z3972,Z922⟩,⟨(R u86 Z1219 86),Z2666,(R u86 Z1219 86),(R u86 Z1219 86)⟩⟩,⟨⟨Z386,Z1634,Z3264,Z386⟩,⟨(R u71 Z736 71),(R Z2060 u103 103),Z3663,(R u71 Z736 71)⟩,⟨Z992,Z2388,Z4060,Z992⟩,⟨Z1378,Z2806,Z1378,Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1428,(R Z2907 u118 118),(R u65 Z64 65)⟩,⟨Z520,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3329,Z520⟩,⟨Z778,Z2217,Z3806,Z778⟩,⟨Z1062,(R u121 Z2532 121),Z1062,Z1062⟩⟩,⟨⟨Z186,Z1554,(R u121 Z3037 121),Z186⟩,⟨Z578,Z1865,Z3437,Z578⟩,⟨(R u65 Z853 65),(R u60 Z2243 60),Z3881,(R u65 Z853 65)⟩,⟨(R u71 Z1175 71),Z2644,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1591,(R u126 (R Z3207 u122 122) 126),(R u7 Z336 7)⟩,⟨(R Z649 u69 69),Z2011,Z3613,(R Z649 u69 69)⟩,⟨Z945,(R (R Z2354 u42 42) u62 62),(R (R Z4018 u26 26) u90 90),Z945⟩,⟨Z1226,(R u114 Z2677 114),Z1226,Z1226⟩⟩,⟨⟨Z436,Z1653,Z3272,Z436⟩,⟨(R u71 Z746 71),(R u121 Z2102 121),Z3719,(R u71 Z746 71)⟩,⟨Z999,Z2414,Z4106,Z999⟩,⟨Z1389,Z2815,Z1389,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1469 u25 25) u61 61),(R u121 Z2935 121),(R u65 Z71 65)⟩,⟨Z531,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3341,Z531⟩,⟨Z791,Z2221,Z3829,Z791⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R (R u114 Z2592 114) u118 118) u122 122),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩⟩,⟨⟨(R Z190 u67 67),Z1560,(R u121 Z3041 121),(R Z190 u67 67)⟩,⟨Z593,Z1870,Z3469,Z593⟩,⟨(R u114 Z894 114),(R u106 Z2260 106),Z3886,(R u114 Z894 114)⟩,⟨Z1199,(R u60 Z2652 60),Z1199,Z1199⟩⟩,⟨⟨(R u71 Z362 71),Z1603,(R (R Z3232 u59 59) u61 61),(R u71 Z362 71)⟩,⟨Z671,Z2028,Z3620,Z671⟩,⟨Z958,(R u126 (R u106 Z2367 106) 126),(R (R Z4027 u26 26) u90 90),Z958⟩,⟨(R u121 Z1277 121),(R u114 Z2686 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u106 Z470 106),Z1657,(R u60 Z3282 60),(R u106 Z470 106)⟩,⟨Z758,(R u106 Z2154 106),Z3753,Z758⟩,⟨Z1012,Z2435,Z4140,Z1012⟩,⟨Z1393,Z2834,Z1393,Z1393⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z1503,(R u121 Z2939 121),(R Z162 u3 3)⟩,⟨(R Z545 u67 67),Z1825,Z3373,(R Z545 u67 67)⟩,⟨Z802,(R u60 Z2229 60),Z3860,Z802⟩,⟨(R u7 Z1137 7),Z2604,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u86 Z293 86),Z1571,(R u126 (R u121 Z3136 121) 126),(R u86 Z293 86)⟩,⟨Z597,(R u101 Z1892 101),Z3545,Z597⟩,⟨(R u114 Z906 114),(R u37 Z2278 37),Z3960,(R u114 Z906 114)⟩,⟨(R Z1206 u22 22),(R u60 Z2656 60),(R Z1206 u22 22),(R Z1206 u22 22)⟩⟩,⟨⟨(R u71 Z367 71),Z1629,Z3260,(R u71 Z367 71)⟩,⟨Z705,(R Z2034 u39 39),Z3651,Z705⟩,⟨Z970,(R u126 (R u106 Z2374 106) 126),Z4034,Z970⟩,⟨Z1347,(R (R Z2722 u49 49) u61 61),Z1347,Z1347⟩⟩,⟨⟨(R u106 Z481 106),(R u106 Z1749 106),(R u126 Z3294 126),(R u106 Z481 106)⟩,⟨Z768,(R (R u106 Z2166 106) u122 122),Z3760,Z768⟩,⟨Z1021,Z2461,Z1021,Z1021⟩,⟨(R u60 Z1403 60),Z2859,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2470868 ok2470868)
